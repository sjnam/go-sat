//line cdcl.gw:68
package sat

import (
	"context"
	"errors"
	"fmt"
	"io"
	"math"
	"slices"
	"strconv"
	"strings"

	"github.com/sjnam/go-sgb/gbflip"
)

//line cdcl.gw:92
type Status int

const (
	Unknown Status = iota // no answer was found
	Sat                   // satisfiable
	Unsat                 // unsatisfiable
)

//line cdcl.gw:117
var (
	ErrTimeout  = errors.New("sat: mem limit reached")
	ErrDoomsday = errors.New("sat: learned clauses have reached doomsday")
	ErrMemory   = errors.New("sat: the mem array is too small")

//line cdcl.gw:121
)

//line cdcl.gw:130
type Params struct {
	Seed               int     // \.s: seed for random numbers (0)
	MemLog             int     // \.m: binary log of the maximum size of |mem| (26)
	TrivialLimit       int     // \.t: threshold for substituting trivial clauses (10)
	Warmups            int     // \.w: the number of full runs after a restart (0)
	RecycleBump        uint64  // \.j: conflicts before the first recycling (1000)
	RecycleInc         uint64  // \.J: increase in conflicts between recyclings (500)
	RestartPsiFraction float32 // \.f: agility threshold for restarts (0.05)
	Alpha              float32 // \.a: weight of unsatisfied levels in clause scores (0.4)
	VarRho             float32 // \.r: damping factor for variable activity (0.9)
	ClauseRho          float32 // \.R: damping factor for clause activity (0.9995)
	RandProb           float32 // \.p: probability of choosing at random (0.02)
	TrueProb           float32 // \.P: probability of starting true (0.5)
	Timeout            uint64  // \.T: give up after this many mems
	Doomsday           uint64  // \.D: give up after learning this many clauses
	LearnSave          int     // \.K: longest clause to write in a certificate (10000)
}

//line cdcl.gw:151
var defaultParams = Params{
	MemLog:             26,
	TrivialLimit:       10,
	RecycleBump:        1000,
	RecycleInc:         500,
	RestartPsiFraction: 0.05,
	Alpha:              0.4,
	VarRho:             0.9,
	ClauseRho:          0.9995,
	RandProb:           0.02,
	TrueProb:           0.5,
	Timeout:            0x1fffffffffffffff,
	Doomsday:           0x8000000000000000,
	LearnSave:          10000,
}

//line cdcl.gw:242
type Stats struct {
	IMems, Mems     uint64  // mems for setting up, and for solving
	Bytes           uint64  // memory used by the main data structures (as in the original)
	Nodes           uint64  // the number of decisions
	Learned         uint64  // the number of clauses learned
	CellsPrelearned float64 // their total length, before simplification
	CellsLearned    float64 // and after simplification
	MemCells        int     // how much of |mem| has ever held data?
	Trivials        uint64  // the number of intentionally trivial clauses
	Discards        uint64  // learned clauses that were quickly discarded
	Subsumptions    uint64  // clauses subsumed on-the-fly
	Restarts        uint64  // the number of actual restarts
}

//line cdcl.gw:541
const (
	clauseExtra       = 3          // every clause has a 3-cell preamble
	learnedSupplement = 2          // learned clauses have this many more
	learnedExtra      = 5          // preamble length of a learned clause
	signBit           = 0x80000000 // marks a deleted literal
	unset             = 0xffffffff // |value| when the variable hasn't been assigned
)

//line cdcl.gw:577
type literal struct {
	reason    int // clause number, or minus a true literal if binary, or 0 if decision
	watch     int // the first clause that this literal watches
	bimpStart int // where binary implications begin in |bmem|
	bimpEnd   int // just after where they end (or 0 if there aren't any)
}

type variable struct {
	activity float64 // activity score
	value    int     // $2\times$level${}+{}$sign, or |unset|
	tloc     int     // position in the trail
	hloc     int     // position in the heap, or $-1$ if not there
	oldval   int     // the previous value (``phase saving'')
	stamp    int     // used when analyzing conflicts
}

//line cdcl.gw:1284
const (
	tiny       = 2.225073858507201383e-308
	singleTiny = 1.1754943508222875080e-38

//line cdcl.gw:1287
)

//line cdcl.gw:1869
const (
	buckets  = 256  // number of distinct ranges after scaling
	badlevel = 16.0 // ranges greater than this are essentially infinite
)

//line cdcl.gw:2302
const checkEvery = 1 << 22 // mems between looks at the |context|

//line cdcl.gw:2745
type cdclState struct {
	key                  Params // parameters, with |Timeout| and |Doomsday| zeroed
	unsat                bool   // unsatisfiable even without assumptions?
	rng                  *gbflip.RNG
	vars, clauses, cells int
	bytes                uint64

//line cdcl.gw:2757
	mem, bmem                              []uint32
	memsize, minLearned, firstLearned      int
	maxLearned, maxCellsUsed, maxLit       int
	lmem                                   []literal
	vmem                                   []variable
	heap, trail, leveldat, conflictdat     []int
	learn, stack, levstamp, rangedist      []int
	hn, eptr, lptr, llevel                 int
	agility                                uint32
	varBump                                float64
	clauseBump                             float32
	curstamp, prevLearned, clauseHeapSize  int
	totalLearned, nextRecycle, recycleBump uint64
	clauseHeap                             []uint64
	warmupCycles, restartU, restartV       int
	restartThresh, nextRestart             uint64

//line cdcl.gw:2752
}

//line cdcl.gw:101
func (st Status) String() string {
	switch st {
	case Sat:
		return "SAT"
	case Unsat:
		return "UNSAT"
	}
	return "UNKNOWN"
}

//line cdcl.gw:173
func (p *Params) Set(opt string) error {
	if opt == "" {
		return errors.New("sat: empty option")
	}
	arg := opt[1:]
	var err error
	switch opt[0] {

//line cdcl.gw:194
	case 's':
		p.Seed, err = strconv.Atoi(arg)
	case 'm':
		p.MemLog, err = strconv.Atoi(arg)
	case 't':
		p.TrivialLimit, err = strconv.Atoi(arg)
	case 'w':
		p.Warmups, err = strconv.Atoi(arg)
	case 'j':
		p.RecycleBump, err = strconv.ParseUint(arg, 10, 64)
	case 'J':
		p.RecycleInc, err = strconv.ParseUint(arg, 10, 64)
	case 'T':
		p.Timeout, err = strconv.ParseUint(arg, 10, 64)
	case 'D':
		p.Doomsday, err = strconv.ParseUint(arg, 10, 64)
	case 'K':
		p.LearnSave, err = strconv.Atoi(arg)

//line cdcl.gw:181

//line cdcl.gw:218
	case 'f', 'a', 'r', 'R', 'p', 'P':
		var x float64
		x, err = strconv.ParseFloat(arg, 32)
		switch opt[0] {
		case 'f':
			p.RestartPsiFraction = float32(x)
		case 'a':
			p.Alpha = float32(x)
		case 'r':
			p.VarRho = float32(x)
		case 'R':
			p.ClauseRho = float32(x)
		case 'p':
			p.RandProb = float32(x)
		case 'P':
			p.TrueProb = float32(x)
		}

//line cdcl.gw:182
	case 'v', 'c', 'H', 'h', 'b', 'd':
		_, err = strconv.ParseInt(arg, 10, 64)
	default:
		return fmt.Errorf("sat: unknown or unsupported option %q", opt)
	}
	if err != nil {
		return fmt.Errorf("sat: option %q: %v", opt, err)
	}
	return nil
}

//line cdcl.gw:257
func (s *Solver) Stats() Stats { return s.stats }

//line cdcl.gw:264
func (st Stats) String() string {
	var b strings.Builder
	fmt.Fprintf(&b, "Altogether %d+%d mems, %d bytes, %d node%s,",
		st.IMems, st.Mems, st.Bytes, st.Nodes, plural(st.Nodes, "", "s"))
	fmt.Fprintf(&b, " %d clauses learned", st.Learned)
	if st.Learned != 0 {
		fmt.Fprintf(&b, " (ave %.1f->%.1f)", st.CellsPrelearned/float64(st.Learned),
			st.CellsLearned/float64(st.Learned))
	}
	fmt.Fprintf(&b, ", %d memcells.", st.MemCells)

//line cdcl.gw:279
	if st.Trivials != 0 {
		fmt.Fprintf(&b, "\n(%d learned clause%s trivial.)", st.Trivials, plural(st.Trivials, " was", "s were"))
	}
	if st.Discards != 0 {
		fmt.Fprintf(&b, "\n(%d learned clause%s discarded.)", st.Discards, plural(st.Discards, " was", "s were"))
	}
	if st.Subsumptions != 0 {
		fmt.Fprintf(&b, "\n(%d clause%s subsumed on-the-fly.)", st.Subsumptions,
			plural(st.Subsumptions, " was", "s were"))
	}
	fmt.Fprintf(&b, "\n(%d restart%s.)", st.Restarts, plural(st.Restarts, "", "s"))

//line cdcl.gw:275
	return b.String()
}

//line cdcl.gw:295
func plural(n uint64, one, many string) string {
	if n == 1 {
		return one
	}
	return many
}

//line cdcl.gw:307
func (s *Solver) Model() []Lit { return slices.Clone(s.model) }

func (s *Solver) Value(l Lit) bool {
	if s.truth == nil {
		panic("sat: no solution has been found")
	}
	return s.truth[l.Var()] != l.IsNeg()
}

//line cdcl.gw:329
func (s *Solver) SetProof(w io.Writer) { s.proof = w }

//line cdcl.gw:345
func (s *Solver) SetTrace(f func(level int, trail []Lit)) { s.trace = f }

//line cdcl.gw:351
func (s *Solver) writeProof(lits []uint32, subsumer bool) {
	var b strings.Builder
	if subsumer {
		b.WriteByte(' ')
	}
	for _, l := range lits {
		b.WriteByte(' ')
		b.WriteString(s.LitName(Lit(l)))
	}
	b.WriteByte('\n')
	io.WriteString(s.proof, b.String())
}

//line cdcl.gw:391
func (s *Solver) Solve(ctx context.Context, assumptions ...Lit) (Status, error) {

//line cdcl.gw:445
	var (
		h, hp, i, j, jj, k, kk int
		l, ll, lll, p, q, r    int
		sz, st, t, u, v        int
		c, cc, endc            int
		au, av                 float64
	)

//line cdcl.gw:454
	var (
		status                    Status
		err                       error
		par                       Params      // a copy of the parameters
		rng                       *gbflip.RNG // the same random numbers as the original's |gb_flip|
		vars, clauses, cells      int         // how many variables, clauses, and literals?
		imems, mems, bytes, nodes uint64
	)

//line cdcl.gw:550
	var (
		mem                      []uint32 // master array of clause data
		memsize                  int      // the limit to which |mem| can grow
		minLearned, firstLearned int      // boundary between original and learned clauses
		maxLearned               int      // the first unused position of |mem|
		maxCellsUsed             int      // how much of |mem| has ever held data?
		maxLit                   int      // the largest legal literal
	)

//line cdcl.gw:598
	var (
		bmem     []uint32   // binary implications
		lmem     []literal  // attributes of literals
		vmem     []variable // attributes of variables
		heap     []int      // priority queue of variables, by activity
		hn       int        // the number of variables in the heap
		trail    []int      // literals currently assumed, or forced
		eptr     int        // just past the end of the trail
		ebptr    int        // binary implications needn't be checked after this point
		lptr     int        // just past where we've checked nonbinary implications
		lbptr    int        // just past where we've checked binary implications
		llevel   int        // twice the current level
		leveldat []int      // where levels begin; also conflict data
	)

//line cdcl.gw:698
	var (
		trueProbThresh int // $2^{31}$ times |TrueProb|
		cur            int // where we're unwinding the temporary cells
	)

//line cdcl.gw:930
	var (
		lt, lat    int    // a literal on the trail, and its |bimpEnd|
		la         int    // our place in |bmem|
		wa, nextWa int    // a clause in a watch list, and its successor
		agility    uint32 // smoothed probability that a value flips
	)

//line cdcl.gw:1093
	var (
		fullRun       bool  // are we making a full run?
		conflictSeen  bool  // have we seen a conflict at the current level?
		conflictLevel int   // top of the recorded conflict stack
		conflictdat   []int // recorded data about conflicts in full runs
	)

//line cdcl.gw:1290
	var (
		varBump          float64 = 1.0
		clauseBump       float32 = 1.0
		varBumpFactor    float64 // $1/|VarRho|$
		clauseBumpFactor float32 // $1/|ClauseRho|$
		ac               float32 // activity of a clause
		randProbThresh   int     // $2^{31}$ times |RandProb|
	)

//line cdcl.gw:1388
	var (
		curstamp        int   // a unique value for marking
		learn           []int // old literals in the clause being learned
		oldptr          int   // how many old literals do we have so far?
		jumplev         int   // twice the level to which we'll return
		tl              int   // trail location for examination of stamped literals
		xnew            int   // excess new literals in the current conflict clause
		clevels         int   // levels represented in the current conflict clause
		learnedSize     int   // number of literals in the learned clause
		prelearnedSize  int   // |learnedSize| before simplification
		trivialLearning bool  // does the learned clause involve every decision?
	)

//line cdcl.gw:1477
	var (
		stack    []int // place for homemade recursion control
		stackptr int   // number of elements in the stack
		levstamp []int // memos for each level
	)

//line cdcl.gw:1546
	var subsumptions uint64 // clauses subsumed on-the-fly

//line cdcl.gw:1722
	var (
		prevLearned                   int     // the clause most recently learned
		cellsPrelearned, cellsLearned float64 // total lengths of the learned clauses
		totalLearned                  uint64  // we've learned this many clauses
		trivials, discards            uint64  // how many were trivial, or quickly discarded
	)

//line cdcl.gw:1875
	var (
		rangedist      []int    // how many clauses have a particular scaled range?
		asserts        int      // how many are reasons that must remain?
		minrange       int      // the smallest scaled range on this round
		maxrange       int      // and the largest
		recyclePoint   int      // the first clause learned after the current full run
		budget         int      // desired number of learned clauses after recycling
		clauseHeap     []uint64 // for partially sorting clause activity
		clauseHeapSize int      // its maximum size
		accum          uint64   // an entry to be put into the heap
		nextRecycle    uint64   // recycle when |totalLearned| reaches this
		recycleBump    uint64   // interval till the next recycling time
	)

//line cdcl.gw:2560
	var (
		warmupCycles              int    // full runs made since the last restart
		nextLearned               int    // top of stack of literals learned at |minjumplev|
		minjumplev                int    // level to which we'll return after a full run
		restartU, restartV        int    // generators for the reluctant doubling sequence
		restartThresh, restartPsi uint64 // agility threshold for restarting
		nextRestart               uint64 // consider a restart when |totalLearned| reaches this
		actualRestarts            uint64 // how many times did we actually restart?
		nextCheck                 uint64 // look at the |context| when |mems| reaches this
	)

//line cdcl.gw:2609
	var (
		asm    []Lit // the assumptions
		ai     int   // how many have been examined?
		acheck []int // levels at which they've all become true
	)

//line cdcl.gw:2775
	var (
		key           Params // tells whether a state can be used again
		unsatisfiable bool   // unsatisfiable even without assumptions?
		learnedBase   uint64 // |totalLearned| at the beginning of this solve
		doomsday      uint64 // the limit on |totalLearned| for this solve
	)

//line cdcl.gw:2889
	var (
		zero             []int    // the literals of level 0, set aside
		oldMem           []uint32 // the old |mem|, with clauses to transplant
		oldFirst, oldMax int      // where the learned clauses are in |oldMem|
	)

//line cdcl.gw:393

//line cdcl.gw:2600
	s.failed = nil
	for _, a := range assumptions {
		if v := a.Var(); v == 0 || v >= len(s.names) {
			panic(fmt.Sprintf("sat: assumption %d of a nonexistent variable", uint32(a)))
		}
	}
	asm, ai, acheck = assumptions, 0, make([]int, len(assumptions))

//line cdcl.gw:394

//line cdcl.gw:426
	if s.pre != nil {
		if len(assumptions) != 0 {
			return Unknown, errors.New("sat: a preprocessed solver takes no assumptions")
		}
		return s.solvePreprocessed(ctx)
	}
	if s.empty {
		s.model, s.truth, s.stats, s.state = nil, nil, Stats{}, nil
		return Unsat, nil
	}

//line cdcl.gw:395

//line cdcl.gw:468
	par = s.Params
	if par.MemLog < 2 || par.MemLog > 31 || par.TrivialLimit <= 0 || par.Alpha < 0 ||
		par.Alpha > 1 || par.RandProb < 0 || par.TrueProb < 0 || par.VarRho <= 0 ||
		par.ClauseRho <= 0 {
		return Unknown, errors.New("sat: parameter out of range")
	}
	key = par
	key.Timeout, key.Doomsday = 0, 0

//line cdcl.gw:396
	if s.state != nil && s.state.key == key {

//line cdcl.gw:2830
		d := s.state
		unsatisfiable, rng, vars, clauses, cells = d.unsat, d.rng, d.vars, d.clauses, d.cells
		bytes, mem, bmem, memsize = d.bytes, d.mem, d.bmem, d.memsize
		minLearned, firstLearned, maxLearned = d.minLearned, d.firstLearned, d.maxLearned
		maxCellsUsed, maxLit, lmem, vmem = d.maxCellsUsed, d.maxLit, d.lmem, d.vmem
		heap, trail, leveldat, conflictdat = d.heap, d.trail, d.leveldat, d.conflictdat
		learn, stack, levstamp, rangedist = d.learn, d.stack, d.levstamp, d.rangedist
		hn, eptr, lptr, llevel, agility = d.hn, d.eptr, d.lptr, d.llevel, d.agility
		varBump, clauseBump, curstamp = d.varBump, d.clauseBump, d.curstamp
		prevLearned, clauseHeapSize, clauseHeap = d.prevLearned, d.clauseHeapSize, d.clauseHeap
		totalLearned, nextRecycle, recycleBump = d.totalLearned, d.nextRecycle, d.recycleBump
		warmupCycles, restartU, restartV = d.warmupCycles, d.restartU, d.restartV
		restartThresh, nextRestart = d.restartThresh, d.nextRestart

//line cdcl.gw:2819
		if unsatisfiable {
			goto unsat
		}

//line cdcl.gw:2852
		if llevel != 0 {
			jumplev = 0

//line cdcl.gw:2368
			mems++
			k = leveldat[jumplev+2]
//line cdcl.gw:2369
			for eptr > k {
				eptr--
				mems++
				l = trail[eptr]
				v = l >> 1
//line cdcl.gw:2371
				mems += 2
				vmem[v].oldval = vmem[v].value
//line cdcl.gw:2372
				mems++
				vmem[v].value = unset
//line cdcl.gw:2373
				mems++
				lmem[l].reason = 0
//line cdcl.gw:2374
				if eptr < lptr {
					mems++
					if vmem[v].hloc < 0 {

//line cdcl.gw:1154
						mems++
						av = vmem[v].activity
//line cdcl.gw:1155
						h = hn
						hn++
						j = 0
//line cdcl.gw:1156
						if h > 0 {

//line cdcl.gw:1130
							hp = (h - 1) >> 1
							mems++
							u = heap[hp]
//line cdcl.gw:1132
							mems++
							if vmem[u].activity < av {
								for {
									mems++
									heap[h] = u
//line cdcl.gw:1136
									mems++
									vmem[u].hloc = h
//line cdcl.gw:1137
									h = hp
									if h == 0 {
										break
									}
									hp = (h - 1) >> 1
									mems++
									u = heap[hp]
//line cdcl.gw:1143
									mems++
									if vmem[u].activity >= av {
										break
									}
								}
								mems++
								heap[h] = v
//line cdcl.gw:1149
								mems++
								vmem[v].hloc = h
//line cdcl.gw:1150
								j = 1
							}

//line cdcl.gw:1158
						}
						if j == 0 {
							mems += 2
							heap[h] = v
							vmem[v].hloc = h
//line cdcl.gw:1161
						}

//line cdcl.gw:2378
					}
				}
			}
			lptr = eptr
			llevel = jumplev

//line cdcl.gw:2855
		}

//line cdcl.gw:2823
		if vars != s.NumVars() || cells != len(s.cells) {

//line cdcl.gw:2870
			zero = append(zero[:0], trail[:eptr]...)
			for _, l = range zero {
				mems++
				vmem[l>>1].value = unset
//line cdcl.gw:2873
			}
			oldMem, oldFirst, oldMax = mem, firstLearned, maxLearned
			vars, clauses, cells = s.NumVars(), s.clauses, len(s.cells)
			bytes = uint64(vars+1)*40 + uint64(vars)*4

//line cdcl.gw:661
			if par.TrueProb >= 1.0 {
				trueProbThresh = 0x80000000
			} else {
				trueProbThresh = int(float64(par.TrueProb) * 2147483648.0)
			}

//line cdcl.gw:2900
			for k = len(vmem); k <= vars; k++ {
				mems++
				vmem = append(vmem, variable{value: unset, tloc: -1, oldval: 1})
//line cdcl.gw:2902
				heap = append(heap, 0)
				v = k
				if trueProbThresh != 0 {
					mems += 4
					if int(rng.Next()) < trueProbThresh {
						vmem[v].oldval = 0
					}
				}

//line cdcl.gw:1154
				mems++
				av = vmem[v].activity
//line cdcl.gw:1155
				h = hn
				hn++
				j = 0
//line cdcl.gw:1156
				if h > 0 {

//line cdcl.gw:1130
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1132
					mems++
					if vmem[u].activity < av {
						for {
							mems++
							heap[h] = u
//line cdcl.gw:1136
							mems++
							vmem[u].hloc = h
//line cdcl.gw:1137
							h = hp
							if h == 0 {
								break
							}
							hp = (h - 1) >> 1
							mems++
							u = heap[hp]
//line cdcl.gw:1143
							mems++
							if vmem[u].activity >= av {
								break
							}
						}
						mems++
						heap[h] = v
//line cdcl.gw:1149
						mems++
						vmem[v].hloc = h
//line cdcl.gw:1150
						j = 1
					}

//line cdcl.gw:1158
				}
				if j == 0 {
					mems += 2
					heap[h] = v
					vmem[v].hloc = h
//line cdcl.gw:1161
				}

//line cdcl.gw:2911
			}

//line cdcl.gw:712
			minLearned = (clauses-s.unaries-s.binaries)*clauseExtra +
				(cells - s.unaries - 2*s.binaries) + clauseExtra
			maxCellsUsed = minLearned + 2*s.binaries + 2
			firstLearned = minLearned + learnedSupplement
			maxLearned = firstLearned
			memsize = 1 << par.MemLog
			if maxCellsUsed > memsize || maxCellsUsed+learnedSupplement >= 0x80000000 {
				err = ErrMemory
				goto allDone
			}
			mem = make([]uint32, min(memsize, max(2*maxCellsUsed, 1<<16)))
			bytes += uint64(maxCellsUsed) * 4

//line cdcl.gw:730
			maxLit = vars + vars + 1
			lmem = make([]literal, maxLit+1)
			bytes += uint64(maxLit+1) * 16
			trail = make([]int, vars)
			bytes += uint64(vars) * 4
			bmem = make([]uint32, 2*s.binaries)
			bytes += uint64(2*s.binaries)*4 + uint64(vars)

//line cdcl.gw:756
			eptr = 0
			for l = 2; l <= maxLit; l++ {
				mems += 2
				lmem[l].reason = 0
				lmem[l].watch = 0
				lmem[l].bimpEnd = 0
//line cdcl.gw:759
			}
			cur = cells
			for c, j, jj = clauseExtra, clauses, minLearned+2; j != 0; j-- {

//line cdcl.gw:778
				for k = 0; ; {
					cur--
					i = int(s.cells[cur])
					mems++
					mem[c+k] = uint32(i &^ int(firstLit))
					k++
//line cdcl.gw:782
					if i&int(firstLit) != 0 {
						break
					}
				}

//line cdcl.gw:763
				if k <= 2 {

//line cdcl.gw:794
					if k < 2 {
						l = int(mem[c])

//line cdcl.gw:808
						v = l >> 1
						mems++
						if vmem[v].value == unset {
							mems++
							vmem[v].value = l & 1
							vmem[v].tloc = eptr
//line cdcl.gw:812
							mems++
							trail[eptr] = l
							eptr++
//line cdcl.gw:813
						} else if vmem[v].value != l&1 {
							goto unsat
						}

//line cdcl.gw:797
					} else {
						l, ll = int(mem[c]), int(mem[c+1])
						mems += 2
						lmem[l^1].bimpEnd++
//line cdcl.gw:800
						mems += 2
						lmem[ll^1].bimpEnd++
//line cdcl.gw:801
						mems++
						mem[jj] = uint32(l)
						mem[jj+1] = uint32(ll)
						jj += 2
//line cdcl.gw:802
					}

//line cdcl.gw:765
				} else {
					mems++
					mem[c-1] = uint32(k)
//line cdcl.gw:767
					l = int(mem[c])
					mems += 3
					mem[c-2] = uint32(lmem[l].watch)
					lmem[l].watch = c
//line cdcl.gw:769
					l = int(mem[c+1])
					mems += 3
					mem[c-3] = uint32(lmem[l].watch)
					lmem[l].watch = c
//line cdcl.gw:771
					c += k + clauseExtra
				}
			}
			mems++
			mem[c-clauseExtra] = 0

//line cdcl.gw:822
			for l, jj = 2, 0; l <= maxLit; l++ {
				mems++
				k = lmem[l].bimpEnd
//line cdcl.gw:824
				if k != 0 {
					mems++
					lmem[l].bimpStart = jj
					lmem[l].bimpEnd = jj
					jj += k
//line cdcl.gw:826
				}
			}
			for jj, j = minLearned+2, s.binaries; j != 0; j-- {
				mems++
				l = int(mem[jj])
				ll = int(mem[jj+1])
				jj += 2
//line cdcl.gw:830
				mems += 3
				k = lmem[l^1].bimpEnd
				bmem[k] = uint32(ll)
				lmem[l^1].bimpEnd = k + 1
//line cdcl.gw:831
				mems += 3
				k = lmem[ll^1].bimpEnd
				bmem[k] = uint32(l)
				lmem[ll^1].bimpEnd = k + 1
//line cdcl.gw:832
			}

//line cdcl.gw:852
			leveldat = make([]int, 2*vars+4)
			learn = make([]int, vars)
			stack = make([]int, 2*vars+4)
			conflictdat = make([]int, 2*vars+4)
			levstamp = make([]int, 2*vars+4)
			bytes += uint64(vars)*(8+4+8+8+8) + 12 + buckets*4
			for k = 0; k < vars; k++ {
				mems++
				levstamp[k+k] = 0
//line cdcl.gw:860
			}
			rangedist = make([]int, buckets+1) // the last one is always zero
			for k = 0; k+k < buckets; k++ {
				mems++
				rangedist[k+k] = 0
				rangedist[k+k+1] = 0
//line cdcl.gw:864
			}
			clauseHeapSize = int(par.RecycleBump >> 1)
			clauseHeap = make([]uint64, clauseHeapSize)
			bytes += uint64(clauseHeapSize) * 8

//line cdcl.gw:2338
			for k = 0; k <= vars; k++ {
				mems++
				leveldat[k+k] = -1
				leveldat[k+k+1] = 0
//line cdcl.gw:2340
			}
			mems++
			leveldat[k+k] = -1

//line cdcl.gw:2882
			for _, l = range zero {

//line cdcl.gw:808
				v = l >> 1
				mems++
				if vmem[v].value == unset {
					mems++
					vmem[v].value = l & 1
					vmem[v].tloc = eptr
//line cdcl.gw:812
					mems++
					trail[eptr] = l
					eptr++
//line cdcl.gw:813
				} else if vmem[v].value != l&1 {
					goto unsat
				}

//line cdcl.gw:2884
			}

//line cdcl.gw:2920
			for q = oldFirst; q < oldMax; q = endc + learnedExtra {
				mems++
				endc = q + int(oldMem[q-1])
				jj = endc
//line cdcl.gw:2922
				for {
					mems++
					if oldMem[endc]&signBit == 0 {
						break
					}
					endc++
				}

//line cdcl.gw:2934
				c = maxLearned

//line cdcl.gw:2964
				t = c + jj - q + learnedExtra
				if t > maxCellsUsed {
					if t >= memsize {
						err = ErrMemory
						goto allDone
					}
					bytes += uint64(t-maxCellsUsed) * 4
					maxCellsUsed = t

//line cdcl.gw:742
					if maxCellsUsed > len(mem) {
						grown := make([]uint32, min(memsize, max(2*len(mem), maxCellsUsed)))
						copy(grown, mem)
						mem = grown
					}

//line cdcl.gw:2973
				}

//line cdcl.gw:2936
				for kk, k = c, q; k < jj; k++ {
					mems++
					l = int(oldMem[k])
//line cdcl.gw:2938
					mems++
					v = vmem[l>>1].value
//line cdcl.gw:2939
					if v != unset {
						if (v^l)&1 != 0 {
							continue
						}
						break
					}
					mems++
					mem[kk] = uint32(l)
					kk++
//line cdcl.gw:2946
				}
				if k < jj {
					continue
				}
				if kk >= c+2 {
					mems += 3
					mem[c-1] = uint32(kk - c)
					mem[c-5] = oldMem[q-5]
					mem[c-4] = 0
//line cdcl.gw:2952

//line cdcl.gw:2202
					mems++
					l = int(mem[c])
//line cdcl.gw:2203
					mems += 3
					mem[c-2] = uint32(lmem[l].watch)
					lmem[l].watch = c
//line cdcl.gw:2204
					l = int(mem[c+1])
					mems += 3
					mem[c-3] = uint32(lmem[l].watch)
					lmem[l].watch = c

//line cdcl.gw:2953
					maxLearned = kk + learnedExtra
				} else if kk == c {
					goto unsat
				} else {
					mems++
					l = int(mem[c])
//line cdcl.gw:2958

//line cdcl.gw:808
					v = l >> 1
					mems++
					if vmem[v].value == unset {
						mems++
						vmem[v].value = l & 1
						vmem[v].tloc = eptr
//line cdcl.gw:812
						mems++
						trail[eptr] = l
						eptr++
//line cdcl.gw:813
					} else if vmem[v].value != l&1 {
						goto unsat
					}

//line cdcl.gw:2959
				}

//line cdcl.gw:2930
			}
			mems++
			mem[maxLearned-learnedExtra] = 0

//line cdcl.gw:2886
			lptr, prevLearned = 0, 0

//line cdcl.gw:2825
		}
		imems, mems = mems, 0

//line cdcl.gw:2321
		if par.RandProb >= 1.0 {
			randProbThresh = 0x80000000
		} else {
			randProbThresh = int(float64(par.RandProb) * 2147483648.0)
		}
		varBumpFactor = 1.0 / float64(par.VarRho)
		clauseBumpFactor = float32(1.0 / float64(par.ClauseRho))
		restartPsi = uint64(4294967296.0 * float64(par.RestartPsiFraction))
		nextCheck = checkEvery
		learnedBase = totalLearned
		doomsday = totalLearned + min(par.Doomsday, math.MaxUint64-totalLearned)

//line cdcl.gw:398
	} else {

//line cdcl.gw:486
		vars, clauses, cells = s.NumVars(), s.clauses, len(s.cells)
		rng = gbflip.New(int64(par.Seed))
		for k = 0; k < 736; k++ {
			rng.Next()
		}

//line cdcl.gw:400

//line cdcl.gw:630
		vmem = make([]variable, vars+1)
		bytes += uint64(vars+1) * 40
		for k = 1; k <= vars; k++ {
			mems++
			vmem[k].value = unset
			vmem[k].tloc = -1
//line cdcl.gw:634
		}
		heap = make([]int, vars)
		bytes += uint64(vars) * 4

//line cdcl.gw:661
		if par.TrueProb >= 1.0 {
			trueProbThresh = 0x80000000
		} else {
			trueProbThresh = int(float64(par.TrueProb) * 2147483648.0)
		}

//line cdcl.gw:644
		for k = 1; k <= vars; k++ {
			mems++
			heap[k-1] = k
//line cdcl.gw:646
		}
		for hn = vars; hn > 1; {

//line cdcl.gw:688
			t = 0x80000000 - 0x80000000%hn
			for {
				mems += 4
				r = int(rng.Next())
//line cdcl.gw:691
				if r < t {
					break
				}
			}
			h = r % hn

//line cdcl.gw:649
			hn--
			if h != hn {
				mems++
				k = heap[h]
//line cdcl.gw:652
				mems += 3
				heap[h] = heap[hn]
				heap[hn] = k
//line cdcl.gw:653
			}
		}

//line cdcl.gw:668
		for h = 0; h < vars; h++ {
			mems++
			v = heap[h]
//line cdcl.gw:670
			mems++
			vmem[v].hloc = h
//line cdcl.gw:671
			vmem[v].oldval = 1
			if trueProbThresh != 0 {
				mems += 4
				if int(rng.Next()) < trueProbThresh {
					vmem[v].oldval = 0
				}
			}
			mems++
			vmem[v].activity = 0
//line cdcl.gw:679
		}
		hn = vars

//line cdcl.gw:712
		minLearned = (clauses-s.unaries-s.binaries)*clauseExtra +
			(cells - s.unaries - 2*s.binaries) + clauseExtra
		maxCellsUsed = minLearned + 2*s.binaries + 2
		firstLearned = minLearned + learnedSupplement
		maxLearned = firstLearned
		memsize = 1 << par.MemLog
		if maxCellsUsed > memsize || maxCellsUsed+learnedSupplement >= 0x80000000 {
			err = ErrMemory
			goto allDone
		}
		mem = make([]uint32, min(memsize, max(2*maxCellsUsed, 1<<16)))
		bytes += uint64(maxCellsUsed) * 4

//line cdcl.gw:730
		maxLit = vars + vars + 1
		lmem = make([]literal, maxLit+1)
		bytes += uint64(maxLit+1) * 16
		trail = make([]int, vars)
		bytes += uint64(vars) * 4
		bmem = make([]uint32, 2*s.binaries)
		bytes += uint64(2*s.binaries)*4 + uint64(vars)

//line cdcl.gw:756
		eptr = 0
		for l = 2; l <= maxLit; l++ {
			mems += 2
			lmem[l].reason = 0
			lmem[l].watch = 0
			lmem[l].bimpEnd = 0
//line cdcl.gw:759
		}
		cur = cells
		for c, j, jj = clauseExtra, clauses, minLearned+2; j != 0; j-- {

//line cdcl.gw:778
			for k = 0; ; {
				cur--
				i = int(s.cells[cur])
				mems++
				mem[c+k] = uint32(i &^ int(firstLit))
				k++
//line cdcl.gw:782
				if i&int(firstLit) != 0 {
					break
				}
			}

//line cdcl.gw:763
			if k <= 2 {

//line cdcl.gw:794
				if k < 2 {
					l = int(mem[c])

//line cdcl.gw:808
					v = l >> 1
					mems++
					if vmem[v].value == unset {
						mems++
						vmem[v].value = l & 1
						vmem[v].tloc = eptr
//line cdcl.gw:812
						mems++
						trail[eptr] = l
						eptr++
//line cdcl.gw:813
					} else if vmem[v].value != l&1 {
						goto unsat
					}

//line cdcl.gw:797
				} else {
					l, ll = int(mem[c]), int(mem[c+1])
					mems += 2
					lmem[l^1].bimpEnd++
//line cdcl.gw:800
					mems += 2
					lmem[ll^1].bimpEnd++
//line cdcl.gw:801
					mems++
					mem[jj] = uint32(l)
					mem[jj+1] = uint32(ll)
					jj += 2
//line cdcl.gw:802
				}

//line cdcl.gw:765
			} else {
				mems++
				mem[c-1] = uint32(k)
//line cdcl.gw:767
				l = int(mem[c])
				mems += 3
				mem[c-2] = uint32(lmem[l].watch)
				lmem[l].watch = c
//line cdcl.gw:769
				l = int(mem[c+1])
				mems += 3
				mem[c-3] = uint32(lmem[l].watch)
				lmem[l].watch = c
//line cdcl.gw:771
				c += k + clauseExtra
			}
		}
		mems++
		mem[c-clauseExtra] = 0

//line cdcl.gw:822
		for l, jj = 2, 0; l <= maxLit; l++ {
			mems++
			k = lmem[l].bimpEnd
//line cdcl.gw:824
			if k != 0 {
				mems++
				lmem[l].bimpStart = jj
				lmem[l].bimpEnd = jj
				jj += k
//line cdcl.gw:826
			}
		}
		for jj, j = minLearned+2, s.binaries; j != 0; j-- {
			mems++
			l = int(mem[jj])
			ll = int(mem[jj+1])
			jj += 2
//line cdcl.gw:830
			mems += 3
			k = lmem[l^1].bimpEnd
			bmem[k] = uint32(ll)
			lmem[l^1].bimpEnd = k + 1
//line cdcl.gw:831
			mems += 3
			k = lmem[ll^1].bimpEnd
			bmem[k] = uint32(l)
			lmem[ll^1].bimpEnd = k + 1
//line cdcl.gw:832
		}

//line cdcl.gw:839
		for c = vars; c != 0; c-- {
			mems += 2
			vmem[c].stamp = 0
//line cdcl.gw:841
		}

//line cdcl.gw:852
		leveldat = make([]int, 2*vars+4)
		learn = make([]int, vars)
		stack = make([]int, 2*vars+4)
		conflictdat = make([]int, 2*vars+4)
		levstamp = make([]int, 2*vars+4)
		bytes += uint64(vars)*(8+4+8+8+8) + 12 + buckets*4
		for k = 0; k < vars; k++ {
			mems++
			levstamp[k+k] = 0
//line cdcl.gw:860
		}
		rangedist = make([]int, buckets+1) // the last one is always zero
		for k = 0; k+k < buckets; k++ {
			mems++
			rangedist[k+k] = 0
			rangedist[k+k+1] = 0
//line cdcl.gw:864
		}
		clauseHeapSize = int(par.RecycleBump >> 1)
		clauseHeap = make([]uint64, clauseHeapSize)
		bytes += uint64(clauseHeapSize) * 8

//line cdcl.gw:401
		imems, mems = mems, 0

//line cdcl.gw:2321
		if par.RandProb >= 1.0 {
			randProbThresh = 0x80000000
		} else {
			randProbThresh = int(float64(par.RandProb) * 2147483648.0)
		}
		varBumpFactor = 1.0 / float64(par.VarRho)
		clauseBumpFactor = float32(1.0 / float64(par.ClauseRho))
		restartPsi = uint64(4294967296.0 * float64(par.RestartPsiFraction))
		nextCheck = checkEvery
		learnedBase = totalLearned
		doomsday = totalLearned + min(par.Doomsday, math.MaxUint64-totalLearned)

//line cdcl.gw:2311
		recycleBump = par.RecycleBump
		nextRecycle = min(recycleBump, doomsday)
		restartU, restartV, nextRestart = 1, 1, 1

//line cdcl.gw:2338
		for k = 0; k <= vars; k++ {
			mems++
			leveldat[k+k] = -1
			leveldat[k+k+1] = 0
//line cdcl.gw:2340
		}
		mems++
		leveldat[k+k] = -1

//line cdcl.gw:2315
		llevel, warmupCycles, lptr = 0, 0, 0

//line cdcl.gw:403
	}

//line cdcl.gw:2216
startup:
	conflictLevel = 0
	fullRun = warmupCycles < par.Warmups
proceed:
	conflictSeen = false

//line cdcl.gw:2349
	ebptr = eptr
	for lptr < eptr {
		mems++
		lt = trail[lptr]
		lptr++
//line cdcl.gw:2352
		if lptr <= ebptr {
			mems++
			lat = lmem[lt].bimpEnd
//line cdcl.gw:2354
			if lat != 0 {
				l = lt

//line cdcl.gw:885
				for lbptr = eptr; ; {
					for la = lmem[l].bimpStart; la < lat; la++ {
						mems++
						ll = int(bmem[la])
//line cdcl.gw:888
						mems++
						if vmem[ll>>1].value != unset {
							if (vmem[ll>>1].value^ll)&1 != 0 {

//line cdcl.gw:1061
								if fullRun && llevel != 0 {
									if !conflictSeen {
										conflictSeen = true
										mems++
										leveldat[llevel+1] = -l
//line cdcl.gw:1065
										mems++
										conflictdat[llevel+1] = ll
//line cdcl.gw:1066
										conflictdat[llevel] = conflictLevel
										conflictLevel = llevel
//line cdcl.gw:1067
									}
								} else {
									c = -l
									goto confl
								}

//line cdcl.gw:892
							}
						} else {

//line cdcl.gw:920
							mems++
							trail[eptr] = ll
//line cdcl.gw:921
							mems++
							lmem[ll].reason = -l
//line cdcl.gw:922
							mems++
							vmem[ll>>1].value = llevel + ll&1
							vmem[ll>>1].tloc = eptr
							eptr++
//line cdcl.gw:923
							agility -= agility >> 13
							mems++
							if (vmem[ll>>1].oldval+ll)&1 != 0 {
								agility += 1 << 19
							}

//line cdcl.gw:895
						}
					}
					for {
						if lbptr == eptr {
							l = 0
							break
						}
						mems++
						l = trail[lbptr]
						lbptr++
//line cdcl.gw:903
						mems++
						lat = lmem[l].bimpEnd
//line cdcl.gw:904
						if lat != 0 {
							break
						}
					}
					if l == 0 {
						break
					}
				}

//line cdcl.gw:2357
			}
		}

//line cdcl.gw:947
		mems++
		wa = lmem[lt^1].watch
//line cdcl.gw:948
		if wa != 0 {
			for q = 0; wa != 0; wa = nextWa {

//line cdcl.gw:963
				mems++
				ll = int(mem[wa])
//line cdcl.gw:964
				if ll == lt^1 {
					mems++
					ll = int(mem[wa+1])
//line cdcl.gw:966
					mems += 2
					mem[wa] = uint32(ll)
					mem[wa+1] = uint32(lt ^ 1)
//line cdcl.gw:967
					mems++
					nextWa = int(mem[wa-2])
//line cdcl.gw:968
					mems++
					mem[wa-2] = mem[wa-3]
					mem[wa-3] = uint32(nextWa)
//line cdcl.gw:969
				} else {
					mems++
					nextWa = int(mem[wa-3])
//line cdcl.gw:971
				}

//line cdcl.gw:951

//line cdcl.gw:978
				mems++
				if vmem[ll>>1].value != unset && (vmem[ll>>1].value^ll)&1 == 0 {

//line cdcl.gw:991
					if q == 0 {
						mems++
						lmem[lt^1].watch = wa
//line cdcl.gw:993
					} else {
						mems++
						mem[q-3] = uint32(wa)
//line cdcl.gw:995
					}
					q = wa

//line cdcl.gw:981
					continue
				}

//line cdcl.gw:952

//line cdcl.gw:1005
				mems++
				sz = int(mem[wa-1])
//line cdcl.gw:1006
				for j = wa + sz - 1; j > wa+1; j-- {
					mems++
					l = int(mem[j])
//line cdcl.gw:1008
					mems++
					if vmem[l>>1].value == unset || (vmem[l>>1].value^l)&1 == 0 {
						break
					}
					if vmem[l>>1].value < 2 && llevel != 0 {

//line cdcl.gw:1018
						mems++
						sz--
						mem[wa-1] = uint32(sz)
//line cdcl.gw:1019
						if j != wa+sz {
							mems += 2
							mem[j] = mem[wa+sz]
//line cdcl.gw:1021
						}
						mems++
						mem[wa+sz] = uint32(l) + signBit

//line cdcl.gw:1014
					}
				}

//line cdcl.gw:953
				if j > wa+1 {

//line cdcl.gw:1025
					mems += 2
					mem[wa+1] = uint32(l)
					mem[j] = uint32(lt ^ 1)
//line cdcl.gw:1026
					mems++
					mem[wa-3] = uint32(lmem[l].watch)
//line cdcl.gw:1027
					mems++
					lmem[l].watch = wa
//line cdcl.gw:1028
					continue

//line cdcl.gw:955
				}

//line cdcl.gw:991
				if q == 0 {
					mems++
					lmem[lt^1].watch = wa
//line cdcl.gw:993
				} else {
					mems++
					mem[q-3] = uint32(wa)
//line cdcl.gw:995
				}
				q = wa

//line cdcl.gw:957

//line cdcl.gw:1036
				if vmem[ll>>1].value != unset {

//line cdcl.gw:1074
					if fullRun && llevel != 0 {
						if !conflictSeen {
							conflictSeen = true
							mems++
							leveldat[llevel+1] = wa
//line cdcl.gw:1078
							mems++
							conflictdat[llevel] = conflictLevel
							conflictLevel = llevel
//line cdcl.gw:1079
						}
					} else {
						c = wa
						goto confl
					}

//line cdcl.gw:1038
				} else {
					mems++
					trail[eptr] = ll
//line cdcl.gw:1040
					mems++
					vmem[ll>>1].tloc = eptr
					eptr++
//line cdcl.gw:1041
					vmem[ll>>1].value = llevel + ll&1
					agility -= agility >> 13
					mems++
					if (vmem[ll>>1].oldval+ll)&1 != 0 {
						agility += 1 << 19
					}
					mems++
					lmem[ll].reason = wa
//line cdcl.gw:1048
					mems++
					lat = lmem[ll].bimpEnd
//line cdcl.gw:1049
					if lat != 0 {
						l = ll

//line cdcl.gw:885
						for lbptr = eptr; ; {
							for la = lmem[l].bimpStart; la < lat; la++ {
								mems++
								ll = int(bmem[la])
//line cdcl.gw:888
								mems++
								if vmem[ll>>1].value != unset {
									if (vmem[ll>>1].value^ll)&1 != 0 {

//line cdcl.gw:1061
										if fullRun && llevel != 0 {
											if !conflictSeen {
												conflictSeen = true
												mems++
												leveldat[llevel+1] = -l
//line cdcl.gw:1065
												mems++
												conflictdat[llevel+1] = ll
//line cdcl.gw:1066
												conflictdat[llevel] = conflictLevel
												conflictLevel = llevel
//line cdcl.gw:1067
											}
										} else {
											c = -l
											goto confl
										}

//line cdcl.gw:892
									}
								} else {

//line cdcl.gw:920
									mems++
									trail[eptr] = ll
//line cdcl.gw:921
									mems++
									lmem[ll].reason = -l
//line cdcl.gw:922
									mems++
									vmem[ll>>1].value = llevel + ll&1
									vmem[ll>>1].tloc = eptr
									eptr++
//line cdcl.gw:923
									agility -= agility >> 13
									mems++
									if (vmem[ll>>1].oldval+ll)&1 != 0 {
										agility += 1 << 19
									}

//line cdcl.gw:895
								}
							}
							for {
								if lbptr == eptr {
									l = 0
									break
								}
								mems++
								l = trail[lbptr]
								lbptr++
//line cdcl.gw:903
								mems++
								lat = lmem[l].bimpEnd
//line cdcl.gw:904
								if lat != 0 {
									break
								}
							}
							if l == 0 {
								break
							}
						}

//line cdcl.gw:1052
					}
				}

//line cdcl.gw:958
			}

//line cdcl.gw:991
			if q == 0 {
				mems++
				lmem[lt^1].watch = wa
//line cdcl.gw:993
			} else {
				mems++
				mem[q-3] = uint32(wa)
//line cdcl.gw:995
			}
			q = wa

//line cdcl.gw:960
		}

//line cdcl.gw:2360
	}

//line cdcl.gw:2222

//line cdcl.gw:2289
	if mems >= par.Timeout {
		err = ErrTimeout
		goto allDone
	}
	if mems >= nextCheck {
		nextCheck = mems + checkEvery
		if e := ctx.Err(); e != nil {
			err = e
			goto allDone
		}
	}

//line cdcl.gw:2223
	if eptr == vars {
		if conflictLevel == 0 {

//line cdcl.gw:2633
			l = 0
			for ai > 0 && acheck[ai-1] > llevel {
				ai--
			}
			for ; ai < len(asm); ai++ {

//line cdcl.gw:2647
				t = 0
				if ai > 0 {
					t = acheck[ai-1]
				}
				mems++
				u = int(asm[ai])
				v = vmem[u>>1].value
//line cdcl.gw:2652
				if v == unset {
					l, acheck[ai] = u, llevel+2
					ai++
					break
				}
				if (v^u)&1 == 0 {
					acheck[ai] = max(t, v&^1)
				} else if conflictLevel == 0 {
					l = u
					goto failed
				} else {
					acheck[ai] = max(t, llevel)
				}

//line cdcl.gw:2639
			}

//line cdcl.gw:2226
			goto satisfied
		}
		goto finishFull
	}
	if conflictLevel == 0 {

//line cdcl.gw:2241
		if totalLearned >= doomsday {
			err = ErrDoomsday
			goto allDone
		}
		if totalLearned >= nextRecycle {
			fullRun = true
		} else if totalLearned >= nextRestart {

//line cdcl.gw:2516
			if restartU&-restartU == restartV {
				restartU++
				restartV = 1
				restartThresh = restartPsi
//line cdcl.gw:2518
			} else {
				restartV <<= 1
				restartThresh += restartThresh >> 4
//line cdcl.gw:2520
			}
			nextRestart = min(totalLearned+uint64(restartV), doomsday)
			if uint64(agility) <= restartThresh {

//line cdcl.gw:2534
				actualRestarts++
				if llevel != 0 {
					for {
						mems++
						v = heap[0]
//line cdcl.gw:2538
						mems++
						if vmem[v].value == unset {
							break
						}

//line cdcl.gw:1167
						mems++
						vmem[v].hloc = -1
//line cdcl.gw:1168
						hn--
						if hn != 0 {
							mems++
							u = heap[hn]
//line cdcl.gw:1171
							mems++
							au = vmem[u].activity
//line cdcl.gw:1172
							for h, hp = 0, 1; hp < hn; h, hp = hp, 2*hp+1 {

//line cdcl.gw:1185
								mems += 2
								av = vmem[heap[hp]].activity
//line cdcl.gw:1186
								if hp+1 < hn {
									mems += 2
									if vmem[heap[hp+1]].activity > av {
										hp++
										av = vmem[heap[hp]].activity
//line cdcl.gw:1190
									}
								}

//line cdcl.gw:1174
								if au >= av {
									break
								}
								mems++
								heap[h] = heap[hp]
//line cdcl.gw:1178
								mems++
								vmem[heap[hp]].hloc = h
//line cdcl.gw:1179
							}
							mems++
							heap[h] = u
//line cdcl.gw:1181
							mems++
							vmem[u].hloc = h
//line cdcl.gw:1182
						}

//line cdcl.gw:2543
					}
					mems++
					av = vmem[v].activity
//line cdcl.gw:2545
					for jumplev = 0; jumplev < llevel; jumplev += 2 {
						mems += 2
						v = trail[leveldat[jumplev+2]] >> 1
//line cdcl.gw:2547
						mems++
						if vmem[v].activity < av {
							break
						}
					}
					if jumplev < llevel {

//line cdcl.gw:2368
						mems++
						k = leveldat[jumplev+2]
//line cdcl.gw:2369
						for eptr > k {
							eptr--
							mems++
							l = trail[eptr]
							v = l >> 1
//line cdcl.gw:2371
							mems += 2
							vmem[v].oldval = vmem[v].value
//line cdcl.gw:2372
							mems++
							vmem[v].value = unset
//line cdcl.gw:2373
							mems++
							lmem[l].reason = 0
//line cdcl.gw:2374
							if eptr < lptr {
								mems++
								if vmem[v].hloc < 0 {

//line cdcl.gw:1154
									mems++
									av = vmem[v].activity
//line cdcl.gw:1155
									h = hn
									hn++
									j = 0
//line cdcl.gw:1156
									if h > 0 {

//line cdcl.gw:1130
										hp = (h - 1) >> 1
										mems++
										u = heap[hp]
//line cdcl.gw:1132
										mems++
										if vmem[u].activity < av {
											for {
												mems++
												heap[h] = u
//line cdcl.gw:1136
												mems++
												vmem[u].hloc = h
//line cdcl.gw:1137
												h = hp
												if h == 0 {
													break
												}
												hp = (h - 1) >> 1
												mems++
												u = heap[hp]
//line cdcl.gw:1143
												mems++
												if vmem[u].activity >= av {
													break
												}
											}
											mems++
											heap[h] = v
//line cdcl.gw:1149
											mems++
											vmem[v].hloc = h
//line cdcl.gw:1150
											j = 1
										}

//line cdcl.gw:1158
									}
									if j == 0 {
										mems += 2
										heap[h] = v
										vmem[v].hloc = h
//line cdcl.gw:1161
									}

//line cdcl.gw:2378
								}
							}
						}
						lptr = eptr
						llevel = jumplev

//line cdcl.gw:2554
					}
				}
				warmupCycles = 0
				goto startup

//line cdcl.gw:2524
			}

//line cdcl.gw:2249
		}

//line cdcl.gw:2232
	}

//line cdcl.gw:2256
	if s.trace != nil {

//line cdcl.gw:2277
		t := make([]Lit, eptr)
		for i := 0; i < eptr; i++ {
			t[i] = Lit(trail[i])
		}
		s.trace(llevel>>1, t)

//line cdcl.gw:2258
	}

//line cdcl.gw:2633
	l = 0
	for ai > 0 && acheck[ai-1] > llevel {
		ai--
	}
	for ; ai < len(asm); ai++ {

//line cdcl.gw:2647
		t = 0
		if ai > 0 {
			t = acheck[ai-1]
		}
		mems++
		u = int(asm[ai])
		v = vmem[u>>1].value
//line cdcl.gw:2652
		if v == unset {
			l, acheck[ai] = u, llevel+2
			ai++
			break
		}
		if (v^u)&1 == 0 {
			acheck[ai] = max(t, v&^1)
		} else if conflictLevel == 0 {
			l = u
			goto failed
		} else {
			acheck[ai] = max(t, llevel)
		}

//line cdcl.gw:2639
	}

//line cdcl.gw:2260
	llevel += 2
	if l == 0 {

//line cdcl.gw:1202
		h = 0
		if randProbThresh != 0 {
			mems += 4
			h = int(rng.Next())
//line cdcl.gw:1205
			if h < randProbThresh {

//line cdcl.gw:688
				t = 0x80000000 - 0x80000000%hn
				for {
					mems += 4
					r = int(rng.Next())
//line cdcl.gw:691
					if r < t {
						break
					}
				}
				h = r % hn

//line cdcl.gw:1207
				mems++
				v = heap[h]
//line cdcl.gw:1208
				mems++
				if vmem[v].value != unset {
					h = 0
				}
			} else {
				h = 0
			}
		}
		if h == 0 {
			for {
				mems++
				v = heap[0]
//line cdcl.gw:1219

//line cdcl.gw:1167
				mems++
				vmem[v].hloc = -1
//line cdcl.gw:1168
				hn--
				if hn != 0 {
					mems++
					u = heap[hn]
//line cdcl.gw:1171
					mems++
					au = vmem[u].activity
//line cdcl.gw:1172
					for h, hp = 0, 1; hp < hn; h, hp = hp, 2*hp+1 {

//line cdcl.gw:1185
						mems += 2
						av = vmem[heap[hp]].activity
//line cdcl.gw:1186
						if hp+1 < hn {
							mems += 2
							if vmem[heap[hp+1]].activity > av {
								hp++
								av = vmem[heap[hp]].activity
//line cdcl.gw:1190
							}
						}

//line cdcl.gw:1174
						if au >= av {
							break
						}
						mems++
						heap[h] = heap[hp]
//line cdcl.gw:1178
						mems++
						vmem[heap[hp]].hloc = h
//line cdcl.gw:1179
					}
					mems++
					heap[h] = u
//line cdcl.gw:1181
					mems++
					vmem[u].hloc = h
//line cdcl.gw:1182
				}

//line cdcl.gw:1220
				mems++
				if vmem[v].value == unset {
					break
				}
			}
		}
		mems++
		l = v + v + vmem[v].oldval&1

//line cdcl.gw:2263
	}
	mems++
	lmem[l].reason = 0
//line cdcl.gw:2265
	nodes++
	mems++
	leveldat[llevel] = eptr
//line cdcl.gw:2267
	mems++
	trail[eptr] = l
	eptr++
//line cdcl.gw:2268
	mems++
	vmem[l>>1].tloc = lptr
//line cdcl.gw:2269
	vmem[l>>1].value = llevel + l&1
	agility -= agility >> 13

//line cdcl.gw:2234
	goto proceed

//line cdcl.gw:2426
finishFull:
	if totalLearned >= nextRecycle {

//line cdcl.gw:1956
		recyclePoint = maxLearned
		minrange, maxrange = buckets, 0
		asserts = 0
		for k = 0; k < vars; k++ {
			mems++
			levstamp[k+k+1] = 0
//line cdcl.gw:1961
		}
		for h, c = 0, firstLearned; c < maxLearned; h, c = h+1, endc+learnedExtra {
			mems++
			endc = c + int(mem[c-1])
//line cdcl.gw:1964

//line cdcl.gw:1901
			mems++
			l = int(mem[c])
//line cdcl.gw:1902
			mems++
			if lmem[l].reason == c {
				mems++
				if vmem[l>>1].value&^1 != 0 {
					mems++
					mem[c-4] = 0
					asserts++
//line cdcl.gw:1907
				} else {
					v = buckets + 1
					mems++
					mem[c-4] = buckets + 1
//line cdcl.gw:1910
					goto rangeSet
				}
			} else {

//line cdcl.gw:1927
				p, q = 0, 0
				for k = c + int(mem[c-1]) - 1; k >= c; k-- {
					mems += 2
					l = int(mem[k])
					v = vmem[l>>1].value
//line cdcl.gw:1930
					if v < 2 {
						if (v^l)&1 != 0 {
							continue
						}
						v = buckets + 1
						mems++
						mem[c-4] = buckets + 1
//line cdcl.gw:1936
						goto rangeSet
					}
					mems++
					if levstamp[(v&^1)+1] < c {
						mems++
						levstamp[(v&^1)+1] = c
						q++
//line cdcl.gw:1941
					}
					if levstamp[(v&^1)+1] == c && (l^v)&1 == 0 {
						mems++
						levstamp[(v&^1)+1] = c + 1
						p++
//line cdcl.gw:1944
					}
				}

//line cdcl.gw:1914
				v = int(buckets / badlevel * float64(float32(p)+float32(par.Alpha*float32(q-p))))
				if v >= buckets {
					v = buckets - 1
				}
				mems++
				mem[c-4] = uint32(v)
//line cdcl.gw:1919
				minrange, maxrange = min(minrange, v), max(maxrange, v)
				mems += 2
				rangedist[v]++
//line cdcl.gw:1921
			}
		rangeSet:

//line cdcl.gw:1965

//line cdcl.gw:1973
			for {
				mems++
				if mem[endc]&signBit == 0 {
					break
				}
				endc++
			}

//line cdcl.gw:1966
		}
		budget = h / 2
		prevLearned = 0

//line cdcl.gw:2429
	} else {
		warmupCycles++
	}
	mems++
	leveldat[llevel+2] = eptr
//line cdcl.gw:2433
	minjumplev = maxLit
learnFull:
	if conflictLevel == 0 {
		goto learnedFull
	}
	mems++
	jumplev = conflictLevel
	conflictLevel = conflictdat[conflictLevel]
//line cdcl.gw:2439

//line cdcl.gw:2368
	mems++
	k = leveldat[jumplev+2]
//line cdcl.gw:2369
	for eptr > k {
		eptr--
		mems++
		l = trail[eptr]
		v = l >> 1
//line cdcl.gw:2371
		mems += 2
		vmem[v].oldval = vmem[v].value
//line cdcl.gw:2372
		mems++
		vmem[v].value = unset
//line cdcl.gw:2373
		mems++
		lmem[l].reason = 0
//line cdcl.gw:2374
		if eptr < lptr {
			mems++
			if vmem[v].hloc < 0 {

//line cdcl.gw:1154
				mems++
				av = vmem[v].activity
//line cdcl.gw:1155
				h = hn
				hn++
				j = 0
//line cdcl.gw:1156
				if h > 0 {

//line cdcl.gw:1130
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1132
					mems++
					if vmem[u].activity < av {
						for {
							mems++
							heap[h] = u
//line cdcl.gw:1136
							mems++
							vmem[u].hloc = h
//line cdcl.gw:1137
							h = hp
							if h == 0 {
								break
							}
							hp = (h - 1) >> 1
							mems++
							u = heap[hp]
//line cdcl.gw:1143
							mems++
							if vmem[u].activity >= av {
								break
							}
						}
						mems++
						heap[h] = v
//line cdcl.gw:1149
						mems++
						vmem[v].hloc = h
//line cdcl.gw:1150
						j = 1
					}

//line cdcl.gw:1158
				}
				if j == 0 {
					mems += 2
					heap[h] = v
					vmem[v].hloc = h
//line cdcl.gw:1161
				}

//line cdcl.gw:2378
			}
		}
	}
	lptr = eptr
	llevel = jumplev

//line cdcl.gw:2440
	mems++
	c = leveldat[llevel+1]
//line cdcl.gw:2441
	if c < 0 {
		mems++
		l = -c
		ll = conflictdat[llevel+1]
//line cdcl.gw:2443
	}
	goto prepClause
storeClause:

//line cdcl.gw:2458
	if trivialLearning && conflictLevel != 0 {
		cellsPrelearned -= float64(prelearnedSize)
		cellsLearned -= float64(learnedSize)
		totalLearned--
		trivials--
//line cdcl.gw:2461
	} else {
		if jumplev <= minjumplev {
			if jumplev < minjumplev {
				minjumplev = jumplev
				nextLearned = 0
//line cdcl.gw:2465
			}
			mems++
			conflictdat[llevel] = nextLearned
			conflictdat[llevel+1] = lll
//line cdcl.gw:2467
			nextLearned = llevel
		}
		if learnedSize == 1 {
			mems++
			leveldat[llevel+1] = 0
//line cdcl.gw:2471
			if s.proof != nil {
				s.writeProof([]uint32{uint32(lll)}, false)
			}
		} else {

//line cdcl.gw:1753
			if prevLearned != 0 {
				mems++
				l = int(mem[prevLearned])
//line cdcl.gw:1755
				if !trivialLearning {
					mems++
					if lmem[l].reason == 0 {
						mems++
						if vmem[l>>1].value == unset {

//line cdcl.gw:1785
							mems++
							for k, q = int(mem[prevLearned-1])-1, learnedSize; q != 0 && k >= q; k-- {
								mems += 2
								l = int(mem[prevLearned+k])
								r = vmem[l>>1].value &^ 1
//line cdcl.gw:1788
								if l == lll || r <= jumplev {
									mems++
									if vmem[l>>1].stamp == curstamp {
										q--
									}
								}
							}
							if q == 0 {
								maxLearned = prevLearned
								discards++
								c = prevLearned
								mems++
								mem[c-5] = 0
//line cdcl.gw:1799
								mems++
								l = int(mem[c])
								r = int(mem[c-2])
//line cdcl.gw:1800

//line cdcl.gw:1527
								mems++
								for wa, q = lmem[l].watch, 0; wa != c; q, wa = wa, nextWa {
									mems++
									p = int(mem[wa])
//line cdcl.gw:1530
									mems++
									if p == l {
										nextWa = int(mem[wa-2])
									} else {
										nextWa = int(mem[wa-3])
									}
								}
								if q == 0 {
									mems++
									lmem[l].watch = r
//line cdcl.gw:1539
								} else if p == l {
									mems++
									mem[q-2] = uint32(r)
//line cdcl.gw:1541
								} else {
									mems++
									mem[q-3] = uint32(r)
//line cdcl.gw:1543
								}

//line cdcl.gw:1801
								mems += 2
								l = int(mem[c+1])
								r = int(mem[c-3])
//line cdcl.gw:1802

//line cdcl.gw:1527
								mems++
								for wa, q = lmem[l].watch, 0; wa != c; q, wa = wa, nextWa {
									mems++
									p = int(mem[wa])
//line cdcl.gw:1530
									mems++
									if p == l {
										nextWa = int(mem[wa-2])
									} else {
										nextWa = int(mem[wa-3])
									}
								}
								if q == 0 {
									mems++
									lmem[l].watch = r
//line cdcl.gw:1539
								} else if p == l {
									mems++
									mem[q-2] = uint32(r)
//line cdcl.gw:1541
								} else {
									mems++
									mem[q-3] = uint32(r)
//line cdcl.gw:1543
								}

//line cdcl.gw:1803
							}

//line cdcl.gw:1761
						}
					}
				}
			}
			c = maxLearned
			maxLearned += learnedSize + learnedExtra
			if maxLearned > maxCellsUsed {
				if maxLearned >= memsize {
					err = ErrMemory
					goto allDone
				}
				bytes += uint64(maxLearned-maxCellsUsed) * 4
				maxCellsUsed = maxLearned

//line cdcl.gw:742
				if maxCellsUsed > len(mem) {
					grown := make([]uint32, min(memsize, max(2*len(mem), maxCellsUsed)))
					copy(grown, mem)
					mem = grown
				}

//line cdcl.gw:1775
			}
			mems++
			mem[c+learnedSize] = 0

//line cdcl.gw:1811
			if mem[c-5] != 0 {
				panic("sat: this can't happen (bumps)")
			}
			mem[c-1] = uint32(learnedSize)
			mems++
			mem[c] = uint32(lll)
//line cdcl.gw:1816
			mems += 2
			mem[c-2] = uint32(lmem[lll].watch)
//line cdcl.gw:1817
			mems++
			lmem[lll].watch = c
//line cdcl.gw:1818
			if trivialLearning {
				for j, k = 1, jumplev; k != 0; j, k = j+1, k-2 {
					mems += 2
					l = trail[leveldat[k]] ^ 1
//line cdcl.gw:1821
					if j == 1 {
						mems += 3
						mem[c-3] = uint32(lmem[l].watch)
						lmem[l].watch = c
//line cdcl.gw:1823
					}
					mems++
					mem[c+j] = uint32(l)
//line cdcl.gw:1825
				}
			} else {

//line cdcl.gw:1831
				for k, j, jj = 1, 0, 1; k < learnedSize; j++ {
					mems++
					l = learn[j]
//line cdcl.gw:1833
					mems++
					if vmem[l>>1].stamp == curstamp {
						mems++
						r = vmem[l>>1].value
//line cdcl.gw:1836
						if jj != 0 && r >= jumplev {
							mems++
							mem[c+1] = uint32(l)
//line cdcl.gw:1838
							mems += 2
							mem[c-3] = uint32(lmem[l].watch)
//line cdcl.gw:1839
							mems++
							lmem[l].watch = c
//line cdcl.gw:1840
							jj = 0
						} else {
							mems++
							mem[c+k+jj] = uint32(l)
//line cdcl.gw:1843
						}
						k++
					}
				}

//line cdcl.gw:1828
			}

//line cdcl.gw:1738
			prevLearned = c
			if s.proof != nil && learnedSize <= par.LearnSave {
				s.writeProof(mem[c:c+learnedSize], false)
			}

//line cdcl.gw:2476
			mems++
			leveldat[llevel+1] = c
//line cdcl.gw:2477
		}
	}

//line cdcl.gw:2447
	goto learnFull
learnedFull:

//line cdcl.gw:2483
	if recyclePoint != 0 {
		jumplev = 0
	} else {
		jumplev = minjumplev
	}

//line cdcl.gw:2368
	mems++
	k = leveldat[jumplev+2]
//line cdcl.gw:2369
	for eptr > k {
		eptr--
		mems++
		l = trail[eptr]
		v = l >> 1
//line cdcl.gw:2371
		mems += 2
		vmem[v].oldval = vmem[v].value
//line cdcl.gw:2372
		mems++
		vmem[v].value = unset
//line cdcl.gw:2373
		mems++
		lmem[l].reason = 0
//line cdcl.gw:2374
		if eptr < lptr {
			mems++
			if vmem[v].hloc < 0 {

//line cdcl.gw:1154
				mems++
				av = vmem[v].activity
//line cdcl.gw:1155
				h = hn
				hn++
				j = 0
//line cdcl.gw:1156
				if h > 0 {

//line cdcl.gw:1130
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1132
					mems++
					if vmem[u].activity < av {
						for {
							mems++
							heap[h] = u
//line cdcl.gw:1136
							mems++
							vmem[u].hloc = h
//line cdcl.gw:1137
							h = hp
							if h == 0 {
								break
							}
							hp = (h - 1) >> 1
							mems++
							u = heap[hp]
//line cdcl.gw:1143
							mems++
							if vmem[u].activity >= av {
								break
							}
						}
						mems++
						heap[h] = v
//line cdcl.gw:1149
						mems++
						vmem[v].hloc = h
//line cdcl.gw:1150
						j = 1
					}

//line cdcl.gw:1158
				}
				if j == 0 {
					mems += 2
					heap[h] = v
					vmem[v].hloc = h
//line cdcl.gw:1161
				}

//line cdcl.gw:2378
			}
		}
	}
	lptr = eptr
	llevel = jumplev

//line cdcl.gw:2489
	if jumplev == minjumplev {

//line cdcl.gw:2500
		for nextLearned != 0 {
			mems++
			lll = conflictdat[nextLearned+1]
//line cdcl.gw:2502
			mems++
			c = leveldat[nextLearned+1]
//line cdcl.gw:2503
			nextLearned = conflictdat[nextLearned]
			mems++
			vmem[lll>>1].value = llevel + lll&1
			vmem[lll>>1].tloc = eptr
//line cdcl.gw:2505
			mems++
			lmem[lll].reason = c
//line cdcl.gw:2506
			mems++
			trail[eptr] = lll
			eptr++
//line cdcl.gw:2507
		}

//line cdcl.gw:2491
	}

//line cdcl.gw:1275
	varBump *= varBumpFactor
	clauseBump *= clauseBumpFactor

//line cdcl.gw:2493
	if recyclePoint != 0 {

//line cdcl.gw:1999
		mems++
		j = minrange
		sz = asserts + rangedist[j]
//line cdcl.gw:2000
		for sz < budget && j < maxrange {
			j++
			mems++
			sz += rangedist[j]
//line cdcl.gw:2002
		}
		if sz > budget {

//line cdcl.gw:2078
			t = sz - budget
			jj = min(rangedist[j]-t, clauseHeapSize)
			if jj <= 0 {
				j--
			} else {

//line cdcl.gw:2094
				for h, c = 0, firstLearned; h < jj; c = endc + learnedExtra {
					if c >= recyclePoint {
						panic("sat: this can't happen (rangedist1)")
					}
					mems++
					endc = c + int(mem[c-1])
//line cdcl.gw:2099

//line cdcl.gw:1973
					for {
						mems++
						if mem[endc]&signBit == 0 {
							break
						}
						endc++
					}

//line cdcl.gw:2100
					mems++
					if int(mem[c-4]) == j {
						clauseHeap[h] = uint64(mem[c-5])<<32 + uint64(c)
						h++
//line cdcl.gw:2103
					}
				}

//line cdcl.gw:2084

//line cdcl.gw:2107
				for h = jj >> 1; h != 0; {
					q = h + h
					h--
					p = h
//line cdcl.gw:2109
					mems++
					accum = clauseHeap[p]
//line cdcl.gw:2110

//line cdcl.gw:2116
					for q <= jj {
						if q == jj {
							q--
						} else {
							mems += 2
							if clauseHeap[q-1] < clauseHeap[q] {
								q--
							}
						}
						if accum <= clauseHeap[q] {
							break
						}
						mems++
						clauseHeap[p] = clauseHeap[q]
//line cdcl.gw:2129
						p, q = q, q+q+2
					}
					mems++
					clauseHeap[p] = accum

//line cdcl.gw:2111
				}

//line cdcl.gw:2085

//line cdcl.gw:2138
				for ; ; c = endc + learnedExtra {
					if c >= recyclePoint {
						panic("sat: this can't happen (rangedist2)")
					}
					mems++
					if int(mem[c-4]) == j {
						mems++
						accum = uint64(mem[c-5])<<32 + uint64(c)
//line cdcl.gw:2145
						mems++
						if accum < clauseHeap[0] {
							mems++
							mem[c-4] = uint32(j + 1)
//line cdcl.gw:2148
							if t--; t == 0 {
								break
							}
						} else {
							mems++
							mem[int(clauseHeap[0]&0xffffffff)-4] = uint32(j + 1)
//line cdcl.gw:2153
							if t--; t == 0 {
								break
							}
							p, q = 0, 2

//line cdcl.gw:2116
							for q <= jj {
								if q == jj {
									q--
								} else {
									mems += 2
									if clauseHeap[q-1] < clauseHeap[q] {
										q--
									}
								}
								if accum <= clauseHeap[q] {
									break
								}
								mems++
								clauseHeap[p] = clauseHeap[q]
//line cdcl.gw:2129
								p, q = q, q+q+2
							}
							mems++
							clauseHeap[p] = accum

//line cdcl.gw:2158
						}
					}
					mems++
					endc = c + int(mem[c-1])
//line cdcl.gw:2161

//line cdcl.gw:1973
					for {
						mems++
						if mem[endc]&signBit == 0 {
							break
						}
						endc++
					}

//line cdcl.gw:2162
				}

//line cdcl.gw:2086
			}

//line cdcl.gw:2005
		}
		for k = minrange >> 1; k+k <= maxrange; k++ {
			mems++
			rangedist[k+k] = 0
			rangedist[k+k+1] = 0
//line cdcl.gw:2008
		}
		for h, cc, c = 0, firstLearned, firstLearned; c < maxLearned; c = endc + learnedExtra {

//line cdcl.gw:2020
			mems++
			endc = c + int(mem[c-1])
			jj = endc
//line cdcl.gw:2021
			for {
				mems++
				if mem[endc]&signBit == 0 {
					break
				}
				mems++
				mem[endc] = 0
				endc++
//line cdcl.gw:2027
			}
			if c < recyclePoint {
				mems++
				if int(mem[c-4]) > j {
					continue
				}
			}
			for kk, k = cc, c; k < jj; k++ {
				mems++
				l = int(mem[k])
//line cdcl.gw:2036
				mems++
				v = vmem[l>>1].value
//line cdcl.gw:2037
				if v != unset {
					if (v^l)&1 != 0 {
						continue
					}
					break
				}
				mems++
				mem[kk] = uint32(l)
				kk++
//line cdcl.gw:2044
			}
			if k < jj {
				continue
			}
			h++

//line cdcl.gw:2172
			if kk >= cc+2 {
				mems += 3
				mem[cc-1] = uint32(kk - cc)
				mem[cc-5] = mem[c-5]
				cc = kk + learnedExtra
//line cdcl.gw:2174
			} else if kk == cc {
				goto unsat
			} else {
				mems++
				l = int(mem[cc])
//line cdcl.gw:2178
				mems++
				vmem[l>>1].value = l & 1
				vmem[l>>1].tloc = eptr
//line cdcl.gw:2179
				mems++
				trail[eptr] = l
				eptr++
//line cdcl.gw:2180
			}

//line cdcl.gw:2011
		}
		maxLearned = cc
		prevLearned = 0
//line cdcl.gw:2013
		mems++
		mem[maxLearned-learnedExtra] = 0

//line cdcl.gw:2188
		for l = 2; l <= maxLit; l++ {
			mems++
			lmem[l].watch = 0
//line cdcl.gw:2190
		}
		for c = clauseExtra; c < minLearned; c = endc + clauseExtra {
			mems++
			endc = c + int(mem[c-1])
//line cdcl.gw:2193

//line cdcl.gw:2202
			mems++
			l = int(mem[c])
//line cdcl.gw:2203
			mems += 3
			mem[c-2] = uint32(lmem[l].watch)
			lmem[l].watch = c
//line cdcl.gw:2204
			l = int(mem[c+1])
			mems += 3
			mem[c-3] = uint32(lmem[l].watch)
			lmem[l].watch = c

//line cdcl.gw:2194

//line cdcl.gw:1973
			for {
				mems++
				if mem[endc]&signBit == 0 {
					break
				}
				endc++
			}

//line cdcl.gw:2195
		}
		for c = firstLearned; c < maxLearned; c = endc + learnedExtra {
			mems++
			endc = c + int(mem[c-1])
//line cdcl.gw:2198

//line cdcl.gw:2202
			mems++
			l = int(mem[c])
//line cdcl.gw:2203
			mems += 3
			mem[c-2] = uint32(lmem[l].watch)
			lmem[l].watch = c
//line cdcl.gw:2204
			l = int(mem[c+1])
			mems += 3
			mem[c-3] = uint32(lmem[l].watch)
			lmem[l].watch = c

//line cdcl.gw:2199
		}

//line cdcl.gw:1984
		recyclePoint = 0

//line cdcl.gw:2495
		recycleBump += par.RecycleInc
		nextRecycle = min(totalLearned+recycleBump, doomsday)
	}

//line cdcl.gw:2450
	goto startup

//line cdcl.gw:2392
confl:
	if llevel == 0 {
		goto unsat
	}
prepClause:

//line cdcl.gw:1320
	oldptr, jumplev, xnew, clevels = 0, 0, 0, 0

//line cdcl.gw:1378
	if curstamp >= 0xfffffffe {
		for k = 1; k <= vars; k++ {
			mems += 2
			vmem[k].stamp = 0
			levstamp[k+k-2] = 0
//line cdcl.gw:1381
		}
		curstamp = 1
	} else {
		curstamp += 3
	}

//line cdcl.gw:1322
	if c < 0 {

//line cdcl.gw:1361
		mems++
		tl = vmem[ll>>1].tloc
//line cdcl.gw:1362
		mems++
		vmem[ll>>1].stamp = curstamp
//line cdcl.gw:1363
		l = ll

//line cdcl.gw:1113
		v = l >> 1
		mems++
		av = vmem[v].activity + varBump
//line cdcl.gw:1115
		mems++
		vmem[v].activity = av
//line cdcl.gw:1116
		if av >= 1e100 {

//line cdcl.gw:1235
			for vv := 1; vv <= vars; vv++ {
				mems++
				a := vmem[vv].activity
//line cdcl.gw:1237
				if a != 0 {
					mems++
					vmem[vv].activity = max(a*1e-100, tiny)
//line cdcl.gw:1239
				}
			}
			varBump *= 1e-100

//line cdcl.gw:1118
		}
		mems++
		h = vmem[v].hloc
//line cdcl.gw:1120
		if h > 0 {

//line cdcl.gw:1130
			hp = (h - 1) >> 1
			mems++
			u = heap[hp]
//line cdcl.gw:1132
			mems++
			if vmem[u].activity < av {
				for {
					mems++
					heap[h] = u
//line cdcl.gw:1136
					mems++
					vmem[u].hloc = h
//line cdcl.gw:1137
					h = hp
					if h == 0 {
						break
					}
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1143
					mems++
					if vmem[u].activity >= av {
						break
					}
				}
				mems++
				heap[h] = v
//line cdcl.gw:1149
				mems++
				vmem[v].hloc = h
//line cdcl.gw:1150
				j = 1
			}

//line cdcl.gw:1122
		}

//line cdcl.gw:1365
		l = -c
		mems++
		if vmem[l>>1].tloc > tl {
			tl = vmem[l>>1].tloc
		}
		mems++
		vmem[l>>1].stamp = curstamp

//line cdcl.gw:1113
		v = l >> 1
		mems++
		av = vmem[v].activity + varBump
//line cdcl.gw:1115
		mems++
		vmem[v].activity = av
//line cdcl.gw:1116
		if av >= 1e100 {

//line cdcl.gw:1235
			for vv := 1; vv <= vars; vv++ {
				mems++
				a := vmem[vv].activity
//line cdcl.gw:1237
				if a != 0 {
					mems++
					vmem[vv].activity = max(a*1e-100, tiny)
//line cdcl.gw:1239
				}
			}
			varBump *= 1e-100

//line cdcl.gw:1118
		}
		mems++
		h = vmem[v].hloc
//line cdcl.gw:1120
		if h > 0 {

//line cdcl.gw:1130
			hp = (h - 1) >> 1
			mems++
			u = heap[hp]
//line cdcl.gw:1132
			mems++
			if vmem[u].activity < av {
				for {
					mems++
					heap[h] = u
//line cdcl.gw:1136
					mems++
					vmem[u].hloc = h
//line cdcl.gw:1137
					h = hp
					if h == 0 {
						break
					}
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1143
					mems++
					if vmem[u].activity >= av {
						break
					}
				}
				mems++
				heap[h] = v
//line cdcl.gw:1149
				mems++
				vmem[v].hloc = h
//line cdcl.gw:1150
				j = 1
			}

//line cdcl.gw:1122
		}

//line cdcl.gw:1372
		xnew = 1

//line cdcl.gw:1324
	} else {

//line cdcl.gw:1343
		tl, xnew = 0, -1
		if c >= firstLearned && c < maxLearned {

//line cdcl.gw:1248
			mems++
			ac = math.Float32frombits(mem[c-5]) + clauseBump
//line cdcl.gw:1249
			mems++
			mem[c-5] = math.Float32bits(ac)
//line cdcl.gw:1250
			if ac >= 1e20 {

//line cdcl.gw:1255
				for c2 := firstLearned; c2 < maxLearned; {
					mems++
					e2 := c2 + int(mem[c2-1])
//line cdcl.gw:1257
					mems++
					a := float64(math.Float32frombits(mem[c2-5]))
//line cdcl.gw:1258
					if a != 0 {
						mems++
						mem[c2-5] = math.Float32bits(float32(max(a*1e-20, singleTiny)))
//line cdcl.gw:1260
					}
					for {
						mems++
						if mem[e2]&signBit == 0 {
							break
						}
						e2++
					}
					c2 = e2 + learnedExtra
				}
				clauseBump = float32(float64(clauseBump) * 1e-20)

//line cdcl.gw:1252
			}

//line cdcl.gw:1346
		}
		mems++
		sz = int(mem[c-1])
//line cdcl.gw:1348
		for k = c + sz - 1; k >= c; k-- {
			mems++
			l = int(mem[k]) ^ 1
//line cdcl.gw:1350
			j = vmem[l>>1].tloc
			if j > tl {
				tl = j
			}

//line cdcl.gw:1454
			mems++
			jj = vmem[l>>1].value &^ 1
//line cdcl.gw:1455
			mems++
			vmem[l>>1].stamp = curstamp

//line cdcl.gw:1113
			v = l >> 1
			mems++
			av = vmem[v].activity + varBump
//line cdcl.gw:1115
			mems++
			vmem[v].activity = av
//line cdcl.gw:1116
			if av >= 1e100 {

//line cdcl.gw:1235
				for vv := 1; vv <= vars; vv++ {
					mems++
					a := vmem[vv].activity
//line cdcl.gw:1237
					if a != 0 {
						mems++
						vmem[vv].activity = max(a*1e-100, tiny)
//line cdcl.gw:1239
					}
				}
				varBump *= 1e-100

//line cdcl.gw:1118
			}
			mems++
			h = vmem[v].hloc
//line cdcl.gw:1120
			if h > 0 {

//line cdcl.gw:1130
				hp = (h - 1) >> 1
				mems++
				u = heap[hp]
//line cdcl.gw:1132
				mems++
				if vmem[u].activity < av {
					for {
						mems++
						heap[h] = u
//line cdcl.gw:1136
						mems++
						vmem[u].hloc = h
//line cdcl.gw:1137
						h = hp
						if h == 0 {
							break
						}
						hp = (h - 1) >> 1
						mems++
						u = heap[hp]
//line cdcl.gw:1143
						mems++
						if vmem[u].activity >= av {
							break
						}
					}
					mems++
					heap[h] = v
//line cdcl.gw:1149
					mems++
					vmem[v].hloc = h
//line cdcl.gw:1150
					j = 1
				}

//line cdcl.gw:1122
			}

//line cdcl.gw:1457
			if jj >= llevel {
				xnew++
			} else {
				if jj > jumplev {
					jumplev = jj
				}
				mems++
				learn[oldptr] = l ^ 1
				oldptr++
//line cdcl.gw:1464
				mems++
				if levstamp[jj] < curstamp {
					mems++
					levstamp[jj] = curstamp
					clevels++
//line cdcl.gw:1467
				} else if levstamp[jj] == curstamp {
					mems++
					levstamp[jj] = curstamp + 1
//line cdcl.gw:1469
				}
			}

//line cdcl.gw:1355
		}

//line cdcl.gw:1326
	}

//line cdcl.gw:1409
	for xnew != 0 {
		for {
			mems++
			l = trail[tl]
			tl--
//line cdcl.gw:1412
			mems++
			if vmem[l>>1].stamp == curstamp {
				break
			}
		}
		xnew--

//line cdcl.gw:1422
		mems++
		c = lmem[l].reason
//line cdcl.gw:1423
		if c < 0 {
			l = -c
			mems++
			if vmem[l>>1].stamp != curstamp {

//line cdcl.gw:1454
				mems++
				jj = vmem[l>>1].value &^ 1
//line cdcl.gw:1455
				mems++
				vmem[l>>1].stamp = curstamp

//line cdcl.gw:1113
				v = l >> 1
				mems++
				av = vmem[v].activity + varBump
//line cdcl.gw:1115
				mems++
				vmem[v].activity = av
//line cdcl.gw:1116
				if av >= 1e100 {

//line cdcl.gw:1235
					for vv := 1; vv <= vars; vv++ {
						mems++
						a := vmem[vv].activity
//line cdcl.gw:1237
						if a != 0 {
							mems++
							vmem[vv].activity = max(a*1e-100, tiny)
//line cdcl.gw:1239
						}
					}
					varBump *= 1e-100

//line cdcl.gw:1118
				}
				mems++
				h = vmem[v].hloc
//line cdcl.gw:1120
				if h > 0 {

//line cdcl.gw:1130
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1132
					mems++
					if vmem[u].activity < av {
						for {
							mems++
							heap[h] = u
//line cdcl.gw:1136
							mems++
							vmem[u].hloc = h
//line cdcl.gw:1137
							h = hp
							if h == 0 {
								break
							}
							hp = (h - 1) >> 1
							mems++
							u = heap[hp]
//line cdcl.gw:1143
							mems++
							if vmem[u].activity >= av {
								break
							}
						}
						mems++
						heap[h] = v
//line cdcl.gw:1149
						mems++
						vmem[v].hloc = h
//line cdcl.gw:1150
						j = 1
					}

//line cdcl.gw:1122
				}

//line cdcl.gw:1457
				if jj >= llevel {
					xnew++
				} else {
					if jj > jumplev {
						jumplev = jj
					}
					mems++
					learn[oldptr] = l ^ 1
					oldptr++
//line cdcl.gw:1464
					mems++
					if levstamp[jj] < curstamp {
						mems++
						levstamp[jj] = curstamp
						clevels++
//line cdcl.gw:1467
					} else if levstamp[jj] == curstamp {
						mems++
						levstamp[jj] = curstamp + 1
//line cdcl.gw:1469
					}
				}

//line cdcl.gw:1428
			}
		} else if c != 0 {
			if c >= firstLearned {

//line cdcl.gw:1248
				mems++
				ac = math.Float32frombits(mem[c-5]) + clauseBump
//line cdcl.gw:1249
				mems++
				mem[c-5] = math.Float32bits(ac)
//line cdcl.gw:1250
				if ac >= 1e20 {

//line cdcl.gw:1255
					for c2 := firstLearned; c2 < maxLearned; {
						mems++
						e2 := c2 + int(mem[c2-1])
//line cdcl.gw:1257
						mems++
						a := float64(math.Float32frombits(mem[c2-5]))
//line cdcl.gw:1258
						if a != 0 {
							mems++
							mem[c2-5] = math.Float32bits(float32(max(a*1e-20, singleTiny)))
//line cdcl.gw:1260
						}
						for {
							mems++
							if mem[e2]&signBit == 0 {
								break
							}
							e2++
						}
						c2 = e2 + learnedExtra
					}
					clauseBump = float32(float64(clauseBump) * 1e-20)

//line cdcl.gw:1252
				}

//line cdcl.gw:1432
			}
			mems++
			sz = int(mem[c-1])
//line cdcl.gw:1434
			for k = c + sz - 1; k > c; k-- {
				mems++
				l = int(mem[k]) ^ 1
//line cdcl.gw:1436
				mems++
				if vmem[l>>1].stamp != curstamp {

//line cdcl.gw:1454
					mems++
					jj = vmem[l>>1].value &^ 1
//line cdcl.gw:1455
					mems++
					vmem[l>>1].stamp = curstamp

//line cdcl.gw:1113
					v = l >> 1
					mems++
					av = vmem[v].activity + varBump
//line cdcl.gw:1115
					mems++
					vmem[v].activity = av
//line cdcl.gw:1116
					if av >= 1e100 {

//line cdcl.gw:1235
						for vv := 1; vv <= vars; vv++ {
							mems++
							a := vmem[vv].activity
//line cdcl.gw:1237
							if a != 0 {
								mems++
								vmem[vv].activity = max(a*1e-100, tiny)
//line cdcl.gw:1239
							}
						}
						varBump *= 1e-100

//line cdcl.gw:1118
					}
					mems++
					h = vmem[v].hloc
//line cdcl.gw:1120
					if h > 0 {

//line cdcl.gw:1130
						hp = (h - 1) >> 1
						mems++
						u = heap[hp]
//line cdcl.gw:1132
						mems++
						if vmem[u].activity < av {
							for {
								mems++
								heap[h] = u
//line cdcl.gw:1136
								mems++
								vmem[u].hloc = h
//line cdcl.gw:1137
								h = hp
								if h == 0 {
									break
								}
								hp = (h - 1) >> 1
								mems++
								u = heap[hp]
//line cdcl.gw:1143
								mems++
								if vmem[u].activity >= av {
									break
								}
							}
							mems++
							heap[h] = v
//line cdcl.gw:1149
							mems++
							vmem[v].hloc = h
//line cdcl.gw:1150
							j = 1
						}

//line cdcl.gw:1122
					}

//line cdcl.gw:1457
					if jj >= llevel {
						xnew++
					} else {
						if jj > jumplev {
							jumplev = jj
						}
						mems++
						learn[oldptr] = l ^ 1
						oldptr++
//line cdcl.gw:1464
						mems++
						if levstamp[jj] < curstamp {
							mems++
							levstamp[jj] = curstamp
							clevels++
//line cdcl.gw:1467
						} else if levstamp[jj] == curstamp {
							mems++
							levstamp[jj] = curstamp + 1
//line cdcl.gw:1469
						}
					}

//line cdcl.gw:1439
				}
			}
			if xnew+oldptr+1 < sz && xnew != 0 {

//line cdcl.gw:1499
				l = int(mem[c])
				mems++
				sz--
				mem[c-1] = uint32(sz)
				subsumptions++
//line cdcl.gw:1501
				if s.proof != nil && sz <= par.LearnSave {
					s.writeProof(mem[c+1:c+sz+1], true)
				}
				mems++
				r = int(mem[c-2])

//line cdcl.gw:1527
				mems++
				for wa, q = lmem[l].watch, 0; wa != c; q, wa = wa, nextWa {
					mems++
					p = int(mem[wa])
//line cdcl.gw:1530
					mems++
					if p == l {
						nextWa = int(mem[wa-2])
					} else {
						nextWa = int(mem[wa-3])
					}
				}
				if q == 0 {
					mems++
					lmem[l].watch = r
//line cdcl.gw:1539
				} else if p == l {
					mems++
					mem[q-2] = uint32(r)
//line cdcl.gw:1541
				} else {
					mems++
					mem[q-3] = uint32(r)
//line cdcl.gw:1543
				}

//line cdcl.gw:1506
				mems++
				ll = int(mem[c+sz])
//line cdcl.gw:1507
				for lll, k = ll, c+sz; ; k-- {
					mems++
					r = vmem[lll>>1].value &^ 1
//line cdcl.gw:1509
					if r == llevel {
						break
					}
					mems++
					lll = int(mem[k-1])
//line cdcl.gw:1513
				}
				if k == c+1 {
					panic("sat: this can't happen (on-the-fly subsumption)")
				}
				if lll != ll {
					mems++
					mem[k] = uint32(ll)
//line cdcl.gw:1519
				}
				mems += 2
				mem[c+sz] = uint32(l) + signBit
				mem[c] = uint32(lll)
//line cdcl.gw:1521
				mems += 3
				mem[c-2] = uint32(lmem[lll].watch)
				lmem[lll].watch = c

//line cdcl.gw:1443
			}
		}

//line cdcl.gw:1419
	}

//line cdcl.gw:1328
	for {
		mems++
		l = trail[tl]
		tl--
//line cdcl.gw:1330
		mems++
		if vmem[l>>1].stamp == curstamp {
			break
		}
	}
	lll = l ^ 1

//line cdcl.gw:2398

//line cdcl.gw:1568
	learnedSize = oldptr + 1
	cellsPrelearned += float64(learnedSize)
	prelearnedSize = learnedSize
//line cdcl.gw:1570
	for kk = 0; kk < oldptr; kk++ {
		mems++
		l = learn[kk] ^ 1
//line cdcl.gw:1572
		mems += 2
		st = levstamp[vmem[l>>1].value&^1]
//line cdcl.gw:1573
		if st < curstamp+1 {
			continue
		}

//line cdcl.gw:1593
		if stackptr != 0 {
			panic("sat: this can't happen (stack)")
		}
	test:
		ll = l
		mems++
		if vmem[l>>1].value&^1 == 0 {
			goto isRed
		}
		mems++
		c = lmem[l].reason
//line cdcl.gw:1603
		if c == 0 {
			goto clearStack
		}
		if c < 0 {

//line cdcl.gw:1624
			l = -c ^ 1
			mems++
			st = vmem[l>>1].stamp
//line cdcl.gw:1626
			if st >= curstamp {
				if st == curstamp+2 {
					goto clearStack
				}
			} else {
				mems++
				stack[stackptr] = ll
				stackptr++
//line cdcl.gw:1632
				goto test
			}
			goto isRed

//line cdcl.gw:1608
		}
		mems++
		k = c + int(mem[c-1]) - 1

//line cdcl.gw:1643
	scan:
		if k <= c {
			goto isRed
		}
		mems += 2
		l = int(mem[k]) ^ 1
		st = vmem[l>>1].stamp
//line cdcl.gw:1648
		if st >= curstamp {
			if st == curstamp+2 {
				goto clearStack
			}
			goto next
		}
		mems++
		st = vmem[l>>1].value &^ 1
//line cdcl.gw:1655
		if st == 0 {
			goto next
		}
		mems++
		st = levstamp[st]
//line cdcl.gw:1659
		if st < curstamp {
			mems++
			vmem[l>>1].stamp = curstamp + 2
//line cdcl.gw:1661
			goto clearStack
		}
		mems++
		stack[stackptr] = k
		stack[stackptr+1] = ll
		stackptr += 2
//line cdcl.gw:1664
		goto test
	next:
		k--
		goto scan

//line cdcl.gw:1675
	isRed:
		mems++
		vmem[ll>>1].stamp = curstamp + 1
//line cdcl.gw:1677
		if stackptr != 0 {
			mems += 2
			stackptr--
			ll = stack[stackptr]
			c = lmem[ll].reason
//line cdcl.gw:1679
			if c < 0 {
				goto isRed
			}
			mems++
			stackptr--
			k = stack[stackptr]
//line cdcl.gw:1683
			goto next
		}
		goto redundant

//line cdcl.gw:1694
	clearStack:
		if stackptr != 0 {
			mems++
			vmem[ll>>1].stamp = curstamp + 2
//line cdcl.gw:1697
			mems++
			stackptr--
			ll = stack[stackptr]
//line cdcl.gw:1698
			mems++
			c = lmem[ll].reason
//line cdcl.gw:1699
			if c > 0 {
				stackptr--
			}
			goto clearStack
		}

//line cdcl.gw:1577
		continue
	redundant:
		learnedSize--
	}

//line cdcl.gw:1713
	if learnedSize <= (jumplev>>1)+par.TrivialLimit {
		trivialLearning = false
	} else {
		trivialLearning = true
		clevels = jumplev >> 1
		learnedSize = clevels + 1
		trivials++
//line cdcl.gw:1718
	}
	cellsLearned += float64(learnedSize)
	totalLearned++

//line cdcl.gw:2399
	if fullRun {
		goto storeClause
	}

//line cdcl.gw:2368
	mems++
	k = leveldat[jumplev+2]
//line cdcl.gw:2369
	for eptr > k {
		eptr--
		mems++
		l = trail[eptr]
		v = l >> 1
//line cdcl.gw:2371
		mems += 2
		vmem[v].oldval = vmem[v].value
//line cdcl.gw:2372
		mems++
		vmem[v].value = unset
//line cdcl.gw:2373
		mems++
		lmem[l].reason = 0
//line cdcl.gw:2374
		if eptr < lptr {
			mems++
			if vmem[v].hloc < 0 {

//line cdcl.gw:1154
				mems++
				av = vmem[v].activity
//line cdcl.gw:1155
				h = hn
				hn++
				j = 0
//line cdcl.gw:1156
				if h > 0 {

//line cdcl.gw:1130
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1132
					mems++
					if vmem[u].activity < av {
						for {
							mems++
							heap[h] = u
//line cdcl.gw:1136
							mems++
							vmem[u].hloc = h
//line cdcl.gw:1137
							h = hp
							if h == 0 {
								break
							}
							hp = (h - 1) >> 1
							mems++
							u = heap[hp]
//line cdcl.gw:1143
							mems++
							if vmem[u].activity >= av {
								break
							}
						}
						mems++
						heap[h] = v
//line cdcl.gw:1149
						mems++
						vmem[v].hloc = h
//line cdcl.gw:1150
						j = 1
					}

//line cdcl.gw:1158
				}
				if j == 0 {
					mems += 2
					heap[h] = v
					vmem[v].hloc = h
//line cdcl.gw:1161
				}

//line cdcl.gw:2378
			}
		}
	}
	lptr = eptr
	llevel = jumplev

//line cdcl.gw:2403
	if learnedSize > 1 {

//line cdcl.gw:1753
		if prevLearned != 0 {
			mems++
			l = int(mem[prevLearned])
//line cdcl.gw:1755
			if !trivialLearning {
				mems++
				if lmem[l].reason == 0 {
					mems++
					if vmem[l>>1].value == unset {

//line cdcl.gw:1785
						mems++
						for k, q = int(mem[prevLearned-1])-1, learnedSize; q != 0 && k >= q; k-- {
							mems += 2
							l = int(mem[prevLearned+k])
							r = vmem[l>>1].value &^ 1
//line cdcl.gw:1788
							if l == lll || r <= jumplev {
								mems++
								if vmem[l>>1].stamp == curstamp {
									q--
								}
							}
						}
						if q == 0 {
							maxLearned = prevLearned
							discards++
							c = prevLearned
							mems++
							mem[c-5] = 0
//line cdcl.gw:1799
							mems++
							l = int(mem[c])
							r = int(mem[c-2])
//line cdcl.gw:1800

//line cdcl.gw:1527
							mems++
							for wa, q = lmem[l].watch, 0; wa != c; q, wa = wa, nextWa {
								mems++
								p = int(mem[wa])
//line cdcl.gw:1530
								mems++
								if p == l {
									nextWa = int(mem[wa-2])
								} else {
									nextWa = int(mem[wa-3])
								}
							}
							if q == 0 {
								mems++
								lmem[l].watch = r
//line cdcl.gw:1539
							} else if p == l {
								mems++
								mem[q-2] = uint32(r)
//line cdcl.gw:1541
							} else {
								mems++
								mem[q-3] = uint32(r)
//line cdcl.gw:1543
							}

//line cdcl.gw:1801
							mems += 2
							l = int(mem[c+1])
							r = int(mem[c-3])
//line cdcl.gw:1802

//line cdcl.gw:1527
							mems++
							for wa, q = lmem[l].watch, 0; wa != c; q, wa = wa, nextWa {
								mems++
								p = int(mem[wa])
//line cdcl.gw:1530
								mems++
								if p == l {
									nextWa = int(mem[wa-2])
								} else {
									nextWa = int(mem[wa-3])
								}
							}
							if q == 0 {
								mems++
								lmem[l].watch = r
//line cdcl.gw:1539
							} else if p == l {
								mems++
								mem[q-2] = uint32(r)
//line cdcl.gw:1541
							} else {
								mems++
								mem[q-3] = uint32(r)
//line cdcl.gw:1543
							}

//line cdcl.gw:1803
						}

//line cdcl.gw:1761
					}
				}
			}
		}
		c = maxLearned
		maxLearned += learnedSize + learnedExtra
		if maxLearned > maxCellsUsed {
			if maxLearned >= memsize {
				err = ErrMemory
				goto allDone
			}
			bytes += uint64(maxLearned-maxCellsUsed) * 4
			maxCellsUsed = maxLearned

//line cdcl.gw:742
			if maxCellsUsed > len(mem) {
				grown := make([]uint32, min(memsize, max(2*len(mem), maxCellsUsed)))
				copy(grown, mem)
				mem = grown
			}

//line cdcl.gw:1775
		}
		mems++
		mem[c+learnedSize] = 0

//line cdcl.gw:1811
		if mem[c-5] != 0 {
			panic("sat: this can't happen (bumps)")
		}
		mem[c-1] = uint32(learnedSize)
		mems++
		mem[c] = uint32(lll)
//line cdcl.gw:1816
		mems += 2
		mem[c-2] = uint32(lmem[lll].watch)
//line cdcl.gw:1817
		mems++
		lmem[lll].watch = c
//line cdcl.gw:1818
		if trivialLearning {
			for j, k = 1, jumplev; k != 0; j, k = j+1, k-2 {
				mems += 2
				l = trail[leveldat[k]] ^ 1
//line cdcl.gw:1821
				if j == 1 {
					mems += 3
					mem[c-3] = uint32(lmem[l].watch)
					lmem[l].watch = c
//line cdcl.gw:1823
				}
				mems++
				mem[c+j] = uint32(l)
//line cdcl.gw:1825
			}
		} else {

//line cdcl.gw:1831
			for k, j, jj = 1, 0, 1; k < learnedSize; j++ {
				mems++
				l = learn[j]
//line cdcl.gw:1833
				mems++
				if vmem[l>>1].stamp == curstamp {
					mems++
					r = vmem[l>>1].value
//line cdcl.gw:1836
					if jj != 0 && r >= jumplev {
						mems++
						mem[c+1] = uint32(l)
//line cdcl.gw:1838
						mems += 2
						mem[c-3] = uint32(lmem[l].watch)
//line cdcl.gw:1839
						mems++
						lmem[l].watch = c
//line cdcl.gw:1840
						jj = 0
					} else {
						mems++
						mem[c+k+jj] = uint32(l)
//line cdcl.gw:1843
					}
					k++
				}
			}

//line cdcl.gw:1828
		}

//line cdcl.gw:1738
		prevLearned = c
		if s.proof != nil && learnedSize <= par.LearnSave {
			s.writeProof(mem[c:c+learnedSize], false)
		}

//line cdcl.gw:2405
		mems++
		lmem[lll].reason = c
//line cdcl.gw:2406
	} else if s.proof != nil {
		s.writeProof([]uint32{uint32(lll)}, false)
	}
	mems++
	vmem[lll>>1].value = llevel + lll&1
	vmem[lll>>1].tloc = eptr
//line cdcl.gw:2410
	mems++
	trail[eptr] = lll
	eptr++
//line cdcl.gw:2411
	agility -= agility >> 13
	agility += 1 << 19

//line cdcl.gw:1275
	varBump *= varBumpFactor
	clauseBump *= clauseBumpFactor

//line cdcl.gw:2414
	goto proceed

//line cdcl.gw:405
unsat:
	status, unsatisfiable = Unsat, true
	goto allDone
failed:

//line cdcl.gw:1378
	if curstamp >= 0xfffffffe {
		for k = 1; k <= vars; k++ {
			mems += 2
			vmem[k].stamp = 0
			levstamp[k+k-2] = 0
//line cdcl.gw:1381
		}
		curstamp = 1
	} else {
		curstamp += 3
	}

//line cdcl.gw:2674
	mems++
	vmem[l>>1].stamp = curstamp
//line cdcl.gw:2675
	if llevel != 0 {
		mems++
		t = leveldat[2]
//line cdcl.gw:2677
		for j = eptr - 1; j >= t; j-- {
			mems++
			ll = trail[j]
//line cdcl.gw:2679
			mems++
			if vmem[ll>>1].stamp != curstamp {
				continue
			}

//line cdcl.gw:2691
			mems++
			c = lmem[ll].reason
//line cdcl.gw:2692
			if c == 0 {
				mems++
				vmem[ll>>1].stamp = curstamp + 1
//line cdcl.gw:2694
			} else if c < 0 {
				lll = -c

//line cdcl.gw:2706
				mems++
				if vmem[lll>>1].value&^1 != 0 {
					mems++
					vmem[lll>>1].stamp = curstamp
//line cdcl.gw:2709
				}

//line cdcl.gw:2697
			} else {
				mems++
				sz = int(mem[c-1])
//line cdcl.gw:2699
				for k = c + sz - 1; k > c; k-- {
					mems++
					lll = int(mem[k])
//line cdcl.gw:2701

//line cdcl.gw:2706
					mems++
					if vmem[lll>>1].value&^1 != 0 {
						mems++
						vmem[lll>>1].stamp = curstamp
//line cdcl.gw:2709
					}

//line cdcl.gw:2702
				}
			}

//line cdcl.gw:2684
		}
	}

//line cdcl.gw:2716
	for i = 0; i < len(asm); i++ {
		u = int(asm[i])
		v = u >> 1
//line cdcl.gw:2718
		mems++
		if u == l {
			l = 0
		} else if vmem[v].stamp == curstamp+1 && (vmem[v].value^u)&1 == 0 {
			mems++
			vmem[v].stamp = curstamp + 2
//line cdcl.gw:2723
		} else {
			continue
		}
		s.failed = append(s.failed, Lit(u))
	}

//line cdcl.gw:410
	status = Unsat
	goto allDone
satisfied:
	status = Sat

//line cdcl.gw:496
	s.model = make([]Lit, vars)
	s.truth = make([]bool, vars+1)
	for k = 0; k < vars; k++ {
		mems++
		s.model[k] = Lit(trail[k])
//line cdcl.gw:500
		s.truth[trail[k]>>1] = trail[k]&1 == 0
	}

//line cdcl.gw:415
allDone:

//line cdcl.gw:504
	if status != Sat {
		s.model, s.truth = nil, nil
	}
	s.stats = Stats{IMems: imems, Mems: mems, Bytes: bytes, Nodes: nodes,
		Learned: totalLearned - learnedBase, CellsPrelearned: cellsPrelearned, CellsLearned: cellsLearned,
		MemCells: maxCellsUsed, Trivials: trivials, Discards: discards,
		Subsumptions: subsumptions, Restarts: actualRestarts}

//line cdcl.gw:417

//line cdcl.gw:2790
	if err == ErrMemory {
		s.state = nil
	} else {
		s.state = &cdclState{key: key, unsat: unsatisfiable, rng: rng,
			vars: vars, clauses: clauses, cells: cells, bytes: bytes,

//line cdcl.gw:2800
			mem: mem, bmem: bmem, memsize: memsize, minLearned: minLearned,
			firstLearned: firstLearned, maxLearned: maxLearned,
			maxCellsUsed: maxCellsUsed, maxLit: maxLit, lmem: lmem, vmem: vmem,
			heap: heap, trail: trail, leveldat: leveldat, conflictdat: conflictdat,
			learn: learn, stack: stack, levstamp: levstamp, rangedist: rangedist,
			hn: hn, eptr: eptr, lptr: lptr, llevel: llevel, agility: agility,
			varBump: varBump, clauseBump: clauseBump, curstamp: curstamp,
			prevLearned: prevLearned, clauseHeapSize: clauseHeapSize,
			totalLearned: totalLearned, nextRecycle: nextRecycle,
			recycleBump: recycleBump, clauseHeap: clauseHeap,
			warmupCycles: warmupCycles, restartU: restartU, restartV: restartV,
			restartThresh: restartThresh, nextRestart: nextRestart,

//line cdcl.gw:2796
		}
	}

//line cdcl.gw:418
	return status, err
}

//line cdcl.gw:2595
func (s *Solver) Failed() []Lit { return slices.Clone(s.failed) }
