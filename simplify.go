//line simplify.gw:57
package sat

import (
	"context"
	"errors"
	"fmt"
	"io"
	"strconv"
	"strings"

	"github.com/sjnam/go-sgb/gbflip"
)

//line simplify.gw:80
type SimplifyParams struct {
	Seed      int    // \.s: seed for random numbers (0)
	MemMax    uint64 // \.m: minimum number of cells in |mem| (100000)
	Cutoff    int    // \.c: don't eliminate if both signs occur more often (10)
	Optimism  uint64 // \.C: don't eliminate if $ab$ exceeds $a+b$ by more (25)
	Buckets   int    // \.B: number of buckets for elimination candidates (32)
	MaxRounds int    // \.t: maximum number of rounds of elimination
	Timeout   uint64 // \.T: limit on mems
}

//line simplify.gw:91
var defaultSimplifyParams = SimplifyParams{
	MemMax:    100000,
	Cutoff:    10,
	Optimism:  25,
	Buckets:   32,
	MaxRounds: 0x7fffffff,
	Timeout:   0x1fffffffffffffff,
}

//line simplify.gw:140
type SimplifyStats struct {
	IMems, Mems         uint64 // mems for setting up, and for preprocessing
	Bytes               uint64 // bytes of data structures, by the original's sizes
	Cells               uint32 // cells used in |mem|
	Subsumptions        uint32 // clauses removed by subsumption
	Strengthenings      uint32 // clauses strengthened
	SubTries, SubFalse  uint64 // trials of subsumption, and false hits
	StrTries, StrFalse  uint64 // trials of strengthening, and false hits
	ElimTries, FuncDeps uint64 // trials of elimination, and dependencies found
	Vars, VarsGone      uint32 // variables, and how many of them are gone
	ClausesGone         uint32 // how many clauses are gone
	Rounds              uint32 // rounds of elimination
	Unsat               bool   // did we prove unsatisfiability?
}

//line simplify.gw:210
type preprocessed struct {
	cells []Lit     // the simplified clauses
	erp   []erpCell // data for undoing the simplification
	unsat bool      // did we prove unsatisfiability?
}

type erpCell struct {
	lit  Lit
	flag uint8
}

const (
	erpFirst = 1 // the first literal of a clause
	erpDef   = 2 // a literal to be defined
)

//line simplify.gw:337
type simpCell struct {
	lit, cls              uint32 // literal and clause (see the table, for heads)
	up, down, left, right uint32 // vertical and horizontal neighbors
	sig                   uint64 // signature, in a head
}

//line simplify.gw:351
type simpVar struct {
	link   uint32 // next on the to-do stack
	status uint8  // current status
	stable uint8  // not recently touched?
	blink  uint32 // next in a bucket of candidates
}

type simpClause struct {
	link uint32 // next on the strengthened stack, or zero if not there
	size uint32 // data for subsumption and strengthening
}

const (
	varNorm     = 0 // normal
	elimQuiet   = 1 // eliminated quietly
	elimRes     = 2 // eliminated by resolution
	forcedTrue  = 3 // forced to be true
	forcedFalse = 4 // forced to be false
	sentinel    = 1 // bottom of the strengthened stack
)

//line simplify.gw:105
func (p *SimplifyParams) Set(opt string) error {
	if opt == "" {
		return errors.New("sat: empty option")
	}
	arg := opt[1:]
	var err error
	switch opt[0] {
	case 's':
		p.Seed, err = strconv.Atoi(arg)
	case 'm':
		p.MemMax, err = strconv.ParseUint(arg, 10, 64)
	case 'c':
		p.Cutoff, err = strconv.Atoi(arg)
	case 'C':
		p.Optimism, err = strconv.ParseUint(arg, 10, 64)
	case 'B':
		p.Buckets, err = strconv.Atoi(arg)
	case 't':
		p.MaxRounds, err = strconv.Atoi(arg)
	case 'T':
		p.Timeout, err = strconv.ParseUint(arg, 10, 64)
	case 'v', 'h', 'b':
		_, err = strconv.Atoi(arg)
	default:
		return fmt.Errorf("sat: unknown or unsupported option %q", opt)
	}
	if err != nil {
		return fmt.Errorf("sat: option %q: %v", opt, err)
	}
	return nil
}

//line simplify.gw:156
func (s *Solver) SimplifyStats() SimplifyStats { return s.simpStats }

//line simplify.gw:162
func (st SimplifyStats) String() string {
	var b strings.Builder
	switch {
	case st.Unsat:
		b.WriteString("The clauses are unsatisfiable.")
	case st.VarsGone == st.Vars:
		b.WriteString("No clauses remain.")
	default:
		fmt.Fprintf(&b, "%d variable%s and %d clause%s removed (%d round%s).",
			st.VarsGone, plural(uint64(st.VarsGone), "", "s"),
			st.ClausesGone, plural(uint64(st.ClausesGone), "", "s"),
			st.Rounds, plural(uint64(st.Rounds), "", "s"))
	}
	fmt.Fprintf(&b, "\nAltogether %d+%d mems, %d bytes, %d cells;", st.IMems, st.Mems, st.Bytes, st.Cells)

//line simplify.gw:181
	if st.Subsumptions+st.Strengthenings != 0 {
		fmt.Fprintf(&b, "\n %d subsumption%s, %d strengthening%s.",
			st.Subsumptions, plural(uint64(st.Subsumptions), "", "s"),
			st.Strengthenings, plural(uint64(st.Strengthenings), "", "s"))
	}
	fmt.Fprintf(&b, "\n false hit rates %.3f of %d, %.3f of %d.",
		ratio(st.SubFalse, st.SubTries), st.SubTries, ratio(st.StrFalse, st.StrTries), st.StrTries)
	if st.ElimTries != 0 {
		fmt.Fprintf(&b, "\n %.3f functional dependencies among %d trials.",
			ratio(st.FuncDeps, st.ElimTries), st.ElimTries)
	}

//line simplify.gw:177
	return b.String()
}

//line simplify.gw:197
func ratio(a, b uint64) float64 {
	if b == 0 {
		return 0
	}
	return float64(a) / float64(b)
}

//line simplify.gw:241
func (s *Solver) Simplify(ctx context.Context) (Status, error) {

//line simplify.gw:273
	var (
		b, c, cc, j, k, l, ll, p, pp, q, qq, r uint32
		sz, u, uu, v, vv, w, x                 uint32
		kv, cd, csave, t2, rbits, progress     uint32
		bits, bits2, ubits, ccbits, stbits     uint64
		specialcase                            int
		cur                                    int
	)

//line simplify.gw:283
	var (
		status               Status
		err                  error
		par                  SimplifyParams
		rng                  *gbflip.RNG
		pre                  *preprocessed // the result
		vars, clauses, cells uint32
		imems, mems, bytes   uint64
	)

//line simplify.gw:373
	var (
		mem                    []simpCell
		memMax                 uint64 // number of cells in |mem|
		litHeadTop, clsHeadTop uint32 // where the literal heads and the clause heads end
		xcells                 uint32 // how many cells have ever been used?
		avail                  uint32 // top of the stack of free cells
		toDo                   uint32 // top of the to-do stack
		strengthened           uint32 // top of the strengthened stack
		vmem                   []simpVar
		lmem                   []uint64     // for each literal, a stamp used in elimination
		cmem                   []simpClause // for each clause; subtract |litHeadTop| to get the index
		varsGone, clausesGone  uint32
		round                  uint32 // the current round of elimination (the original's |time|)
		bucket                 []uint32
	)

//line simplify.gw:626
	var nextCheck uint64 = checkEvery

//line simplify.gw:792
	var (
		subTotal, strTotal                     uint32
		subTries, subFalse, strTries, strFalse uint64
	)

//line simplify.gw:1112
	var (
		stamp        uint64 // a time stamp for unique identification
		beta0        uint32 // a clause that defines $\beta^{(0)}$ in a good partition
		alpha0       bool   // is |c| part of $\alpha^{(0)}$?
		lastNew      uint32 // the beginning of the last new resolvent
		alf, bet     uint32 // cells that run through the $\alpha_i$ and $\beta_j$
		clausesSaved int    // eliminating |x| saves at most this many clauses
		elimTries    uint64
		funcTotal    uint64
	)

//line simplify.gw:243
	s.pre, s.simpStats = nil, SimplifyStats{}
	if s.empty {
		s.pre, s.simpStats.Unsat = &preprocessed{unsat: true}, true
		return Unsat, nil
	}
	if s.clauses == 0 {
		return Unknown, nil
	}

//line simplify.gw:298
	par = s.SimplifyParams
	if par.Cutoff < 0 || par.MaxRounds < 0 {
		return Unknown, errors.New("sat: preprocessing parameter out of range")
	}
	vars, clauses, cells = uint32(s.NumVars()), uint32(s.clauses), uint32(len(s.cells))
	rng = gbflip.New(int64(par.Seed))
	for k = 0; k < 736; k++ {
		rng.Next()
	}
	pre = &preprocessed{}

//line simplify.gw:252

//line simplify.gw:404
	litHeadTop = vars + vars + 2
	clsHeadTop = litHeadTop + clauses
	xcells = clsHeadTop + cells + 1
	memMax = par.MemMax
	if uint64(xcells)+uint64(cells) > memMax {
		memMax = uint64(xcells) + uint64(cells)
	}
	if memMax >= 0x100000000 {
		memMax = 0xffffffff
	}
	mem = make([]simpCell, memMax)
	bytes = memMax*24 + uint64(vars+1)*24
	vmem = make([]simpVar, vars+1)

//line simplify.gw:422
	for l = 2; l < litHeadTop; l++ {
		mems++
		mem[l].down = l
//line simplify.gw:424
	}
	cur = len(s.cells)
	for c, j = clauses, clsHeadTop; c != 0; c-- {
		cc = c + litHeadTop - 1
		for {
			cur--
			x = uint32(s.cells[cur])
			p = x &^ uint32(firstLit)
			mems++
			mem[j].lit = p
			mem[j].cls = cc
//line simplify.gw:433
			mems += 3
			mem[j].down = mem[p].down
			mem[p].down = j
			j++
//line simplify.gw:434
			if x&uint32(firstLit) != 0 {
				break
			}
		}
		mems++
		mem[cc].left = cc
//line simplify.gw:439
	}
	if j != clsHeadTop+cells {
		panic("sat: this can't happen (cells)")
	}

//line simplify.gw:448
	for c = vars; c != 0; c-- {
		mems += 2
		vmem[c].stable = 0
		vmem[c].status = varNorm
//line simplify.gw:450
	}

//line simplify.gw:459
	for l = 2; l < litHeadTop; l++ /*line simplify.gw:466*/ {
//line simplify.gw:467
		for j, k, sz = l, mem[l].down, 0; k >= litHeadTop; mems, j, k = mems+1, k, mem[k].down {
			mems++
			mem[k].up = j
//line simplify.gw:469
			mems++
			c = mem[k].cls
//line simplify.gw:470
			mems += 3
			mem[k].left = mem[c].left
			mem[c].left = k
//line simplify.gw:471
			sz++
		}
		if k != l {
			panic("sat: this can't happen (lit init)")
		}
		mems++
		mem[l].lit = sz
		mem[l].cls = 0
//line simplify.gw:477
		mems++
		mem[l].up = j
//line simplify.gw:478
		if sz == 0 {
			w = l

//line simplify.gw:550
			kv = w >> 1
			mems++
			if vmem[kv].status == varNorm {
				mems++
				if w&1 != 0 {
					vmem[kv].status = forcedTrue
				} else {
					vmem[kv].status = forcedFalse
				}
				vmem[kv].link = toDo
				toDo = kv
//line simplify.gw:560
			} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
				mems++
				vmem[kv].status = elimQuiet
				vmem[kv].stable = 1
//line simplify.gw:562
			}

//line simplify.gw:481
		} else /*line simplify.gw:489*/ {
//line simplify.gw:490
			if rbits < 0x40 {
				mems += 4
				rbits = uint32(rng.Next()) | 1<<30
//line simplify.gw:492
			}
			mems++
			mem[l].sig = 1 << (rbits & 0x3f)
//line simplify.gw:494
			rbits >>= 6
			if rbits < 0x40 {
				mems += 4
				rbits = uint32(rng.Next()) | 1<<30
//line simplify.gw:497
			}
			mems++
			mem[l].sig |= 1 << (rbits & 0x3f)
//line simplify.gw:499
			rbits >>= 6
		} /*line simplify.gw:481*/
//line simplify.gw:482
	} /*line simplify.gw:459*/
//line simplify.gw:460
	for c = l; c < clsHeadTop; c++ /*line simplify.gw:503*/ {
//line simplify.gw:504
		bits = 0
		for j, k, sz = c, mem[c].left, 0; k >= clsHeadTop; mems, j, k = mems+1, k, mem[k].left {
			mems++
			mem[k].right = j
//line simplify.gw:507
			mems++
			w = mem[k].lit
//line simplify.gw:508
			mems++
			bits |= mem[w].sig
//line simplify.gw:509
			sz++
		}
		if k != c {
			panic("sat: this can't happen (cls init)")
		}
		mems++
		mem[c].cls = sz
		mem[c].lit = 0
//line simplify.gw:515
		mems += 2
		mem[c].sig = bits
		mem[c].right = j
//line simplify.gw:516
		if sz <= 1 {

//line simplify.gw:526
			kv = w >> 1
			mems++
			if w&1 != 0 {
				if vmem[kv].status == varNorm {
					mems++
					vmem[kv].status = forcedFalse
					vmem[kv].link = toDo
					toDo = kv
//line simplify.gw:531
				} else if vmem[kv].status == forcedTrue {
					goto unsat
				}
			} else {
				if vmem[kv].status == varNorm {
					mems++
					vmem[kv].status = forcedTrue
					vmem[kv].link = toDo
					toDo = kv
//line simplify.gw:537
				} else if vmem[kv].status == forcedFalse {
					goto unsat
				}
			}

//line simplify.gw:518
		}
	} /*line simplify.gw:460*/

//line simplify.gw:568
	lmem = make([]uint64, litHeadTop)
	for l = 0; l < litHeadTop; l++ {
		mems++
		lmem[l] = 0
//line simplify.gw:571
	}
	cmem = make([]simpClause, clauses)
	if par.Buckets < 2 {
		par.Buckets = 2
	}
	bucket = make([]uint32, par.Buckets+1)
	bytes += uint64(litHeadTop)*8 + uint64(clauses)*8 + uint64(par.Buckets+1)*4

//line simplify.gw:253
	imems, mems = mems, 0

//line simplify.gw:1397
	mems++
	cmem[0].link = sentinel
	cmem[0].size = 0
//line simplify.gw:1398
	for c = litHeadTop + 1; c < clsHeadTop; c++ {
		mems++
		cmem[c-litHeadTop].link = c - 1
		cmem[c-litHeadTop].size = 0
//line simplify.gw:1400
	}
	strengthened = c - 1

//line simplify.gw:918
	csave = c

//line simplify.gw:591
	for toDo != 0 {
		k = toDo
		mems++
		toDo = vmem[k].link
//line simplify.gw:594
		if vmem[k].status != elimQuiet {
			if vmem[k].status == forcedTrue {
				l = k + k
			} else {
				l = k + k + 1
			}
			pre.erp = append(pre.erp, erpCell{Lit(l), erpDef})
			mems++
			vmem[k].stable = 1
//line simplify.gw:602

//line simplify.gw:672
			for mems, ll = mems+1, mem[l].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
				mems++
				cd = mem[ll].cls
//line simplify.gw:674
				for mems, p = mems+1, mem[cd].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
					if p != ll {
						mems++
						w = mem[p].lit
//line simplify.gw:677

//line simplify.gw:693
						mems++
						q, r = mem[p].up, mem[p].down
//line simplify.gw:694
						mems += 2
						mem[q].down = r
						mem[r].up = q
//line simplify.gw:695
						mems++
						vmem[w>>1].stable = 0
//line simplify.gw:696
						mems += 2
						mem[w].lit--
//line simplify.gw:697
						if mem[w].lit == 0 {

//line simplify.gw:550
							kv = w >> 1
							mems++
							if vmem[kv].status == varNorm {
								mems++
								if w&1 != 0 {
									vmem[kv].status = forcedTrue
								} else {
									vmem[kv].status = forcedFalse
								}
								vmem[kv].link = toDo
								toDo = kv
//line simplify.gw:560
							} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
								mems++
								vmem[kv].status = elimQuiet
								vmem[kv].stable = 1
//line simplify.gw:562
							}

//line simplify.gw:699
						}

//line simplify.gw:678
					}
				}
				mems++
				mem[mem[cd].right].left = avail
				avail = mem[cd].left
//line simplify.gw:681
				mems++
				mem[cd].cls = 0
				clausesGone++
//line simplify.gw:682
			}

//line simplify.gw:603

//line simplify.gw:634
			for mems, ll = mems+1, mem[l^1].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
				mems++
				cd = mem[ll].cls
//line simplify.gw:636
				mems++
				p, q = mem[ll].left, mem[ll].right
//line simplify.gw:637
				mems += 2
				mem[p].right = q
				mem[q].left = p
//line simplify.gw:638
				mems++
				mem[ll].left = avail
				avail = ll
//line simplify.gw:639
				mems++
				j = mem[cd].cls - 1
//line simplify.gw:640
				mems++
				mem[cd].cls = j
//line simplify.gw:641
				if j == 1 {
					mems++
					if p == cd {
						w = mem[q].lit
					} else {
						w = mem[p].lit
					}

//line simplify.gw:526
					kv = w >> 1
					mems++
					if w&1 != 0 {
						if vmem[kv].status == varNorm {
							mems++
							vmem[kv].status = forcedFalse
							vmem[kv].link = toDo
							toDo = kv
//line simplify.gw:531
						} else if vmem[kv].status == forcedTrue {
							goto unsat
						}
					} else {
						if vmem[kv].status == varNorm {
							mems++
							vmem[kv].status = forcedTrue
							vmem[kv].link = toDo
							toDo = kv
//line simplify.gw:537
						} else if vmem[kv].status == forcedFalse {
							goto unsat
						}
					}

//line simplify.gw:649
				}

//line simplify.gw:655
				bits2 = 0
				for mems, t2 = mems+1, mem[cd].right; t2 >= clsHeadTop; mems, t2 = mems+1, mem[t2].right {
					mems += 2
					bits2 |= mem[mem[t2].lit].sig
//line simplify.gw:658
				}
				mems++
				mem[cd].sig = bits2

//line simplify.gw:651

//line simplify.gw:662
				mems++
				if cmem[cd-litHeadTop].link == 0 {
					mems++
					cmem[cd-litHeadTop].link = strengthened
					strengthened = cd
//line simplify.gw:665
				}

//line simplify.gw:652
			}

//line simplify.gw:604
		}
		varsGone++
	}

//line simplify.gw:613
	if mems > par.Timeout {
		err = ErrTimeout
		goto finishUp
	}
	if mems >= nextCheck {
		nextCheck = mems + checkEvery
		if e := ctx.Err(); e != nil {
			err = e
			goto finishUp
		}
	}

//line simplify.gw:920
	for strengthened != sentinel {
		c = strengthened
		mems++
		strengthened = cmem[c-litHeadTop].link
//line simplify.gw:923
		mems++
		if mem[c].cls != 0 {
			mems++
			cmem[c-litHeadTop].link = 0
//line simplify.gw:926

//line simplify.gw:733
			mems += 3
			p = mem[c].right
			l = mem[p].lit
			k = mem[l].lit
//line simplify.gw:734
			for mems, p = mems+1, mem[p].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
				mems++
				ll = mem[p].lit
//line simplify.gw:736
				mems++
				if mem[ll].lit < k {
					k, l = mem[ll].lit, ll
				}
			}

//line simplify.gw:711
			mems += 3
			sz, bits, v = mem[c].cls, mem[c].sig, mem[c].left
//line simplify.gw:712
			for mems, pp = mems+1, mem[l].down; pp >= litHeadTop; mems, pp = mems+1, mem[pp].down {
				mems++
				cc = mem[pp].cls
//line simplify.gw:714
				if cc == c {
					continue
				}
				subTries++
				mems++
				if bits&^mem[cc].sig != 0 {
					continue
				}
				mems++
				if mem[cc].cls < sz {
					continue
				}

//line simplify.gw:747
				mems++
				q, qq = v, mem[cc].left
//line simplify.gw:748
				for {
					mems += 2
					l, ll = mem[q].lit, mem[qq].lit
//line simplify.gw:750

//line simplify.gw:767
					for l < ll {
						mems++
						qq = mem[qq].left
//line simplify.gw:769
						if qq < clsHeadTop {
							ll = 0
						} else {
							mems++
							ll = mem[qq].lit
//line simplify.gw:773
						}
					}

//line simplify.gw:751
					if l > ll {
						break
					}
					mems++
					q = mem[q].left
//line simplify.gw:755
					if q < clsHeadTop {
						l = 0
						break
					}
					mems++
					qq = mem[qq].left
//line simplify.gw:760
					if qq < clsHeadTop {
						ll = 0
						break
					}
				}

//line simplify.gw:727
				if l > ll {
					subFalse++
				} else /*line simplify.gw:777*/ {
//line simplify.gw:778
					subTotal++
					for mems, p = mems+1, mem[cc].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
						mems++
						w = mem[p].lit
//line simplify.gw:781

//line simplify.gw:693
						mems++
						q, r = mem[p].up, mem[p].down
//line simplify.gw:694
						mems += 2
						mem[q].down = r
						mem[r].up = q
//line simplify.gw:695
						mems++
						vmem[w>>1].stable = 0
//line simplify.gw:696
						mems += 2
						mem[w].lit--
//line simplify.gw:697
						if mem[w].lit == 0 {

//line simplify.gw:550
							kv = w >> 1
							mems++
							if vmem[kv].status == varNorm {
								mems++
								if w&1 != 0 {
									vmem[kv].status = forcedTrue
								} else {
									vmem[kv].status = forcedFalse
								}
								vmem[kv].link = toDo
								toDo = kv
//line simplify.gw:560
							} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
								mems++
								vmem[kv].status = elimQuiet
								vmem[kv].stable = 1
//line simplify.gw:562
							}

//line simplify.gw:699
						}

//line simplify.gw:782
					}
					mems++
					mem[mem[cc].right].left = avail
					avail = mem[cc].left
//line simplify.gw:784
					mems++
					mem[cc].cls = 0
					clausesGone++
//line simplify.gw:785
				} /*line simplify.gw:729*/
//line simplify.gw:730
			}

//line simplify.gw:927

//line simplify.gw:591
			for toDo != 0 {
				k = toDo
				mems++
				toDo = vmem[k].link
//line simplify.gw:594
				if vmem[k].status != elimQuiet {
					if vmem[k].status == forcedTrue {
						l = k + k
					} else {
						l = k + k + 1
					}
					pre.erp = append(pre.erp, erpCell{Lit(l), erpDef})
					mems++
					vmem[k].stable = 1
//line simplify.gw:602

//line simplify.gw:672
					for mems, ll = mems+1, mem[l].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
						mems++
						cd = mem[ll].cls
//line simplify.gw:674
						for mems, p = mems+1, mem[cd].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
							if p != ll {
								mems++
								w = mem[p].lit
//line simplify.gw:677

//line simplify.gw:693
								mems++
								q, r = mem[p].up, mem[p].down
//line simplify.gw:694
								mems += 2
								mem[q].down = r
								mem[r].up = q
//line simplify.gw:695
								mems++
								vmem[w>>1].stable = 0
//line simplify.gw:696
								mems += 2
								mem[w].lit--
//line simplify.gw:697
								if mem[w].lit == 0 {

//line simplify.gw:550
									kv = w >> 1
									mems++
									if vmem[kv].status == varNorm {
										mems++
										if w&1 != 0 {
											vmem[kv].status = forcedTrue
										} else {
											vmem[kv].status = forcedFalse
										}
										vmem[kv].link = toDo
										toDo = kv
//line simplify.gw:560
									} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
										mems++
										vmem[kv].status = elimQuiet
										vmem[kv].stable = 1
//line simplify.gw:562
									}

//line simplify.gw:699
								}

//line simplify.gw:678
							}
						}
						mems++
						mem[mem[cd].right].left = avail
						avail = mem[cd].left
//line simplify.gw:681
						mems++
						mem[cd].cls = 0
						clausesGone++
//line simplify.gw:682
					}

//line simplify.gw:603

//line simplify.gw:634
					for mems, ll = mems+1, mem[l^1].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
						mems++
						cd = mem[ll].cls
//line simplify.gw:636
						mems++
						p, q = mem[ll].left, mem[ll].right
//line simplify.gw:637
						mems += 2
						mem[p].right = q
						mem[q].left = p
//line simplify.gw:638
						mems++
						mem[ll].left = avail
						avail = ll
//line simplify.gw:639
						mems++
						j = mem[cd].cls - 1
//line simplify.gw:640
						mems++
						mem[cd].cls = j
//line simplify.gw:641
						if j == 1 {
							mems++
							if p == cd {
								w = mem[q].lit
							} else {
								w = mem[p].lit
							}

//line simplify.gw:526
							kv = w >> 1
							mems++
							if w&1 != 0 {
								if vmem[kv].status == varNorm {
									mems++
									vmem[kv].status = forcedFalse
									vmem[kv].link = toDo
									toDo = kv
//line simplify.gw:531
								} else if vmem[kv].status == forcedTrue {
									goto unsat
								}
							} else {
								if vmem[kv].status == varNorm {
									mems++
									vmem[kv].status = forcedTrue
									vmem[kv].link = toDo
									toDo = kv
//line simplify.gw:537
								} else if vmem[kv].status == forcedFalse {
									goto unsat
								}
							}

//line simplify.gw:649
						}

//line simplify.gw:655
						bits2 = 0
						for mems, t2 = mems+1, mem[cd].right; t2 >= clsHeadTop; mems, t2 = mems+1, mem[t2].right {
							mems += 2
							bits2 |= mem[mem[t2].lit].sig
//line simplify.gw:658
						}
						mems++
						mem[cd].sig = bits2

//line simplify.gw:651

//line simplify.gw:662
						mems++
						if cmem[cd-litHeadTop].link == 0 {
							mems++
							cmem[cd-litHeadTop].link = strengthened
							strengthened = cd
//line simplify.gw:665
						}

//line simplify.gw:652
					}

//line simplify.gw:604
				}
				varsGone++
			}

//line simplify.gw:613
			if mems > par.Timeout {
				err = ErrTimeout
				goto finishUp
			}
			if mems >= nextCheck {
				nextCheck = mems + checkEvery
				if e := ctx.Err(); e != nil {
					err = e
					goto finishUp
				}
			}

//line simplify.gw:928

//line simplify.gw:934
			mems++
			if mem[c].cls != 0 {
				specialcase = 0

//line simplify.gw:805
				mems += 3
				sz, bits, v = mem[c].cls, mem[c].sig, mem[c].left
//line simplify.gw:806
				for mems, vv = mems+1, v; vv >= clsHeadTop; mems, vv = mems+1, mem[vv].left {
					mems++
					u = mem[vv].lit
//line simplify.gw:808
					if specialcase != 0 /*line simplify.gw:1489*/ {
//line simplify.gw:1490
						mems++
						if mem[u^1].cls != round {
							continue
						}
						t2 = mem[c].cls
						if mem[u].cls != round {
							t2--
						}
						mems++
						if cmem[c-litHeadTop].size>>2 != t2 {
							continue
						}
					} /*line simplify.gw:808*/
//line simplify.gw:809
					mems++
					ubits = bits &^ mem[u].sig
//line simplify.gw:810
					for mems, pp = mems+1, mem[u^1].down; pp >= litHeadTop; mems, pp = mems+1, mem[pp].down {
						strTries++
						mems++
						cc = mem[pp].cls
//line simplify.gw:813
						mems++
						if ubits&^mem[cc].sig != 0 {
							continue
						}
						mems++
						if mem[cc].cls < sz {
							continue
						}

//line simplify.gw:829
						mems++
						q, qq = v, mem[cc].left
//line simplify.gw:830
						for {
							mems += 2
							l, ll = mem[q].lit, mem[qq].lit
//line simplify.gw:832
							if l == u {
								l ^= 1
							}

//line simplify.gw:767
							for l < ll {
								mems++
								qq = mem[qq].left
//line simplify.gw:769
								if qq < clsHeadTop {
									ll = 0
								} else {
									mems++
									ll = mem[qq].lit
//line simplify.gw:773
								}
							}

//line simplify.gw:836
							if l > ll {
								break
							}
							mems++
							q = mem[q].left
//line simplify.gw:840
							if q < clsHeadTop {
								l = 0
								break
							}
							mems++
							qq = mem[qq].left
//line simplify.gw:845
							if qq < clsHeadTop {
								ll = 0
								break
							}
						}

//line simplify.gw:822
						if l > ll {
							strFalse++
						} else /*line simplify.gw:856*/ {
//line simplify.gw:857
							ccbits = 0
							strTotal++
							for mems, p = mems+1, mem[cc].right; ; mems, p = mems+1, mem[p].right {
								mems++
								w = mem[p].lit
//line simplify.gw:861
								mems++
								vmem[w>>1].stable = 0
//line simplify.gw:862
								if w == u^1 {
									break
								}
								mems++
								ccbits |= mem[w].sig
//line simplify.gw:866
							}
							mems += 2
							mem[w].lit--
//line simplify.gw:868
							if mem[w].lit == 0 {

//line simplify.gw:550
								kv = w >> 1
								mems++
								if vmem[kv].status == varNorm {
									mems++
									if w&1 != 0 {
										vmem[kv].status = forcedTrue
									} else {
										vmem[kv].status = forcedFalse
									}
									vmem[kv].link = toDo
									toDo = kv
//line simplify.gw:560
								} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
									mems++
									vmem[kv].status = elimQuiet
									vmem[kv].stable = 1
//line simplify.gw:562
								}

//line simplify.gw:870
							}

//line simplify.gw:888
							mems++
							q, w = mem[p].up, mem[p].down
//line simplify.gw:889
							mems += 2
							mem[q].down = w
							mem[w].up = q
//line simplify.gw:890
							mems++
							q, w = mem[p].right, mem[p].left
//line simplify.gw:891
							mems += 2
							mem[q].left = w
							mem[w].right = q
//line simplify.gw:892
							mems++
							mem[p].left = avail
							avail = p

//line simplify.gw:872
							for p = q; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
								mems++
								q = mem[p].lit
//line simplify.gw:874
								mems++
								vmem[q>>1].stable = 0
//line simplify.gw:875
								mems++
								ccbits |= mem[q].sig
//line simplify.gw:876
							}
							mems++
							mem[cc].sig = ccbits
//line simplify.gw:878

//line simplify.gw:899
							mems += 2
							mem[cc].cls--
//line simplify.gw:900
							if mem[cc].cls <= 1 {
								if mem[cc].cls == 0 {
									panic("sat: this can't happen (strengthening)")
								}
								mems += 2
								w = mem[mem[cc].right].lit
//line simplify.gw:905

//line simplify.gw:526
								kv = w >> 1
								mems++
								if w&1 != 0 {
									if vmem[kv].status == varNorm {
										mems++
										vmem[kv].status = forcedFalse
										vmem[kv].link = toDo
										toDo = kv
//line simplify.gw:531
									} else if vmem[kv].status == forcedTrue {
										goto unsat
									}
								} else {
									if vmem[kv].status == varNorm {
										mems++
										vmem[kv].status = forcedTrue
										vmem[kv].link = toDo
										toDo = kv
//line simplify.gw:537
									} else if vmem[kv].status == forcedFalse {
										goto unsat
									}
								}

//line simplify.gw:906
							}

//line simplify.gw:879
							mems++
							if cmem[cc-litHeadTop].link == 0 {
								mems++
								cmem[cc-litHeadTop].link = strengthened
								strengthened = cc
//line simplify.gw:882
							}
						} /*line simplify.gw:824*/
//line simplify.gw:825
					}
				}

//line simplify.gw:938

//line simplify.gw:591
				for toDo != 0 {
					k = toDo
					mems++
					toDo = vmem[k].link
//line simplify.gw:594
					if vmem[k].status != elimQuiet {
						if vmem[k].status == forcedTrue {
							l = k + k
						} else {
							l = k + k + 1
						}
						pre.erp = append(pre.erp, erpCell{Lit(l), erpDef})
						mems++
						vmem[k].stable = 1
//line simplify.gw:602

//line simplify.gw:672
						for mems, ll = mems+1, mem[l].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
							mems++
							cd = mem[ll].cls
//line simplify.gw:674
							for mems, p = mems+1, mem[cd].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
								if p != ll {
									mems++
									w = mem[p].lit
//line simplify.gw:677

//line simplify.gw:693
									mems++
									q, r = mem[p].up, mem[p].down
//line simplify.gw:694
									mems += 2
									mem[q].down = r
									mem[r].up = q
//line simplify.gw:695
									mems++
									vmem[w>>1].stable = 0
//line simplify.gw:696
									mems += 2
									mem[w].lit--
//line simplify.gw:697
									if mem[w].lit == 0 {

//line simplify.gw:550
										kv = w >> 1
										mems++
										if vmem[kv].status == varNorm {
											mems++
											if w&1 != 0 {
												vmem[kv].status = forcedTrue
											} else {
												vmem[kv].status = forcedFalse
											}
											vmem[kv].link = toDo
											toDo = kv
//line simplify.gw:560
										} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
											mems++
											vmem[kv].status = elimQuiet
											vmem[kv].stable = 1
//line simplify.gw:562
										}

//line simplify.gw:699
									}

//line simplify.gw:678
								}
							}
							mems++
							mem[mem[cd].right].left = avail
							avail = mem[cd].left
//line simplify.gw:681
							mems++
							mem[cd].cls = 0
							clausesGone++
//line simplify.gw:682
						}

//line simplify.gw:603

//line simplify.gw:634
						for mems, ll = mems+1, mem[l^1].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
							mems++
							cd = mem[ll].cls
//line simplify.gw:636
							mems++
							p, q = mem[ll].left, mem[ll].right
//line simplify.gw:637
							mems += 2
							mem[p].right = q
							mem[q].left = p
//line simplify.gw:638
							mems++
							mem[ll].left = avail
							avail = ll
//line simplify.gw:639
							mems++
							j = mem[cd].cls - 1
//line simplify.gw:640
							mems++
							mem[cd].cls = j
//line simplify.gw:641
							if j == 1 {
								mems++
								if p == cd {
									w = mem[q].lit
								} else {
									w = mem[p].lit
								}

//line simplify.gw:526
								kv = w >> 1
								mems++
								if w&1 != 0 {
									if vmem[kv].status == varNorm {
										mems++
										vmem[kv].status = forcedFalse
										vmem[kv].link = toDo
										toDo = kv
//line simplify.gw:531
									} else if vmem[kv].status == forcedTrue {
										goto unsat
									}
								} else {
									if vmem[kv].status == varNorm {
										mems++
										vmem[kv].status = forcedTrue
										vmem[kv].link = toDo
										toDo = kv
//line simplify.gw:537
									} else if vmem[kv].status == forcedFalse {
										goto unsat
									}
								}

//line simplify.gw:649
							}

//line simplify.gw:655
							bits2 = 0
							for mems, t2 = mems+1, mem[cd].right; t2 >= clsHeadTop; mems, t2 = mems+1, mem[t2].right {
								mems += 2
								bits2 |= mem[mem[t2].lit].sig
//line simplify.gw:658
							}
							mems++
							mem[cd].sig = bits2

//line simplify.gw:651

//line simplify.gw:662
							mems++
							if cmem[cd-litHeadTop].link == 0 {
								mems++
								cmem[cd-litHeadTop].link = strengthened
								strengthened = cd
//line simplify.gw:665
							}

//line simplify.gw:652
						}

//line simplify.gw:604
					}
					varsGone++
				}

//line simplify.gw:613
				if mems > par.Timeout {
					err = ErrTimeout
					goto finishUp
				}
				if mems >= nextCheck {
					nextCheck = mems + checkEvery
					if e := ctx.Err(); e != nil {
						err = e
						goto finishUp
					}
				}

//line simplify.gw:939
				mems++
				mem[c].lit = round
//line simplify.gw:940
				mems++
				cmem[c-litHeadTop].size = 0
//line simplify.gw:941
			}

//line simplify.gw:929
		}
	}
	c = csave

//line simplify.gw:1386
	for round = 1; round <= uint32(par.MaxRounds); round++ {
		progress = varsGone

//line simplify.gw:1232
		for b = 2; b <= uint32(par.Buckets); b++ {
			mems++
			bucket[b] = 0
//line simplify.gw:1234
		}
		for x = vars; x != 0; x-- {
			mems++
			if vmem[x].stable != 0 {
				continue
			}
			if vmem[x].status != varNorm {
				panic("sat: this can't happen (touched and eliminated)")
			}
			l = x + x
			mems += 2
			p, q = mem[l].lit, mem[l+1].lit
//line simplify.gw:1245
			if p > uint32(par.Cutoff) && q > uint32(par.Cutoff) {
				goto reject
			}
			b = p + q
			if uint64(p)*uint64(q) > uint64(b)+par.Optimism {
				goto reject
			}
			b = min(b, uint32(par.Buckets))
			mems += 2
			vmem[x].blink = bucket[b]
//line simplify.gw:1254
			mems++
			bucket[b] = x
//line simplify.gw:1255
			continue
		reject:
			mems++
			vmem[x].stable = 1
//line simplify.gw:1258
		}

//line simplify.gw:1215
		for b = 2; b <= uint32(par.Buckets); b++ {
			mems++
			if bucket[b] != 0 {
				for x = bucket[b]; x != 0; mems, x = mems+1, vmem[x].blink {
					mems++
					if vmem[x].stable == 0 {

//line simplify.gw:1133
						l = x + x
						mems += 2
						clausesSaved = int(mem[l].lit + mem[l+1].lit)
//line simplify.gw:1135
						if mem[l].lit > uint32(par.Cutoff) && mem[l+1].lit > uint32(par.Cutoff) {
							goto elimDone
						}
						if uint64(mem[l].lit)*uint64(mem[l+1].lit) > uint64(mem[l].lit+mem[l+1].lit)+par.Optimism {
							goto elimDone
						}
						elimTries++

//line simplify.gw:1054
						stbits = 0
						beta0 = 0
						stamp++
//line simplify.gw:1055
						ll = l ^ 1

//line simplify.gw:1071
						for mems, p = mems+1, mem[l].down; p >= litHeadTop; mems, p = mems+1, mem[p].down {
							mems += 2
							if mem[mem[p].cls].cls == 2 {
								mems++
								q = mem[p].right
//line simplify.gw:1075
								if q < clsHeadTop {
									mems++
									q = mem[p].left
//line simplify.gw:1077
								}
								mems += 2
								lmem[mem[q].lit] = stamp
//line simplify.gw:1079
								mems++
								stbits |= mem[mem[q].lit^1].sig
//line simplify.gw:1080
							}
						}

//line simplify.gw:1057
						if stbits != 0 {
							mems++
							stbits |= mem[ll].sig
//line simplify.gw:1059
							for mems, p = mems+1, mem[ll].down; p >= litHeadTop; mems, p = mems+1, mem[p].down {
								mems++
								c = mem[p].cls
//line simplify.gw:1061
								mems++
								if mem[c].sig&^stbits == 0 /*line simplify.gw:1084*/ {
//line simplify.gw:1085
									for mems, q = mems+1, mem[p].left; q != p; mems, q = mems+1, mem[q].left {
										if q < clsHeadTop {
											continue
										}
										mems += 2
										if lmem[mem[q].lit^1] != stamp {
											break
										}
									}
									if q == p {
										beta0 = c
										break
									}
								} /*line simplify.gw:1062*/
//line simplify.gw:1063
							}
						}
						if beta0 != 0 {
							stamp++

//line simplify.gw:1101
							if mem[p].cls != beta0 || mem[p].lit != ll {
								panic("sat: this can't happen (partitioning)")
							}
							for mems, q = mems+1, mem[p].left; q != p; mems, q = mems+1, mem[q].left {
								if q < clsHeadTop {
									continue
								}
								mems += 2
								lmem[mem[q].lit^1] = stamp
//line simplify.gw:1109
							}

//line simplify.gw:1068
						}

//line simplify.gw:1143
						if beta0 == 0 {
							l++

//line simplify.gw:1054
							stbits = 0
							beta0 = 0
							stamp++
//line simplify.gw:1055
							ll = l ^ 1

//line simplify.gw:1071
							for mems, p = mems+1, mem[l].down; p >= litHeadTop; mems, p = mems+1, mem[p].down {
								mems += 2
								if mem[mem[p].cls].cls == 2 {
									mems++
									q = mem[p].right
//line simplify.gw:1075
									if q < clsHeadTop {
										mems++
										q = mem[p].left
//line simplify.gw:1077
									}
									mems += 2
									lmem[mem[q].lit] = stamp
//line simplify.gw:1079
									mems++
									stbits |= mem[mem[q].lit^1].sig
//line simplify.gw:1080
								}
							}

//line simplify.gw:1057
							if stbits != 0 {
								mems++
								stbits |= mem[ll].sig
//line simplify.gw:1059
								for mems, p = mems+1, mem[ll].down; p >= litHeadTop; mems, p = mems+1, mem[p].down {
									mems++
									c = mem[p].cls
//line simplify.gw:1061
									mems++
									if mem[c].sig&^stbits == 0 /*line simplify.gw:1084*/ {
//line simplify.gw:1085
										for mems, q = mems+1, mem[p].left; q != p; mems, q = mems+1, mem[q].left {
											if q < clsHeadTop {
												continue
											}
											mems += 2
											if lmem[mem[q].lit^1] != stamp {
												break
											}
										}
										if q == p {
											beta0 = c
											break
										}
									} /*line simplify.gw:1062*/
//line simplify.gw:1063
								}
							}
							if beta0 != 0 {
								stamp++

//line simplify.gw:1101
								if mem[p].cls != beta0 || mem[p].lit != ll {
									panic("sat: this can't happen (partitioning)")
								}
								for mems, q = mems+1, mem[p].left; q != p; mems, q = mems+1, mem[q].left {
									if q < clsHeadTop {
										continue
									}
									mems += 2
									lmem[mem[q].lit^1] = stamp
//line simplify.gw:1109
								}

//line simplify.gw:1068
							}

//line simplify.gw:1146
						}
						if beta0 != 0 {
							funcTotal++
						}
						lastNew = 0

//line simplify.gw:1159
						for mems, alf = mems+1, mem[l].down; alf >= litHeadTop; mems, alf = mems+1, mem[alf].down {
							mems++
							c = mem[alf].cls
//line simplify.gw:1161

//line simplify.gw:1178
							if beta0 == 0 {
								alpha0 = true
							} else {
								alpha0 = false
								mems++
								if mem[c].cls == 2 {
									mems++
									q = mem[c].right
//line simplify.gw:1185
									if q == alf {
										q = mem[c].left
									}
									mems += 2
									if lmem[mem[q].lit] == stamp {
										alpha0 = true
									}
								}
							}

//line simplify.gw:1162
							for mems, bet = mems+1, mem[ll].down; bet >= litHeadTop; mems, bet = mems+1, mem[bet].down {
								mems++
								cc = mem[bet].cls
//line simplify.gw:1164
								if cc == beta0 && alpha0 || cc != beta0 && !alpha0 {
									continue
								}

//line simplify.gw:962
								p = 1
								mems += 2
								v = mem[c].left
								u = mem[v].lit
//line simplify.gw:964
								mems += 2
								vv = mem[cc].left
								uu = mem[vv].lit
//line simplify.gw:965
								for u+uu != 0 {
									if u == uu {

//line simplify.gw:1004
										q = p

//line simplify.gw:1014
										if avail != 0 {
											p = avail
											mems++
											avail = mem[p].left
//line simplify.gw:1017
										} else {
											if uint64(xcells) == memMax {
												err = ErrMemory
												goto record
											}
											p = xcells
											xcells++
										}

//line simplify.gw:1006
										mems += 2
										mem[q].left = p
										mem[p].lit = u

//line simplify.gw:968

//line simplify.gw:984
										mems++
										v = mem[v].left
//line simplify.gw:985
										if v < clsHeadTop {
											u = 0
										} else {
											mems++
											u = mem[v].lit
//line simplify.gw:989
										}

//line simplify.gw:969

//line simplify.gw:992
										mems++
										vv = mem[vv].left
//line simplify.gw:993
										if vv < clsHeadTop {
											uu = 0
										} else {
											mems++
											uu = mem[vv].lit
//line simplify.gw:997
										}

//line simplify.gw:970
									} else if u == uu^1 {
										if u != l /*line simplify.gw:1027*/ {
//line simplify.gw:1028
											if p != 1 {
												mems += 2
												mem[p].left = avail
												avail = mem[1].left
//line simplify.gw:1030
											}
											p = 0
											break
										} /*line simplify.gw:971*/
//line simplify.gw:972

//line simplify.gw:984
										mems++
										v = mem[v].left
//line simplify.gw:985
										if v < clsHeadTop {
											u = 0
										} else {
											mems++
											u = mem[v].lit
//line simplify.gw:989
										}

//line simplify.gw:973

//line simplify.gw:992
										mems++
										vv = mem[vv].left
//line simplify.gw:993
										if vv < clsHeadTop {
											uu = 0
										} else {
											mems++
											uu = mem[vv].lit
//line simplify.gw:997
										}

//line simplify.gw:974
									} else if u > uu {

//line simplify.gw:1004
										q = p

//line simplify.gw:1014
										if avail != 0 {
											p = avail
											mems++
											avail = mem[p].left
//line simplify.gw:1017
										} else {
											if uint64(xcells) == memMax {
												err = ErrMemory
												goto record
											}
											p = xcells
											xcells++
										}

//line simplify.gw:1006
										mems += 2
										mem[q].left = p
										mem[p].lit = u

//line simplify.gw:976

//line simplify.gw:984
										mems++
										v = mem[v].left
//line simplify.gw:985
										if v < clsHeadTop {
											u = 0
										} else {
											mems++
											u = mem[v].lit
//line simplify.gw:989
										}

//line simplify.gw:977
									} else {

//line simplify.gw:1009
										q = p

//line simplify.gw:1014
										if avail != 0 {
											p = avail
											mems++
											avail = mem[p].left
//line simplify.gw:1017
										} else {
											if uint64(xcells) == memMax {
												err = ErrMemory
												goto record
											}
											p = xcells
											xcells++
										}

//line simplify.gw:1011
										mems += 2
										mem[q].left = p
										mem[p].lit = uu

//line simplify.gw:979

//line simplify.gw:992
										mems++
										vv = mem[vv].left
//line simplify.gw:993
										if vv < clsHeadTop {
											uu = 0
										} else {
											mems++
											uu = mem[vv].lit
//line simplify.gw:997
										}

//line simplify.gw:980
									}
								}

//line simplify.gw:1168
								if p != 0 {
									mems++
									mem[p].left = 0
//line simplify.gw:1170
									mems += 2
									mem[lastNew].down = mem[1].left
//line simplify.gw:1171
									mems++
									lastNew = mem[1].left
									mem[lastNew].right = p
//line simplify.gw:1172
									if clausesSaved--; clausesSaved < 0 /*line simplify.gw:1198*/ {
//line simplify.gw:1199
										for mems, p = mems+1, mem[0].down; ; mems, p = mems+1, mem[p].down {
											mems += 2
											mem[mem[p].right].left = avail
											avail = p
//line simplify.gw:1201
											if p == lastNew {
												break
											}
										}
										goto elimDone
									} /*line simplify.gw:1172*/
//line simplify.gw:1173
								}
							}
						}

//line simplify.gw:1152
						mems++
						mem[lastNew].down = 0

//line simplify.gw:1222

//line simplify.gw:1284
						if beta0 != 0 {
							pre.erp = append(pre.erp, erpCell{Lit(l), erpDef})
							flag := uint8(erpFirst)
							for mems, q = mems+1, mem[beta0].right; q >= clsHeadTop; mems, q = mems+1, mem[q].right {
								mems++
								if mem[q].lit != ll {
									pre.erp = append(pre.erp, erpCell{Lit(mem[q].lit), flag})
									flag = 0
								}
							}
						} else /*line simplify.gw:1297*/ {
//line simplify.gw:1298
							mems++
							k, v = mem[l].lit, l
//line simplify.gw:1299
							mems++
							if k > mem[ll].lit {
								k, v = mem[ll].lit, ll
							}
							pre.erp = append(pre.erp, erpCell{Lit(v ^ 1), erpDef})
							for mems, p = mems+1, mem[v].down; p >= litHeadTop; mems, p = mems+1, mem[p].down {
								flag := uint8(erpFirst)
								for mems, q = mems+1, mem[p].right; q != p; mems, q = mems+1, mem[q].right {
									if q >= clsHeadTop {
										mems++
										pre.erp = append(pre.erp, erpCell{Lit(mem[q].lit), flag})
//line simplify.gw:1309
										flag = 0
									}
								}
							}
						} /*line simplify.gw:1294*/

//line simplify.gw:1266
						mems += 2
						mem[lastNew].down = 0
						lastNew = mem[0].down
//line simplify.gw:1267
						v = x + x

//line simplify.gw:1319
						for mems, p = mems+1, mem[v].down; p >= litHeadTop; mems, p = mems+1, mem[p].down {
							mems++
							c = mem[p].cls
//line simplify.gw:1321
							mems++
							q, r = mem[c].right, mem[c].left
//line simplify.gw:1322
							mems += 2
							mem[q].left = r
							mem[r].right = q
//line simplify.gw:1323
							if lastNew != 0 {
								mems++
								pp = mem[lastNew].down
//line simplify.gw:1325

//line simplify.gw:1338
								for q, r, sz, bits = lastNew, c, 0, 0; q != 0; mems, r, q = mems+1, q, mem[q].left {
									mems++
									u = mem[q].lit
//line simplify.gw:1340
									mems += 2
									mem[u].lit++
//line simplify.gw:1341
									mems++
									w = mem[u].up
//line simplify.gw:1342
									mems += 2
									mem[u].up = q
									mem[w].down = q
//line simplify.gw:1343
									mems++
									mem[q].up = w
									mem[q].down = u
//line simplify.gw:1344
									mems++
									bits |= mem[u].sig
//line simplify.gw:1345
									mems++
									mem[q].right = r
//line simplify.gw:1346
									mems++
									mem[q].cls = c
//line simplify.gw:1347
									sz++
								}
								mems += 2
								mem[c].cls = sz
								mem[c].sig = bits
//line simplify.gw:1350
								mems += 2
								mem[c].left = lastNew
								mem[c].right = r
								mem[r].left = c
//line simplify.gw:1351
								if sz == 1 {
									mems++
									w = mem[r].lit
//line simplify.gw:1353

//line simplify.gw:526
									kv = w >> 1
									mems++
									if w&1 != 0 {
										if vmem[kv].status == varNorm {
											mems++
											vmem[kv].status = forcedFalse
											vmem[kv].link = toDo
											toDo = kv
//line simplify.gw:531
										} else if vmem[kv].status == forcedTrue {
											goto unsat
										}
									} else {
										if vmem[kv].status == varNorm {
											mems++
											vmem[kv].status = forcedTrue
											vmem[kv].link = toDo
											toDo = kv
//line simplify.gw:537
										} else if vmem[kv].status == forcedFalse {
											goto unsat
										}
									}

//line simplify.gw:1354
								}

//line simplify.gw:1326
								mems++
								cmem[c-litHeadTop].size = 1
//line simplify.gw:1327
								mems++
								lastNew = pp
//line simplify.gw:1328
							} else {
								mems++
								mem[c].cls = 0
//line simplify.gw:1330
							}
						}

//line simplify.gw:1269
						v++

//line simplify.gw:1319
						for mems, p = mems+1, mem[v].down; p >= litHeadTop; mems, p = mems+1, mem[p].down {
							mems++
							c = mem[p].cls
//line simplify.gw:1321
							mems++
							q, r = mem[c].right, mem[c].left
//line simplify.gw:1322
							mems += 2
							mem[q].left = r
							mem[r].right = q
//line simplify.gw:1323
							if lastNew != 0 {
								mems++
								pp = mem[lastNew].down
//line simplify.gw:1325

//line simplify.gw:1338
								for q, r, sz, bits = lastNew, c, 0, 0; q != 0; mems, r, q = mems+1, q, mem[q].left {
									mems++
									u = mem[q].lit
//line simplify.gw:1340
									mems += 2
									mem[u].lit++
//line simplify.gw:1341
									mems++
									w = mem[u].up
//line simplify.gw:1342
									mems += 2
									mem[u].up = q
									mem[w].down = q
//line simplify.gw:1343
									mems++
									mem[q].up = w
									mem[q].down = u
//line simplify.gw:1344
									mems++
									bits |= mem[u].sig
//line simplify.gw:1345
									mems++
									mem[q].right = r
//line simplify.gw:1346
									mems++
									mem[q].cls = c
//line simplify.gw:1347
									sz++
								}
								mems += 2
								mem[c].cls = sz
								mem[c].sig = bits
//line simplify.gw:1350
								mems += 2
								mem[c].left = lastNew
								mem[c].right = r
								mem[r].left = c
//line simplify.gw:1351
								if sz == 1 {
									mems++
									w = mem[r].lit
//line simplify.gw:1353

//line simplify.gw:526
									kv = w >> 1
									mems++
									if w&1 != 0 {
										if vmem[kv].status == varNorm {
											mems++
											vmem[kv].status = forcedFalse
											vmem[kv].link = toDo
											toDo = kv
//line simplify.gw:531
										} else if vmem[kv].status == forcedTrue {
											goto unsat
										}
									} else {
										if vmem[kv].status == varNorm {
											mems++
											vmem[kv].status = forcedTrue
											vmem[kv].link = toDo
											toDo = kv
//line simplify.gw:537
										} else if vmem[kv].status == forcedFalse {
											goto unsat
										}
									}

//line simplify.gw:1354
								}

//line simplify.gw:1326
								mems++
								cmem[c-litHeadTop].size = 1
//line simplify.gw:1327
								mems++
								lastNew = pp
//line simplify.gw:1328
							} else {
								mems++
								mem[c].cls = 0
//line simplify.gw:1330
							}
						}

//line simplify.gw:1361
						for mems, p = mems+1, mem[v].down; p >= litHeadTop; mems, p = mems+1, mem[p].down {
							for mems, q = mems+1, mem[p].right; q != p; mems, q = mems+1, mem[q].right {
								mems++
								r, w = mem[q].up, mem[q].down
//line simplify.gw:1364
								mems += 2
								mem[r].down = w
								mem[w].up = r
//line simplify.gw:1365
								mems++
								w = mem[q].lit
//line simplify.gw:1366
								mems++
								vmem[w>>1].stable = 0
//line simplify.gw:1367
								mems += 2
								mem[w].lit--
								mem[w].cls = round
//line simplify.gw:1368
								if mem[w].lit == 0 {

//line simplify.gw:550
									kv = w >> 1
									mems++
									if vmem[kv].status == varNorm {
										mems++
										if w&1 != 0 {
											vmem[kv].status = forcedTrue
										} else {
											vmem[kv].status = forcedFalse
										}
										vmem[kv].link = toDo
										toDo = kv
//line simplify.gw:560
									} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
										mems++
										vmem[kv].status = elimQuiet
										vmem[kv].stable = 1
//line simplify.gw:562
									}

//line simplify.gw:1370
								}
							}
							mems++
							mem[mem[p].right].left = avail
							avail = p
//line simplify.gw:1373
						}

//line simplify.gw:1272
						v--

//line simplify.gw:1361
						for mems, p = mems+1, mem[v].down; p >= litHeadTop; mems, p = mems+1, mem[p].down {
							for mems, q = mems+1, mem[p].right; q != p; mems, q = mems+1, mem[q].right {
								mems++
								r, w = mem[q].up, mem[q].down
//line simplify.gw:1364
								mems += 2
								mem[r].down = w
								mem[w].up = r
//line simplify.gw:1365
								mems++
								w = mem[q].lit
//line simplify.gw:1366
								mems++
								vmem[w>>1].stable = 0
//line simplify.gw:1367
								mems += 2
								mem[w].lit--
								mem[w].cls = round
//line simplify.gw:1368
								if mem[w].lit == 0 {

//line simplify.gw:550
									kv = w >> 1
									mems++
									if vmem[kv].status == varNorm {
										mems++
										if w&1 != 0 {
											vmem[kv].status = forcedTrue
										} else {
											vmem[kv].status = forcedFalse
										}
										vmem[kv].link = toDo
										toDo = kv
//line simplify.gw:560
									} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
										mems++
										vmem[kv].status = elimQuiet
										vmem[kv].stable = 1
//line simplify.gw:562
									}

//line simplify.gw:1370
								}
							}
							mems++
							mem[mem[p].right].left = avail
							avail = p
//line simplify.gw:1373
						}

//line simplify.gw:1274
						mems++
						vmem[x].status = elimRes
						varsGone++
//line simplify.gw:1275
						clausesGone += uint32(clausesSaved)

//line simplify.gw:1223

//line simplify.gw:918
						csave = c

//line simplify.gw:591
						for toDo != 0 {
							k = toDo
							mems++
							toDo = vmem[k].link
//line simplify.gw:594
							if vmem[k].status != elimQuiet {
								if vmem[k].status == forcedTrue {
									l = k + k
								} else {
									l = k + k + 1
								}
								pre.erp = append(pre.erp, erpCell{Lit(l), erpDef})
								mems++
								vmem[k].stable = 1
//line simplify.gw:602

//line simplify.gw:672
								for mems, ll = mems+1, mem[l].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
									mems++
									cd = mem[ll].cls
//line simplify.gw:674
									for mems, p = mems+1, mem[cd].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
										if p != ll {
											mems++
											w = mem[p].lit
//line simplify.gw:677

//line simplify.gw:693
											mems++
											q, r = mem[p].up, mem[p].down
//line simplify.gw:694
											mems += 2
											mem[q].down = r
											mem[r].up = q
//line simplify.gw:695
											mems++
											vmem[w>>1].stable = 0
//line simplify.gw:696
											mems += 2
											mem[w].lit--
//line simplify.gw:697
											if mem[w].lit == 0 {

//line simplify.gw:550
												kv = w >> 1
												mems++
												if vmem[kv].status == varNorm {
													mems++
													if w&1 != 0 {
														vmem[kv].status = forcedTrue
													} else {
														vmem[kv].status = forcedFalse
													}
													vmem[kv].link = toDo
													toDo = kv
//line simplify.gw:560
												} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
													mems++
													vmem[kv].status = elimQuiet
													vmem[kv].stable = 1
//line simplify.gw:562
												}

//line simplify.gw:699
											}

//line simplify.gw:678
										}
									}
									mems++
									mem[mem[cd].right].left = avail
									avail = mem[cd].left
//line simplify.gw:681
									mems++
									mem[cd].cls = 0
									clausesGone++
//line simplify.gw:682
								}

//line simplify.gw:603

//line simplify.gw:634
								for mems, ll = mems+1, mem[l^1].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
									mems++
									cd = mem[ll].cls
//line simplify.gw:636
									mems++
									p, q = mem[ll].left, mem[ll].right
//line simplify.gw:637
									mems += 2
									mem[p].right = q
									mem[q].left = p
//line simplify.gw:638
									mems++
									mem[ll].left = avail
									avail = ll
//line simplify.gw:639
									mems++
									j = mem[cd].cls - 1
//line simplify.gw:640
									mems++
									mem[cd].cls = j
//line simplify.gw:641
									if j == 1 {
										mems++
										if p == cd {
											w = mem[q].lit
										} else {
											w = mem[p].lit
										}

//line simplify.gw:526
										kv = w >> 1
										mems++
										if w&1 != 0 {
											if vmem[kv].status == varNorm {
												mems++
												vmem[kv].status = forcedFalse
												vmem[kv].link = toDo
												toDo = kv
//line simplify.gw:531
											} else if vmem[kv].status == forcedTrue {
												goto unsat
											}
										} else {
											if vmem[kv].status == varNorm {
												mems++
												vmem[kv].status = forcedTrue
												vmem[kv].link = toDo
												toDo = kv
//line simplify.gw:537
											} else if vmem[kv].status == forcedFalse {
												goto unsat
											}
										}

//line simplify.gw:649
									}

//line simplify.gw:655
									bits2 = 0
									for mems, t2 = mems+1, mem[cd].right; t2 >= clsHeadTop; mems, t2 = mems+1, mem[t2].right {
										mems += 2
										bits2 |= mem[mem[t2].lit].sig
//line simplify.gw:658
									}
									mems++
									mem[cd].sig = bits2

//line simplify.gw:651

//line simplify.gw:662
									mems++
									if cmem[cd-litHeadTop].link == 0 {
										mems++
										cmem[cd-litHeadTop].link = strengthened
										strengthened = cd
//line simplify.gw:665
									}

//line simplify.gw:652
								}

//line simplify.gw:604
							}
							varsGone++
						}

//line simplify.gw:613
						if mems > par.Timeout {
							err = ErrTimeout
							goto finishUp
						}
						if mems >= nextCheck {
							nextCheck = mems + checkEvery
							if e := ctx.Err(); e != nil {
								err = e
								goto finishUp
							}
						}

//line simplify.gw:920
						for strengthened != sentinel {
							c = strengthened
							mems++
							strengthened = cmem[c-litHeadTop].link
//line simplify.gw:923
							mems++
							if mem[c].cls != 0 {
								mems++
								cmem[c-litHeadTop].link = 0
//line simplify.gw:926

//line simplify.gw:733
								mems += 3
								p = mem[c].right
								l = mem[p].lit
								k = mem[l].lit
//line simplify.gw:734
								for mems, p = mems+1, mem[p].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
									mems++
									ll = mem[p].lit
//line simplify.gw:736
									mems++
									if mem[ll].lit < k {
										k, l = mem[ll].lit, ll
									}
								}

//line simplify.gw:711
								mems += 3
								sz, bits, v = mem[c].cls, mem[c].sig, mem[c].left
//line simplify.gw:712
								for mems, pp = mems+1, mem[l].down; pp >= litHeadTop; mems, pp = mems+1, mem[pp].down {
									mems++
									cc = mem[pp].cls
//line simplify.gw:714
									if cc == c {
										continue
									}
									subTries++
									mems++
									if bits&^mem[cc].sig != 0 {
										continue
									}
									mems++
									if mem[cc].cls < sz {
										continue
									}

//line simplify.gw:747
									mems++
									q, qq = v, mem[cc].left
//line simplify.gw:748
									for {
										mems += 2
										l, ll = mem[q].lit, mem[qq].lit
//line simplify.gw:750

//line simplify.gw:767
										for l < ll {
											mems++
											qq = mem[qq].left
//line simplify.gw:769
											if qq < clsHeadTop {
												ll = 0
											} else {
												mems++
												ll = mem[qq].lit
//line simplify.gw:773
											}
										}

//line simplify.gw:751
										if l > ll {
											break
										}
										mems++
										q = mem[q].left
//line simplify.gw:755
										if q < clsHeadTop {
											l = 0
											break
										}
										mems++
										qq = mem[qq].left
//line simplify.gw:760
										if qq < clsHeadTop {
											ll = 0
											break
										}
									}

//line simplify.gw:727
									if l > ll {
										subFalse++
									} else /*line simplify.gw:777*/ {
//line simplify.gw:778
										subTotal++
										for mems, p = mems+1, mem[cc].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
											mems++
											w = mem[p].lit
//line simplify.gw:781

//line simplify.gw:693
											mems++
											q, r = mem[p].up, mem[p].down
//line simplify.gw:694
											mems += 2
											mem[q].down = r
											mem[r].up = q
//line simplify.gw:695
											mems++
											vmem[w>>1].stable = 0
//line simplify.gw:696
											mems += 2
											mem[w].lit--
//line simplify.gw:697
											if mem[w].lit == 0 {

//line simplify.gw:550
												kv = w >> 1
												mems++
												if vmem[kv].status == varNorm {
													mems++
													if w&1 != 0 {
														vmem[kv].status = forcedTrue
													} else {
														vmem[kv].status = forcedFalse
													}
													vmem[kv].link = toDo
													toDo = kv
//line simplify.gw:560
												} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
													mems++
													vmem[kv].status = elimQuiet
													vmem[kv].stable = 1
//line simplify.gw:562
												}

//line simplify.gw:699
											}

//line simplify.gw:782
										}
										mems++
										mem[mem[cc].right].left = avail
										avail = mem[cc].left
//line simplify.gw:784
										mems++
										mem[cc].cls = 0
										clausesGone++
//line simplify.gw:785
									} /*line simplify.gw:729*/
//line simplify.gw:730
								}

//line simplify.gw:927

//line simplify.gw:591
								for toDo != 0 {
									k = toDo
									mems++
									toDo = vmem[k].link
//line simplify.gw:594
									if vmem[k].status != elimQuiet {
										if vmem[k].status == forcedTrue {
											l = k + k
										} else {
											l = k + k + 1
										}
										pre.erp = append(pre.erp, erpCell{Lit(l), erpDef})
										mems++
										vmem[k].stable = 1
//line simplify.gw:602

//line simplify.gw:672
										for mems, ll = mems+1, mem[l].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
											mems++
											cd = mem[ll].cls
//line simplify.gw:674
											for mems, p = mems+1, mem[cd].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
												if p != ll {
													mems++
													w = mem[p].lit
//line simplify.gw:677

//line simplify.gw:693
													mems++
													q, r = mem[p].up, mem[p].down
//line simplify.gw:694
													mems += 2
													mem[q].down = r
													mem[r].up = q
//line simplify.gw:695
													mems++
													vmem[w>>1].stable = 0
//line simplify.gw:696
													mems += 2
													mem[w].lit--
//line simplify.gw:697
													if mem[w].lit == 0 {

//line simplify.gw:550
														kv = w >> 1
														mems++
														if vmem[kv].status == varNorm {
															mems++
															if w&1 != 0 {
																vmem[kv].status = forcedTrue
															} else {
																vmem[kv].status = forcedFalse
															}
															vmem[kv].link = toDo
															toDo = kv
//line simplify.gw:560
														} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
															mems++
															vmem[kv].status = elimQuiet
															vmem[kv].stable = 1
//line simplify.gw:562
														}

//line simplify.gw:699
													}

//line simplify.gw:678
												}
											}
											mems++
											mem[mem[cd].right].left = avail
											avail = mem[cd].left
//line simplify.gw:681
											mems++
											mem[cd].cls = 0
											clausesGone++
//line simplify.gw:682
										}

//line simplify.gw:603

//line simplify.gw:634
										for mems, ll = mems+1, mem[l^1].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
											mems++
											cd = mem[ll].cls
//line simplify.gw:636
											mems++
											p, q = mem[ll].left, mem[ll].right
//line simplify.gw:637
											mems += 2
											mem[p].right = q
											mem[q].left = p
//line simplify.gw:638
											mems++
											mem[ll].left = avail
											avail = ll
//line simplify.gw:639
											mems++
											j = mem[cd].cls - 1
//line simplify.gw:640
											mems++
											mem[cd].cls = j
//line simplify.gw:641
											if j == 1 {
												mems++
												if p == cd {
													w = mem[q].lit
												} else {
													w = mem[p].lit
												}

//line simplify.gw:526
												kv = w >> 1
												mems++
												if w&1 != 0 {
													if vmem[kv].status == varNorm {
														mems++
														vmem[kv].status = forcedFalse
														vmem[kv].link = toDo
														toDo = kv
//line simplify.gw:531
													} else if vmem[kv].status == forcedTrue {
														goto unsat
													}
												} else {
													if vmem[kv].status == varNorm {
														mems++
														vmem[kv].status = forcedTrue
														vmem[kv].link = toDo
														toDo = kv
//line simplify.gw:537
													} else if vmem[kv].status == forcedFalse {
														goto unsat
													}
												}

//line simplify.gw:649
											}

//line simplify.gw:655
											bits2 = 0
											for mems, t2 = mems+1, mem[cd].right; t2 >= clsHeadTop; mems, t2 = mems+1, mem[t2].right {
												mems += 2
												bits2 |= mem[mem[t2].lit].sig
//line simplify.gw:658
											}
											mems++
											mem[cd].sig = bits2

//line simplify.gw:651

//line simplify.gw:662
											mems++
											if cmem[cd-litHeadTop].link == 0 {
												mems++
												cmem[cd-litHeadTop].link = strengthened
												strengthened = cd
//line simplify.gw:665
											}

//line simplify.gw:652
										}

//line simplify.gw:604
									}
									varsGone++
								}

//line simplify.gw:613
								if mems > par.Timeout {
									err = ErrTimeout
									goto finishUp
								}
								if mems >= nextCheck {
									nextCheck = mems + checkEvery
									if e := ctx.Err(); e != nil {
										err = e
										goto finishUp
									}
								}

//line simplify.gw:928

//line simplify.gw:934
								mems++
								if mem[c].cls != 0 {
									specialcase = 0

//line simplify.gw:805
									mems += 3
									sz, bits, v = mem[c].cls, mem[c].sig, mem[c].left
//line simplify.gw:806
									for mems, vv = mems+1, v; vv >= clsHeadTop; mems, vv = mems+1, mem[vv].left {
										mems++
										u = mem[vv].lit
//line simplify.gw:808
										if specialcase != 0 /*line simplify.gw:1489*/ {
//line simplify.gw:1490
											mems++
											if mem[u^1].cls != round {
												continue
											}
											t2 = mem[c].cls
											if mem[u].cls != round {
												t2--
											}
											mems++
											if cmem[c-litHeadTop].size>>2 != t2 {
												continue
											}
										} /*line simplify.gw:808*/
//line simplify.gw:809
										mems++
										ubits = bits &^ mem[u].sig
//line simplify.gw:810
										for mems, pp = mems+1, mem[u^1].down; pp >= litHeadTop; mems, pp = mems+1, mem[pp].down {
											strTries++
											mems++
											cc = mem[pp].cls
//line simplify.gw:813
											mems++
											if ubits&^mem[cc].sig != 0 {
												continue
											}
											mems++
											if mem[cc].cls < sz {
												continue
											}

//line simplify.gw:829
											mems++
											q, qq = v, mem[cc].left
//line simplify.gw:830
											for {
												mems += 2
												l, ll = mem[q].lit, mem[qq].lit
//line simplify.gw:832
												if l == u {
													l ^= 1
												}

//line simplify.gw:767
												for l < ll {
													mems++
													qq = mem[qq].left
//line simplify.gw:769
													if qq < clsHeadTop {
														ll = 0
													} else {
														mems++
														ll = mem[qq].lit
//line simplify.gw:773
													}
												}

//line simplify.gw:836
												if l > ll {
													break
												}
												mems++
												q = mem[q].left
//line simplify.gw:840
												if q < clsHeadTop {
													l = 0
													break
												}
												mems++
												qq = mem[qq].left
//line simplify.gw:845
												if qq < clsHeadTop {
													ll = 0
													break
												}
											}

//line simplify.gw:822
											if l > ll {
												strFalse++
											} else /*line simplify.gw:856*/ {
//line simplify.gw:857
												ccbits = 0
												strTotal++
												for mems, p = mems+1, mem[cc].right; ; mems, p = mems+1, mem[p].right {
													mems++
													w = mem[p].lit
//line simplify.gw:861
													mems++
													vmem[w>>1].stable = 0
//line simplify.gw:862
													if w == u^1 {
														break
													}
													mems++
													ccbits |= mem[w].sig
//line simplify.gw:866
												}
												mems += 2
												mem[w].lit--
//line simplify.gw:868
												if mem[w].lit == 0 {

//line simplify.gw:550
													kv = w >> 1
													mems++
													if vmem[kv].status == varNorm {
														mems++
														if w&1 != 0 {
															vmem[kv].status = forcedTrue
														} else {
															vmem[kv].status = forcedFalse
														}
														vmem[kv].link = toDo
														toDo = kv
//line simplify.gw:560
													} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
														mems++
														vmem[kv].status = elimQuiet
														vmem[kv].stable = 1
//line simplify.gw:562
													}

//line simplify.gw:870
												}

//line simplify.gw:888
												mems++
												q, w = mem[p].up, mem[p].down
//line simplify.gw:889
												mems += 2
												mem[q].down = w
												mem[w].up = q
//line simplify.gw:890
												mems++
												q, w = mem[p].right, mem[p].left
//line simplify.gw:891
												mems += 2
												mem[q].left = w
												mem[w].right = q
//line simplify.gw:892
												mems++
												mem[p].left = avail
												avail = p

//line simplify.gw:872
												for p = q; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
													mems++
													q = mem[p].lit
//line simplify.gw:874
													mems++
													vmem[q>>1].stable = 0
//line simplify.gw:875
													mems++
													ccbits |= mem[q].sig
//line simplify.gw:876
												}
												mems++
												mem[cc].sig = ccbits
//line simplify.gw:878

//line simplify.gw:899
												mems += 2
												mem[cc].cls--
//line simplify.gw:900
												if mem[cc].cls <= 1 {
													if mem[cc].cls == 0 {
														panic("sat: this can't happen (strengthening)")
													}
													mems += 2
													w = mem[mem[cc].right].lit
//line simplify.gw:905

//line simplify.gw:526
													kv = w >> 1
													mems++
													if w&1 != 0 {
														if vmem[kv].status == varNorm {
															mems++
															vmem[kv].status = forcedFalse
															vmem[kv].link = toDo
															toDo = kv
//line simplify.gw:531
														} else if vmem[kv].status == forcedTrue {
															goto unsat
														}
													} else {
														if vmem[kv].status == varNorm {
															mems++
															vmem[kv].status = forcedTrue
															vmem[kv].link = toDo
															toDo = kv
//line simplify.gw:537
														} else if vmem[kv].status == forcedFalse {
															goto unsat
														}
													}

//line simplify.gw:906
												}

//line simplify.gw:879
												mems++
												if cmem[cc-litHeadTop].link == 0 {
													mems++
													cmem[cc-litHeadTop].link = strengthened
													strengthened = cc
//line simplify.gw:882
												}
											} /*line simplify.gw:824*/
//line simplify.gw:825
										}
									}

//line simplify.gw:938

//line simplify.gw:591
									for toDo != 0 {
										k = toDo
										mems++
										toDo = vmem[k].link
//line simplify.gw:594
										if vmem[k].status != elimQuiet {
											if vmem[k].status == forcedTrue {
												l = k + k
											} else {
												l = k + k + 1
											}
											pre.erp = append(pre.erp, erpCell{Lit(l), erpDef})
											mems++
											vmem[k].stable = 1
//line simplify.gw:602

//line simplify.gw:672
											for mems, ll = mems+1, mem[l].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
												mems++
												cd = mem[ll].cls
//line simplify.gw:674
												for mems, p = mems+1, mem[cd].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
													if p != ll {
														mems++
														w = mem[p].lit
//line simplify.gw:677

//line simplify.gw:693
														mems++
														q, r = mem[p].up, mem[p].down
//line simplify.gw:694
														mems += 2
														mem[q].down = r
														mem[r].up = q
//line simplify.gw:695
														mems++
														vmem[w>>1].stable = 0
//line simplify.gw:696
														mems += 2
														mem[w].lit--
//line simplify.gw:697
														if mem[w].lit == 0 {

//line simplify.gw:550
															kv = w >> 1
															mems++
															if vmem[kv].status == varNorm {
																mems++
																if w&1 != 0 {
																	vmem[kv].status = forcedTrue
																} else {
																	vmem[kv].status = forcedFalse
																}
																vmem[kv].link = toDo
																toDo = kv
//line simplify.gw:560
															} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
																mems++
																vmem[kv].status = elimQuiet
																vmem[kv].stable = 1
//line simplify.gw:562
															}

//line simplify.gw:699
														}

//line simplify.gw:678
													}
												}
												mems++
												mem[mem[cd].right].left = avail
												avail = mem[cd].left
//line simplify.gw:681
												mems++
												mem[cd].cls = 0
												clausesGone++
//line simplify.gw:682
											}

//line simplify.gw:603

//line simplify.gw:634
											for mems, ll = mems+1, mem[l^1].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
												mems++
												cd = mem[ll].cls
//line simplify.gw:636
												mems++
												p, q = mem[ll].left, mem[ll].right
//line simplify.gw:637
												mems += 2
												mem[p].right = q
												mem[q].left = p
//line simplify.gw:638
												mems++
												mem[ll].left = avail
												avail = ll
//line simplify.gw:639
												mems++
												j = mem[cd].cls - 1
//line simplify.gw:640
												mems++
												mem[cd].cls = j
//line simplify.gw:641
												if j == 1 {
													mems++
													if p == cd {
														w = mem[q].lit
													} else {
														w = mem[p].lit
													}

//line simplify.gw:526
													kv = w >> 1
													mems++
													if w&1 != 0 {
														if vmem[kv].status == varNorm {
															mems++
															vmem[kv].status = forcedFalse
															vmem[kv].link = toDo
															toDo = kv
//line simplify.gw:531
														} else if vmem[kv].status == forcedTrue {
															goto unsat
														}
													} else {
														if vmem[kv].status == varNorm {
															mems++
															vmem[kv].status = forcedTrue
															vmem[kv].link = toDo
															toDo = kv
//line simplify.gw:537
														} else if vmem[kv].status == forcedFalse {
															goto unsat
														}
													}

//line simplify.gw:649
												}

//line simplify.gw:655
												bits2 = 0
												for mems, t2 = mems+1, mem[cd].right; t2 >= clsHeadTop; mems, t2 = mems+1, mem[t2].right {
													mems += 2
													bits2 |= mem[mem[t2].lit].sig
//line simplify.gw:658
												}
												mems++
												mem[cd].sig = bits2

//line simplify.gw:651

//line simplify.gw:662
												mems++
												if cmem[cd-litHeadTop].link == 0 {
													mems++
													cmem[cd-litHeadTop].link = strengthened
													strengthened = cd
//line simplify.gw:665
												}

//line simplify.gw:652
											}

//line simplify.gw:604
										}
										varsGone++
									}

//line simplify.gw:613
									if mems > par.Timeout {
										err = ErrTimeout
										goto finishUp
									}
									if mems >= nextCheck {
										nextCheck = mems + checkEvery
										if e := ctx.Err(); e != nil {
											err = e
											goto finishUp
										}
									}

//line simplify.gw:939
									mems++
									mem[c].lit = round
//line simplify.gw:940
									mems++
									cmem[c-litHeadTop].size = 0
//line simplify.gw:941
								}

//line simplify.gw:929
							}
						}
						c = csave

//line simplify.gw:1224
					elimDone:
						mems++
						vmem[x].stable = 1
//line simplify.gw:1226
					}
				}
			}
		}

//line simplify.gw:1389
		if progress == varsGone || varsGone == vars {
			break
		}

//line simplify.gw:1416
		for l = 2; l < litHeadTop; l++ {
			if l&1 == 0 {
				mems++
				if vmem[l>>1].status != varNorm {
					l++
					continue
				}
			}
			mems++
			if mem[l].cls == round /*line simplify.gw:1436*/ {
//line simplify.gw:1437
				for mems, p = mems+1, mem[l].down; p >= litHeadTop; mems, p = mems+1, mem[p].down {
					mems++
					c = mem[p].cls
//line simplify.gw:1439
					mems += 2
					cmem[c-litHeadTop].size += 4
//line simplify.gw:1440
				}
				for mems, p = mems+1, mem[l^1].down; p >= litHeadTop; mems, p = mems+1, mem[p].down {
					mems++
					c = mem[p].cls
//line simplify.gw:1443
					mems += 2
					cmem[c-litHeadTop].size |= 2
//line simplify.gw:1444
				}
			} /*line simplify.gw:1425*/
//line simplify.gw:1426
		}
		for c = litHeadTop; c < clsHeadTop; c++ {
			mems++
			if mem[c].cls != 0 {
				if mem[c].lit < round /*line simplify.gw:1451*/ {
//line simplify.gw:1452
					mems++
					if mem[c].cls == cmem[c-litHeadTop].size>>2 {

//line simplify.gw:733
						mems += 3
						p = mem[c].right
						l = mem[p].lit
						k = mem[l].lit
//line simplify.gw:734
						for mems, p = mems+1, mem[p].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
							mems++
							ll = mem[p].lit
//line simplify.gw:736
							mems++
							if mem[ll].lit < k {
								k, l = mem[ll].lit, ll
							}
						}

//line simplify.gw:711
						mems += 3
						sz, bits, v = mem[c].cls, mem[c].sig, mem[c].left
//line simplify.gw:712
						for mems, pp = mems+1, mem[l].down; pp >= litHeadTop; mems, pp = mems+1, mem[pp].down {
							mems++
							cc = mem[pp].cls
//line simplify.gw:714
							if cc == c {
								continue
							}
							subTries++
							mems++
							if bits&^mem[cc].sig != 0 {
								continue
							}
							mems++
							if mem[cc].cls < sz {
								continue
							}

//line simplify.gw:747
							mems++
							q, qq = v, mem[cc].left
//line simplify.gw:748
							for {
								mems += 2
								l, ll = mem[q].lit, mem[qq].lit
//line simplify.gw:750

//line simplify.gw:767
								for l < ll {
									mems++
									qq = mem[qq].left
//line simplify.gw:769
									if qq < clsHeadTop {
										ll = 0
									} else {
										mems++
										ll = mem[qq].lit
//line simplify.gw:773
									}
								}

//line simplify.gw:751
								if l > ll {
									break
								}
								mems++
								q = mem[q].left
//line simplify.gw:755
								if q < clsHeadTop {
									l = 0
									break
								}
								mems++
								qq = mem[qq].left
//line simplify.gw:760
								if qq < clsHeadTop {
									ll = 0
									break
								}
							}

//line simplify.gw:727
							if l > ll {
								subFalse++
							} else /*line simplify.gw:777*/ {
//line simplify.gw:778
								subTotal++
								for mems, p = mems+1, mem[cc].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
									mems++
									w = mem[p].lit
//line simplify.gw:781

//line simplify.gw:693
									mems++
									q, r = mem[p].up, mem[p].down
//line simplify.gw:694
									mems += 2
									mem[q].down = r
									mem[r].up = q
//line simplify.gw:695
									mems++
									vmem[w>>1].stable = 0
//line simplify.gw:696
									mems += 2
									mem[w].lit--
//line simplify.gw:697
									if mem[w].lit == 0 {

//line simplify.gw:550
										kv = w >> 1
										mems++
										if vmem[kv].status == varNorm {
											mems++
											if w&1 != 0 {
												vmem[kv].status = forcedTrue
											} else {
												vmem[kv].status = forcedFalse
											}
											vmem[kv].link = toDo
											toDo = kv
//line simplify.gw:560
										} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
											mems++
											vmem[kv].status = elimQuiet
											vmem[kv].stable = 1
//line simplify.gw:562
										}

//line simplify.gw:699
									}

//line simplify.gw:782
								}
								mems++
								mem[mem[cc].right].left = avail
								avail = mem[cc].left
//line simplify.gw:784
								mems++
								mem[cc].cls = 0
								clausesGone++
//line simplify.gw:785
							} /*line simplify.gw:729*/
//line simplify.gw:730
						}

//line simplify.gw:1455

//line simplify.gw:918
						csave = c

//line simplify.gw:591
						for toDo != 0 {
							k = toDo
							mems++
							toDo = vmem[k].link
//line simplify.gw:594
							if vmem[k].status != elimQuiet {
								if vmem[k].status == forcedTrue {
									l = k + k
								} else {
									l = k + k + 1
								}
								pre.erp = append(pre.erp, erpCell{Lit(l), erpDef})
								mems++
								vmem[k].stable = 1
//line simplify.gw:602

//line simplify.gw:672
								for mems, ll = mems+1, mem[l].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
									mems++
									cd = mem[ll].cls
//line simplify.gw:674
									for mems, p = mems+1, mem[cd].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
										if p != ll {
											mems++
											w = mem[p].lit
//line simplify.gw:677

//line simplify.gw:693
											mems++
											q, r = mem[p].up, mem[p].down
//line simplify.gw:694
											mems += 2
											mem[q].down = r
											mem[r].up = q
//line simplify.gw:695
											mems++
											vmem[w>>1].stable = 0
//line simplify.gw:696
											mems += 2
											mem[w].lit--
//line simplify.gw:697
											if mem[w].lit == 0 {

//line simplify.gw:550
												kv = w >> 1
												mems++
												if vmem[kv].status == varNorm {
													mems++
													if w&1 != 0 {
														vmem[kv].status = forcedTrue
													} else {
														vmem[kv].status = forcedFalse
													}
													vmem[kv].link = toDo
													toDo = kv
//line simplify.gw:560
												} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
													mems++
													vmem[kv].status = elimQuiet
													vmem[kv].stable = 1
//line simplify.gw:562
												}

//line simplify.gw:699
											}

//line simplify.gw:678
										}
									}
									mems++
									mem[mem[cd].right].left = avail
									avail = mem[cd].left
//line simplify.gw:681
									mems++
									mem[cd].cls = 0
									clausesGone++
//line simplify.gw:682
								}

//line simplify.gw:603

//line simplify.gw:634
								for mems, ll = mems+1, mem[l^1].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
									mems++
									cd = mem[ll].cls
//line simplify.gw:636
									mems++
									p, q = mem[ll].left, mem[ll].right
//line simplify.gw:637
									mems += 2
									mem[p].right = q
									mem[q].left = p
//line simplify.gw:638
									mems++
									mem[ll].left = avail
									avail = ll
//line simplify.gw:639
									mems++
									j = mem[cd].cls - 1
//line simplify.gw:640
									mems++
									mem[cd].cls = j
//line simplify.gw:641
									if j == 1 {
										mems++
										if p == cd {
											w = mem[q].lit
										} else {
											w = mem[p].lit
										}

//line simplify.gw:526
										kv = w >> 1
										mems++
										if w&1 != 0 {
											if vmem[kv].status == varNorm {
												mems++
												vmem[kv].status = forcedFalse
												vmem[kv].link = toDo
												toDo = kv
//line simplify.gw:531
											} else if vmem[kv].status == forcedTrue {
												goto unsat
											}
										} else {
											if vmem[kv].status == varNorm {
												mems++
												vmem[kv].status = forcedTrue
												vmem[kv].link = toDo
												toDo = kv
//line simplify.gw:537
											} else if vmem[kv].status == forcedFalse {
												goto unsat
											}
										}

//line simplify.gw:649
									}

//line simplify.gw:655
									bits2 = 0
									for mems, t2 = mems+1, mem[cd].right; t2 >= clsHeadTop; mems, t2 = mems+1, mem[t2].right {
										mems += 2
										bits2 |= mem[mem[t2].lit].sig
//line simplify.gw:658
									}
									mems++
									mem[cd].sig = bits2

//line simplify.gw:651

//line simplify.gw:662
									mems++
									if cmem[cd-litHeadTop].link == 0 {
										mems++
										cmem[cd-litHeadTop].link = strengthened
										strengthened = cd
//line simplify.gw:665
									}

//line simplify.gw:652
								}

//line simplify.gw:604
							}
							varsGone++
						}

//line simplify.gw:613
						if mems > par.Timeout {
							err = ErrTimeout
							goto finishUp
						}
						if mems >= nextCheck {
							nextCheck = mems + checkEvery
							if e := ctx.Err(); e != nil {
								err = e
								goto finishUp
							}
						}

//line simplify.gw:920
						for strengthened != sentinel {
							c = strengthened
							mems++
							strengthened = cmem[c-litHeadTop].link
//line simplify.gw:923
							mems++
							if mem[c].cls != 0 {
								mems++
								cmem[c-litHeadTop].link = 0
//line simplify.gw:926

//line simplify.gw:733
								mems += 3
								p = mem[c].right
								l = mem[p].lit
								k = mem[l].lit
//line simplify.gw:734
								for mems, p = mems+1, mem[p].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
									mems++
									ll = mem[p].lit
//line simplify.gw:736
									mems++
									if mem[ll].lit < k {
										k, l = mem[ll].lit, ll
									}
								}

//line simplify.gw:711
								mems += 3
								sz, bits, v = mem[c].cls, mem[c].sig, mem[c].left
//line simplify.gw:712
								for mems, pp = mems+1, mem[l].down; pp >= litHeadTop; mems, pp = mems+1, mem[pp].down {
									mems++
									cc = mem[pp].cls
//line simplify.gw:714
									if cc == c {
										continue
									}
									subTries++
									mems++
									if bits&^mem[cc].sig != 0 {
										continue
									}
									mems++
									if mem[cc].cls < sz {
										continue
									}

//line simplify.gw:747
									mems++
									q, qq = v, mem[cc].left
//line simplify.gw:748
									for {
										mems += 2
										l, ll = mem[q].lit, mem[qq].lit
//line simplify.gw:750

//line simplify.gw:767
										for l < ll {
											mems++
											qq = mem[qq].left
//line simplify.gw:769
											if qq < clsHeadTop {
												ll = 0
											} else {
												mems++
												ll = mem[qq].lit
//line simplify.gw:773
											}
										}

//line simplify.gw:751
										if l > ll {
											break
										}
										mems++
										q = mem[q].left
//line simplify.gw:755
										if q < clsHeadTop {
											l = 0
											break
										}
										mems++
										qq = mem[qq].left
//line simplify.gw:760
										if qq < clsHeadTop {
											ll = 0
											break
										}
									}

//line simplify.gw:727
									if l > ll {
										subFalse++
									} else /*line simplify.gw:777*/ {
//line simplify.gw:778
										subTotal++
										for mems, p = mems+1, mem[cc].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
											mems++
											w = mem[p].lit
//line simplify.gw:781

//line simplify.gw:693
											mems++
											q, r = mem[p].up, mem[p].down
//line simplify.gw:694
											mems += 2
											mem[q].down = r
											mem[r].up = q
//line simplify.gw:695
											mems++
											vmem[w>>1].stable = 0
//line simplify.gw:696
											mems += 2
											mem[w].lit--
//line simplify.gw:697
											if mem[w].lit == 0 {

//line simplify.gw:550
												kv = w >> 1
												mems++
												if vmem[kv].status == varNorm {
													mems++
													if w&1 != 0 {
														vmem[kv].status = forcedTrue
													} else {
														vmem[kv].status = forcedFalse
													}
													vmem[kv].link = toDo
													toDo = kv
//line simplify.gw:560
												} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
													mems++
													vmem[kv].status = elimQuiet
													vmem[kv].stable = 1
//line simplify.gw:562
												}

//line simplify.gw:699
											}

//line simplify.gw:782
										}
										mems++
										mem[mem[cc].right].left = avail
										avail = mem[cc].left
//line simplify.gw:784
										mems++
										mem[cc].cls = 0
										clausesGone++
//line simplify.gw:785
									} /*line simplify.gw:729*/
//line simplify.gw:730
								}

//line simplify.gw:927

//line simplify.gw:591
								for toDo != 0 {
									k = toDo
									mems++
									toDo = vmem[k].link
//line simplify.gw:594
									if vmem[k].status != elimQuiet {
										if vmem[k].status == forcedTrue {
											l = k + k
										} else {
											l = k + k + 1
										}
										pre.erp = append(pre.erp, erpCell{Lit(l), erpDef})
										mems++
										vmem[k].stable = 1
//line simplify.gw:602

//line simplify.gw:672
										for mems, ll = mems+1, mem[l].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
											mems++
											cd = mem[ll].cls
//line simplify.gw:674
											for mems, p = mems+1, mem[cd].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
												if p != ll {
													mems++
													w = mem[p].lit
//line simplify.gw:677

//line simplify.gw:693
													mems++
													q, r = mem[p].up, mem[p].down
//line simplify.gw:694
													mems += 2
													mem[q].down = r
													mem[r].up = q
//line simplify.gw:695
													mems++
													vmem[w>>1].stable = 0
//line simplify.gw:696
													mems += 2
													mem[w].lit--
//line simplify.gw:697
													if mem[w].lit == 0 {

//line simplify.gw:550
														kv = w >> 1
														mems++
														if vmem[kv].status == varNorm {
															mems++
															if w&1 != 0 {
																vmem[kv].status = forcedTrue
															} else {
																vmem[kv].status = forcedFalse
															}
															vmem[kv].link = toDo
															toDo = kv
//line simplify.gw:560
														} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
															mems++
															vmem[kv].status = elimQuiet
															vmem[kv].stable = 1
//line simplify.gw:562
														}

//line simplify.gw:699
													}

//line simplify.gw:678
												}
											}
											mems++
											mem[mem[cd].right].left = avail
											avail = mem[cd].left
//line simplify.gw:681
											mems++
											mem[cd].cls = 0
											clausesGone++
//line simplify.gw:682
										}

//line simplify.gw:603

//line simplify.gw:634
										for mems, ll = mems+1, mem[l^1].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
											mems++
											cd = mem[ll].cls
//line simplify.gw:636
											mems++
											p, q = mem[ll].left, mem[ll].right
//line simplify.gw:637
											mems += 2
											mem[p].right = q
											mem[q].left = p
//line simplify.gw:638
											mems++
											mem[ll].left = avail
											avail = ll
//line simplify.gw:639
											mems++
											j = mem[cd].cls - 1
//line simplify.gw:640
											mems++
											mem[cd].cls = j
//line simplify.gw:641
											if j == 1 {
												mems++
												if p == cd {
													w = mem[q].lit
												} else {
													w = mem[p].lit
												}

//line simplify.gw:526
												kv = w >> 1
												mems++
												if w&1 != 0 {
													if vmem[kv].status == varNorm {
														mems++
														vmem[kv].status = forcedFalse
														vmem[kv].link = toDo
														toDo = kv
//line simplify.gw:531
													} else if vmem[kv].status == forcedTrue {
														goto unsat
													}
												} else {
													if vmem[kv].status == varNorm {
														mems++
														vmem[kv].status = forcedTrue
														vmem[kv].link = toDo
														toDo = kv
//line simplify.gw:537
													} else if vmem[kv].status == forcedFalse {
														goto unsat
													}
												}

//line simplify.gw:649
											}

//line simplify.gw:655
											bits2 = 0
											for mems, t2 = mems+1, mem[cd].right; t2 >= clsHeadTop; mems, t2 = mems+1, mem[t2].right {
												mems += 2
												bits2 |= mem[mem[t2].lit].sig
//line simplify.gw:658
											}
											mems++
											mem[cd].sig = bits2

//line simplify.gw:651

//line simplify.gw:662
											mems++
											if cmem[cd-litHeadTop].link == 0 {
												mems++
												cmem[cd-litHeadTop].link = strengthened
												strengthened = cd
//line simplify.gw:665
											}

//line simplify.gw:652
										}

//line simplify.gw:604
									}
									varsGone++
								}

//line simplify.gw:613
								if mems > par.Timeout {
									err = ErrTimeout
									goto finishUp
								}
								if mems >= nextCheck {
									nextCheck = mems + checkEvery
									if e := ctx.Err(); e != nil {
										err = e
										goto finishUp
									}
								}

//line simplify.gw:928

//line simplify.gw:934
								mems++
								if mem[c].cls != 0 {
									specialcase = 0

//line simplify.gw:805
									mems += 3
									sz, bits, v = mem[c].cls, mem[c].sig, mem[c].left
//line simplify.gw:806
									for mems, vv = mems+1, v; vv >= clsHeadTop; mems, vv = mems+1, mem[vv].left {
										mems++
										u = mem[vv].lit
//line simplify.gw:808
										if specialcase != 0 /*line simplify.gw:1489*/ {
//line simplify.gw:1490
											mems++
											if mem[u^1].cls != round {
												continue
											}
											t2 = mem[c].cls
											if mem[u].cls != round {
												t2--
											}
											mems++
											if cmem[c-litHeadTop].size>>2 != t2 {
												continue
											}
										} /*line simplify.gw:808*/
//line simplify.gw:809
										mems++
										ubits = bits &^ mem[u].sig
//line simplify.gw:810
										for mems, pp = mems+1, mem[u^1].down; pp >= litHeadTop; mems, pp = mems+1, mem[pp].down {
											strTries++
											mems++
											cc = mem[pp].cls
//line simplify.gw:813
											mems++
											if ubits&^mem[cc].sig != 0 {
												continue
											}
											mems++
											if mem[cc].cls < sz {
												continue
											}

//line simplify.gw:829
											mems++
											q, qq = v, mem[cc].left
//line simplify.gw:830
											for {
												mems += 2
												l, ll = mem[q].lit, mem[qq].lit
//line simplify.gw:832
												if l == u {
													l ^= 1
												}

//line simplify.gw:767
												for l < ll {
													mems++
													qq = mem[qq].left
//line simplify.gw:769
													if qq < clsHeadTop {
														ll = 0
													} else {
														mems++
														ll = mem[qq].lit
//line simplify.gw:773
													}
												}

//line simplify.gw:836
												if l > ll {
													break
												}
												mems++
												q = mem[q].left
//line simplify.gw:840
												if q < clsHeadTop {
													l = 0
													break
												}
												mems++
												qq = mem[qq].left
//line simplify.gw:845
												if qq < clsHeadTop {
													ll = 0
													break
												}
											}

//line simplify.gw:822
											if l > ll {
												strFalse++
											} else /*line simplify.gw:856*/ {
//line simplify.gw:857
												ccbits = 0
												strTotal++
												for mems, p = mems+1, mem[cc].right; ; mems, p = mems+1, mem[p].right {
													mems++
													w = mem[p].lit
//line simplify.gw:861
													mems++
													vmem[w>>1].stable = 0
//line simplify.gw:862
													if w == u^1 {
														break
													}
													mems++
													ccbits |= mem[w].sig
//line simplify.gw:866
												}
												mems += 2
												mem[w].lit--
//line simplify.gw:868
												if mem[w].lit == 0 {

//line simplify.gw:550
													kv = w >> 1
													mems++
													if vmem[kv].status == varNorm {
														mems++
														if w&1 != 0 {
															vmem[kv].status = forcedTrue
														} else {
															vmem[kv].status = forcedFalse
														}
														vmem[kv].link = toDo
														toDo = kv
//line simplify.gw:560
													} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
														mems++
														vmem[kv].status = elimQuiet
														vmem[kv].stable = 1
//line simplify.gw:562
													}

//line simplify.gw:870
												}

//line simplify.gw:888
												mems++
												q, w = mem[p].up, mem[p].down
//line simplify.gw:889
												mems += 2
												mem[q].down = w
												mem[w].up = q
//line simplify.gw:890
												mems++
												q, w = mem[p].right, mem[p].left
//line simplify.gw:891
												mems += 2
												mem[q].left = w
												mem[w].right = q
//line simplify.gw:892
												mems++
												mem[p].left = avail
												avail = p

//line simplify.gw:872
												for p = q; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
													mems++
													q = mem[p].lit
//line simplify.gw:874
													mems++
													vmem[q>>1].stable = 0
//line simplify.gw:875
													mems++
													ccbits |= mem[q].sig
//line simplify.gw:876
												}
												mems++
												mem[cc].sig = ccbits
//line simplify.gw:878

//line simplify.gw:899
												mems += 2
												mem[cc].cls--
//line simplify.gw:900
												if mem[cc].cls <= 1 {
													if mem[cc].cls == 0 {
														panic("sat: this can't happen (strengthening)")
													}
													mems += 2
													w = mem[mem[cc].right].lit
//line simplify.gw:905

//line simplify.gw:526
													kv = w >> 1
													mems++
													if w&1 != 0 {
														if vmem[kv].status == varNorm {
															mems++
															vmem[kv].status = forcedFalse
															vmem[kv].link = toDo
															toDo = kv
//line simplify.gw:531
														} else if vmem[kv].status == forcedTrue {
															goto unsat
														}
													} else {
														if vmem[kv].status == varNorm {
															mems++
															vmem[kv].status = forcedTrue
															vmem[kv].link = toDo
															toDo = kv
//line simplify.gw:537
														} else if vmem[kv].status == forcedFalse {
															goto unsat
														}
													}

//line simplify.gw:906
												}

//line simplify.gw:879
												mems++
												if cmem[cc-litHeadTop].link == 0 {
													mems++
													cmem[cc-litHeadTop].link = strengthened
													strengthened = cc
//line simplify.gw:882
												}
											} /*line simplify.gw:824*/
//line simplify.gw:825
										}
									}

//line simplify.gw:938

//line simplify.gw:591
									for toDo != 0 {
										k = toDo
										mems++
										toDo = vmem[k].link
//line simplify.gw:594
										if vmem[k].status != elimQuiet {
											if vmem[k].status == forcedTrue {
												l = k + k
											} else {
												l = k + k + 1
											}
											pre.erp = append(pre.erp, erpCell{Lit(l), erpDef})
											mems++
											vmem[k].stable = 1
//line simplify.gw:602

//line simplify.gw:672
											for mems, ll = mems+1, mem[l].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
												mems++
												cd = mem[ll].cls
//line simplify.gw:674
												for mems, p = mems+1, mem[cd].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
													if p != ll {
														mems++
														w = mem[p].lit
//line simplify.gw:677

//line simplify.gw:693
														mems++
														q, r = mem[p].up, mem[p].down
//line simplify.gw:694
														mems += 2
														mem[q].down = r
														mem[r].up = q
//line simplify.gw:695
														mems++
														vmem[w>>1].stable = 0
//line simplify.gw:696
														mems += 2
														mem[w].lit--
//line simplify.gw:697
														if mem[w].lit == 0 {

//line simplify.gw:550
															kv = w >> 1
															mems++
															if vmem[kv].status == varNorm {
																mems++
																if w&1 != 0 {
																	vmem[kv].status = forcedTrue
																} else {
																	vmem[kv].status = forcedFalse
																}
																vmem[kv].link = toDo
																toDo = kv
//line simplify.gw:560
															} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
																mems++
																vmem[kv].status = elimQuiet
																vmem[kv].stable = 1
//line simplify.gw:562
															}

//line simplify.gw:699
														}

//line simplify.gw:678
													}
												}
												mems++
												mem[mem[cd].right].left = avail
												avail = mem[cd].left
//line simplify.gw:681
												mems++
												mem[cd].cls = 0
												clausesGone++
//line simplify.gw:682
											}

//line simplify.gw:603

//line simplify.gw:634
											for mems, ll = mems+1, mem[l^1].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
												mems++
												cd = mem[ll].cls
//line simplify.gw:636
												mems++
												p, q = mem[ll].left, mem[ll].right
//line simplify.gw:637
												mems += 2
												mem[p].right = q
												mem[q].left = p
//line simplify.gw:638
												mems++
												mem[ll].left = avail
												avail = ll
//line simplify.gw:639
												mems++
												j = mem[cd].cls - 1
//line simplify.gw:640
												mems++
												mem[cd].cls = j
//line simplify.gw:641
												if j == 1 {
													mems++
													if p == cd {
														w = mem[q].lit
													} else {
														w = mem[p].lit
													}

//line simplify.gw:526
													kv = w >> 1
													mems++
													if w&1 != 0 {
														if vmem[kv].status == varNorm {
															mems++
															vmem[kv].status = forcedFalse
															vmem[kv].link = toDo
															toDo = kv
//line simplify.gw:531
														} else if vmem[kv].status == forcedTrue {
															goto unsat
														}
													} else {
														if vmem[kv].status == varNorm {
															mems++
															vmem[kv].status = forcedTrue
															vmem[kv].link = toDo
															toDo = kv
//line simplify.gw:537
														} else if vmem[kv].status == forcedFalse {
															goto unsat
														}
													}

//line simplify.gw:649
												}

//line simplify.gw:655
												bits2 = 0
												for mems, t2 = mems+1, mem[cd].right; t2 >= clsHeadTop; mems, t2 = mems+1, mem[t2].right {
													mems += 2
													bits2 |= mem[mem[t2].lit].sig
//line simplify.gw:658
												}
												mems++
												mem[cd].sig = bits2

//line simplify.gw:651

//line simplify.gw:662
												mems++
												if cmem[cd-litHeadTop].link == 0 {
													mems++
													cmem[cd-litHeadTop].link = strengthened
													strengthened = cd
//line simplify.gw:665
												}

//line simplify.gw:652
											}

//line simplify.gw:604
										}
										varsGone++
									}

//line simplify.gw:613
									if mems > par.Timeout {
										err = ErrTimeout
										goto finishUp
									}
									if mems >= nextCheck {
										nextCheck = mems + checkEvery
										if e := ctx.Err(); e != nil {
											err = e
											goto finishUp
										}
									}

//line simplify.gw:939
									mems++
									mem[c].lit = round
//line simplify.gw:940
									mems++
									cmem[c-litHeadTop].size = 0
//line simplify.gw:941
								}

//line simplify.gw:929
							}
						}
						c = csave

//line simplify.gw:1456
					} else if cmem[c-litHeadTop].size&1 != 0 {
						panic("sat: this can't happen (new clause not all new)")
					}
					if cmem[c-litHeadTop].size&3 != 0 /*line simplify.gw:1470*/ {
//line simplify.gw:1471
						switch {
						case cmem[c-litHeadTop].size&1 != 0:
							specialcase = 0
						case cmem[c-litHeadTop].size>>2 < mem[c].cls-1:
							specialcase = -1
						default:
							specialcase = 1
						}
						if specialcase >= 0 {

//line simplify.gw:805
							mems += 3
							sz, bits, v = mem[c].cls, mem[c].sig, mem[c].left
//line simplify.gw:806
							for mems, vv = mems+1, v; vv >= clsHeadTop; mems, vv = mems+1, mem[vv].left {
								mems++
								u = mem[vv].lit
//line simplify.gw:808
								if specialcase != 0 /*line simplify.gw:1489*/ {
//line simplify.gw:1490
									mems++
									if mem[u^1].cls != round {
										continue
									}
									t2 = mem[c].cls
									if mem[u].cls != round {
										t2--
									}
									mems++
									if cmem[c-litHeadTop].size>>2 != t2 {
										continue
									}
								} /*line simplify.gw:808*/
//line simplify.gw:809
								mems++
								ubits = bits &^ mem[u].sig
//line simplify.gw:810
								for mems, pp = mems+1, mem[u^1].down; pp >= litHeadTop; mems, pp = mems+1, mem[pp].down {
									strTries++
									mems++
									cc = mem[pp].cls
//line simplify.gw:813
									mems++
									if ubits&^mem[cc].sig != 0 {
										continue
									}
									mems++
									if mem[cc].cls < sz {
										continue
									}

//line simplify.gw:829
									mems++
									q, qq = v, mem[cc].left
//line simplify.gw:830
									for {
										mems += 2
										l, ll = mem[q].lit, mem[qq].lit
//line simplify.gw:832
										if l == u {
											l ^= 1
										}

//line simplify.gw:767
										for l < ll {
											mems++
											qq = mem[qq].left
//line simplify.gw:769
											if qq < clsHeadTop {
												ll = 0
											} else {
												mems++
												ll = mem[qq].lit
//line simplify.gw:773
											}
										}

//line simplify.gw:836
										if l > ll {
											break
										}
										mems++
										q = mem[q].left
//line simplify.gw:840
										if q < clsHeadTop {
											l = 0
											break
										}
										mems++
										qq = mem[qq].left
//line simplify.gw:845
										if qq < clsHeadTop {
											ll = 0
											break
										}
									}

//line simplify.gw:822
									if l > ll {
										strFalse++
									} else /*line simplify.gw:856*/ {
//line simplify.gw:857
										ccbits = 0
										strTotal++
										for mems, p = mems+1, mem[cc].right; ; mems, p = mems+1, mem[p].right {
											mems++
											w = mem[p].lit
//line simplify.gw:861
											mems++
											vmem[w>>1].stable = 0
//line simplify.gw:862
											if w == u^1 {
												break
											}
											mems++
											ccbits |= mem[w].sig
//line simplify.gw:866
										}
										mems += 2
										mem[w].lit--
//line simplify.gw:868
										if mem[w].lit == 0 {

//line simplify.gw:550
											kv = w >> 1
											mems++
											if vmem[kv].status == varNorm {
												mems++
												if w&1 != 0 {
													vmem[kv].status = forcedTrue
												} else {
													vmem[kv].status = forcedFalse
												}
												vmem[kv].link = toDo
												toDo = kv
//line simplify.gw:560
											} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
												mems++
												vmem[kv].status = elimQuiet
												vmem[kv].stable = 1
//line simplify.gw:562
											}

//line simplify.gw:870
										}

//line simplify.gw:888
										mems++
										q, w = mem[p].up, mem[p].down
//line simplify.gw:889
										mems += 2
										mem[q].down = w
										mem[w].up = q
//line simplify.gw:890
										mems++
										q, w = mem[p].right, mem[p].left
//line simplify.gw:891
										mems += 2
										mem[q].left = w
										mem[w].right = q
//line simplify.gw:892
										mems++
										mem[p].left = avail
										avail = p

//line simplify.gw:872
										for p = q; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
											mems++
											q = mem[p].lit
//line simplify.gw:874
											mems++
											vmem[q>>1].stable = 0
//line simplify.gw:875
											mems++
											ccbits |= mem[q].sig
//line simplify.gw:876
										}
										mems++
										mem[cc].sig = ccbits
//line simplify.gw:878

//line simplify.gw:899
										mems += 2
										mem[cc].cls--
//line simplify.gw:900
										if mem[cc].cls <= 1 {
											if mem[cc].cls == 0 {
												panic("sat: this can't happen (strengthening)")
											}
											mems += 2
											w = mem[mem[cc].right].lit
//line simplify.gw:905

//line simplify.gw:526
											kv = w >> 1
											mems++
											if w&1 != 0 {
												if vmem[kv].status == varNorm {
													mems++
													vmem[kv].status = forcedFalse
													vmem[kv].link = toDo
													toDo = kv
//line simplify.gw:531
												} else if vmem[kv].status == forcedTrue {
													goto unsat
												}
											} else {
												if vmem[kv].status == varNorm {
													mems++
													vmem[kv].status = forcedTrue
													vmem[kv].link = toDo
													toDo = kv
//line simplify.gw:537
												} else if vmem[kv].status == forcedFalse {
													goto unsat
												}
											}

//line simplify.gw:906
										}

//line simplify.gw:879
										mems++
										if cmem[cc-litHeadTop].link == 0 {
											mems++
											cmem[cc-litHeadTop].link = strengthened
											strengthened = cc
//line simplify.gw:882
										}
									} /*line simplify.gw:824*/
//line simplify.gw:825
								}
							}

//line simplify.gw:1481

//line simplify.gw:918
							csave = c

//line simplify.gw:591
							for toDo != 0 {
								k = toDo
								mems++
								toDo = vmem[k].link
//line simplify.gw:594
								if vmem[k].status != elimQuiet {
									if vmem[k].status == forcedTrue {
										l = k + k
									} else {
										l = k + k + 1
									}
									pre.erp = append(pre.erp, erpCell{Lit(l), erpDef})
									mems++
									vmem[k].stable = 1
//line simplify.gw:602

//line simplify.gw:672
									for mems, ll = mems+1, mem[l].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
										mems++
										cd = mem[ll].cls
//line simplify.gw:674
										for mems, p = mems+1, mem[cd].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
											if p != ll {
												mems++
												w = mem[p].lit
//line simplify.gw:677

//line simplify.gw:693
												mems++
												q, r = mem[p].up, mem[p].down
//line simplify.gw:694
												mems += 2
												mem[q].down = r
												mem[r].up = q
//line simplify.gw:695
												mems++
												vmem[w>>1].stable = 0
//line simplify.gw:696
												mems += 2
												mem[w].lit--
//line simplify.gw:697
												if mem[w].lit == 0 {

//line simplify.gw:550
													kv = w >> 1
													mems++
													if vmem[kv].status == varNorm {
														mems++
														if w&1 != 0 {
															vmem[kv].status = forcedTrue
														} else {
															vmem[kv].status = forcedFalse
														}
														vmem[kv].link = toDo
														toDo = kv
//line simplify.gw:560
													} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
														mems++
														vmem[kv].status = elimQuiet
														vmem[kv].stable = 1
//line simplify.gw:562
													}

//line simplify.gw:699
												}

//line simplify.gw:678
											}
										}
										mems++
										mem[mem[cd].right].left = avail
										avail = mem[cd].left
//line simplify.gw:681
										mems++
										mem[cd].cls = 0
										clausesGone++
//line simplify.gw:682
									}

//line simplify.gw:603

//line simplify.gw:634
									for mems, ll = mems+1, mem[l^1].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
										mems++
										cd = mem[ll].cls
//line simplify.gw:636
										mems++
										p, q = mem[ll].left, mem[ll].right
//line simplify.gw:637
										mems += 2
										mem[p].right = q
										mem[q].left = p
//line simplify.gw:638
										mems++
										mem[ll].left = avail
										avail = ll
//line simplify.gw:639
										mems++
										j = mem[cd].cls - 1
//line simplify.gw:640
										mems++
										mem[cd].cls = j
//line simplify.gw:641
										if j == 1 {
											mems++
											if p == cd {
												w = mem[q].lit
											} else {
												w = mem[p].lit
											}

//line simplify.gw:526
											kv = w >> 1
											mems++
											if w&1 != 0 {
												if vmem[kv].status == varNorm {
													mems++
													vmem[kv].status = forcedFalse
													vmem[kv].link = toDo
													toDo = kv
//line simplify.gw:531
												} else if vmem[kv].status == forcedTrue {
													goto unsat
												}
											} else {
												if vmem[kv].status == varNorm {
													mems++
													vmem[kv].status = forcedTrue
													vmem[kv].link = toDo
													toDo = kv
//line simplify.gw:537
												} else if vmem[kv].status == forcedFalse {
													goto unsat
												}
											}

//line simplify.gw:649
										}

//line simplify.gw:655
										bits2 = 0
										for mems, t2 = mems+1, mem[cd].right; t2 >= clsHeadTop; mems, t2 = mems+1, mem[t2].right {
											mems += 2
											bits2 |= mem[mem[t2].lit].sig
//line simplify.gw:658
										}
										mems++
										mem[cd].sig = bits2

//line simplify.gw:651

//line simplify.gw:662
										mems++
										if cmem[cd-litHeadTop].link == 0 {
											mems++
											cmem[cd-litHeadTop].link = strengthened
											strengthened = cd
//line simplify.gw:665
										}

//line simplify.gw:652
									}

//line simplify.gw:604
								}
								varsGone++
							}

//line simplify.gw:613
							if mems > par.Timeout {
								err = ErrTimeout
								goto finishUp
							}
							if mems >= nextCheck {
								nextCheck = mems + checkEvery
								if e := ctx.Err(); e != nil {
									err = e
									goto finishUp
								}
							}

//line simplify.gw:920
							for strengthened != sentinel {
								c = strengthened
								mems++
								strengthened = cmem[c-litHeadTop].link
//line simplify.gw:923
								mems++
								if mem[c].cls != 0 {
									mems++
									cmem[c-litHeadTop].link = 0
//line simplify.gw:926

//line simplify.gw:733
									mems += 3
									p = mem[c].right
									l = mem[p].lit
									k = mem[l].lit
//line simplify.gw:734
									for mems, p = mems+1, mem[p].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
										mems++
										ll = mem[p].lit
//line simplify.gw:736
										mems++
										if mem[ll].lit < k {
											k, l = mem[ll].lit, ll
										}
									}

//line simplify.gw:711
									mems += 3
									sz, bits, v = mem[c].cls, mem[c].sig, mem[c].left
//line simplify.gw:712
									for mems, pp = mems+1, mem[l].down; pp >= litHeadTop; mems, pp = mems+1, mem[pp].down {
										mems++
										cc = mem[pp].cls
//line simplify.gw:714
										if cc == c {
											continue
										}
										subTries++
										mems++
										if bits&^mem[cc].sig != 0 {
											continue
										}
										mems++
										if mem[cc].cls < sz {
											continue
										}

//line simplify.gw:747
										mems++
										q, qq = v, mem[cc].left
//line simplify.gw:748
										for {
											mems += 2
											l, ll = mem[q].lit, mem[qq].lit
//line simplify.gw:750

//line simplify.gw:767
											for l < ll {
												mems++
												qq = mem[qq].left
//line simplify.gw:769
												if qq < clsHeadTop {
													ll = 0
												} else {
													mems++
													ll = mem[qq].lit
//line simplify.gw:773
												}
											}

//line simplify.gw:751
											if l > ll {
												break
											}
											mems++
											q = mem[q].left
//line simplify.gw:755
											if q < clsHeadTop {
												l = 0
												break
											}
											mems++
											qq = mem[qq].left
//line simplify.gw:760
											if qq < clsHeadTop {
												ll = 0
												break
											}
										}

//line simplify.gw:727
										if l > ll {
											subFalse++
										} else /*line simplify.gw:777*/ {
//line simplify.gw:778
											subTotal++
											for mems, p = mems+1, mem[cc].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
												mems++
												w = mem[p].lit
//line simplify.gw:781

//line simplify.gw:693
												mems++
												q, r = mem[p].up, mem[p].down
//line simplify.gw:694
												mems += 2
												mem[q].down = r
												mem[r].up = q
//line simplify.gw:695
												mems++
												vmem[w>>1].stable = 0
//line simplify.gw:696
												mems += 2
												mem[w].lit--
//line simplify.gw:697
												if mem[w].lit == 0 {

//line simplify.gw:550
													kv = w >> 1
													mems++
													if vmem[kv].status == varNorm {
														mems++
														if w&1 != 0 {
															vmem[kv].status = forcedTrue
														} else {
															vmem[kv].status = forcedFalse
														}
														vmem[kv].link = toDo
														toDo = kv
//line simplify.gw:560
													} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
														mems++
														vmem[kv].status = elimQuiet
														vmem[kv].stable = 1
//line simplify.gw:562
													}

//line simplify.gw:699
												}

//line simplify.gw:782
											}
											mems++
											mem[mem[cc].right].left = avail
											avail = mem[cc].left
//line simplify.gw:784
											mems++
											mem[cc].cls = 0
											clausesGone++
//line simplify.gw:785
										} /*line simplify.gw:729*/
//line simplify.gw:730
									}

//line simplify.gw:927

//line simplify.gw:591
									for toDo != 0 {
										k = toDo
										mems++
										toDo = vmem[k].link
//line simplify.gw:594
										if vmem[k].status != elimQuiet {
											if vmem[k].status == forcedTrue {
												l = k + k
											} else {
												l = k + k + 1
											}
											pre.erp = append(pre.erp, erpCell{Lit(l), erpDef})
											mems++
											vmem[k].stable = 1
//line simplify.gw:602

//line simplify.gw:672
											for mems, ll = mems+1, mem[l].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
												mems++
												cd = mem[ll].cls
//line simplify.gw:674
												for mems, p = mems+1, mem[cd].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
													if p != ll {
														mems++
														w = mem[p].lit
//line simplify.gw:677

//line simplify.gw:693
														mems++
														q, r = mem[p].up, mem[p].down
//line simplify.gw:694
														mems += 2
														mem[q].down = r
														mem[r].up = q
//line simplify.gw:695
														mems++
														vmem[w>>1].stable = 0
//line simplify.gw:696
														mems += 2
														mem[w].lit--
//line simplify.gw:697
														if mem[w].lit == 0 {

//line simplify.gw:550
															kv = w >> 1
															mems++
															if vmem[kv].status == varNorm {
																mems++
																if w&1 != 0 {
																	vmem[kv].status = forcedTrue
																} else {
																	vmem[kv].status = forcedFalse
																}
																vmem[kv].link = toDo
																toDo = kv
//line simplify.gw:560
															} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
																mems++
																vmem[kv].status = elimQuiet
																vmem[kv].stable = 1
//line simplify.gw:562
															}

//line simplify.gw:699
														}

//line simplify.gw:678
													}
												}
												mems++
												mem[mem[cd].right].left = avail
												avail = mem[cd].left
//line simplify.gw:681
												mems++
												mem[cd].cls = 0
												clausesGone++
//line simplify.gw:682
											}

//line simplify.gw:603

//line simplify.gw:634
											for mems, ll = mems+1, mem[l^1].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
												mems++
												cd = mem[ll].cls
//line simplify.gw:636
												mems++
												p, q = mem[ll].left, mem[ll].right
//line simplify.gw:637
												mems += 2
												mem[p].right = q
												mem[q].left = p
//line simplify.gw:638
												mems++
												mem[ll].left = avail
												avail = ll
//line simplify.gw:639
												mems++
												j = mem[cd].cls - 1
//line simplify.gw:640
												mems++
												mem[cd].cls = j
//line simplify.gw:641
												if j == 1 {
													mems++
													if p == cd {
														w = mem[q].lit
													} else {
														w = mem[p].lit
													}

//line simplify.gw:526
													kv = w >> 1
													mems++
													if w&1 != 0 {
														if vmem[kv].status == varNorm {
															mems++
															vmem[kv].status = forcedFalse
															vmem[kv].link = toDo
															toDo = kv
//line simplify.gw:531
														} else if vmem[kv].status == forcedTrue {
															goto unsat
														}
													} else {
														if vmem[kv].status == varNorm {
															mems++
															vmem[kv].status = forcedTrue
															vmem[kv].link = toDo
															toDo = kv
//line simplify.gw:537
														} else if vmem[kv].status == forcedFalse {
															goto unsat
														}
													}

//line simplify.gw:649
												}

//line simplify.gw:655
												bits2 = 0
												for mems, t2 = mems+1, mem[cd].right; t2 >= clsHeadTop; mems, t2 = mems+1, mem[t2].right {
													mems += 2
													bits2 |= mem[mem[t2].lit].sig
//line simplify.gw:658
												}
												mems++
												mem[cd].sig = bits2

//line simplify.gw:651

//line simplify.gw:662
												mems++
												if cmem[cd-litHeadTop].link == 0 {
													mems++
													cmem[cd-litHeadTop].link = strengthened
													strengthened = cd
//line simplify.gw:665
												}

//line simplify.gw:652
											}

//line simplify.gw:604
										}
										varsGone++
									}

//line simplify.gw:613
									if mems > par.Timeout {
										err = ErrTimeout
										goto finishUp
									}
									if mems >= nextCheck {
										nextCheck = mems + checkEvery
										if e := ctx.Err(); e != nil {
											err = e
											goto finishUp
										}
									}

//line simplify.gw:928

//line simplify.gw:934
									mems++
									if mem[c].cls != 0 {
										specialcase = 0

//line simplify.gw:805
										mems += 3
										sz, bits, v = mem[c].cls, mem[c].sig, mem[c].left
//line simplify.gw:806
										for mems, vv = mems+1, v; vv >= clsHeadTop; mems, vv = mems+1, mem[vv].left {
											mems++
											u = mem[vv].lit
//line simplify.gw:808
											if specialcase != 0 /*line simplify.gw:1489*/ {
//line simplify.gw:1490
												mems++
												if mem[u^1].cls != round {
													continue
												}
												t2 = mem[c].cls
												if mem[u].cls != round {
													t2--
												}
												mems++
												if cmem[c-litHeadTop].size>>2 != t2 {
													continue
												}
											} /*line simplify.gw:808*/
//line simplify.gw:809
											mems++
											ubits = bits &^ mem[u].sig
//line simplify.gw:810
											for mems, pp = mems+1, mem[u^1].down; pp >= litHeadTop; mems, pp = mems+1, mem[pp].down {
												strTries++
												mems++
												cc = mem[pp].cls
//line simplify.gw:813
												mems++
												if ubits&^mem[cc].sig != 0 {
													continue
												}
												mems++
												if mem[cc].cls < sz {
													continue
												}

//line simplify.gw:829
												mems++
												q, qq = v, mem[cc].left
//line simplify.gw:830
												for {
													mems += 2
													l, ll = mem[q].lit, mem[qq].lit
//line simplify.gw:832
													if l == u {
														l ^= 1
													}

//line simplify.gw:767
													for l < ll {
														mems++
														qq = mem[qq].left
//line simplify.gw:769
														if qq < clsHeadTop {
															ll = 0
														} else {
															mems++
															ll = mem[qq].lit
//line simplify.gw:773
														}
													}

//line simplify.gw:836
													if l > ll {
														break
													}
													mems++
													q = mem[q].left
//line simplify.gw:840
													if q < clsHeadTop {
														l = 0
														break
													}
													mems++
													qq = mem[qq].left
//line simplify.gw:845
													if qq < clsHeadTop {
														ll = 0
														break
													}
												}

//line simplify.gw:822
												if l > ll {
													strFalse++
												} else /*line simplify.gw:856*/ {
//line simplify.gw:857
													ccbits = 0
													strTotal++
													for mems, p = mems+1, mem[cc].right; ; mems, p = mems+1, mem[p].right {
														mems++
														w = mem[p].lit
//line simplify.gw:861
														mems++
														vmem[w>>1].stable = 0
//line simplify.gw:862
														if w == u^1 {
															break
														}
														mems++
														ccbits |= mem[w].sig
//line simplify.gw:866
													}
													mems += 2
													mem[w].lit--
//line simplify.gw:868
													if mem[w].lit == 0 {

//line simplify.gw:550
														kv = w >> 1
														mems++
														if vmem[kv].status == varNorm {
															mems++
															if w&1 != 0 {
																vmem[kv].status = forcedTrue
															} else {
																vmem[kv].status = forcedFalse
															}
															vmem[kv].link = toDo
															toDo = kv
//line simplify.gw:560
														} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
															mems++
															vmem[kv].status = elimQuiet
															vmem[kv].stable = 1
//line simplify.gw:562
														}

//line simplify.gw:870
													}

//line simplify.gw:888
													mems++
													q, w = mem[p].up, mem[p].down
//line simplify.gw:889
													mems += 2
													mem[q].down = w
													mem[w].up = q
//line simplify.gw:890
													mems++
													q, w = mem[p].right, mem[p].left
//line simplify.gw:891
													mems += 2
													mem[q].left = w
													mem[w].right = q
//line simplify.gw:892
													mems++
													mem[p].left = avail
													avail = p

//line simplify.gw:872
													for p = q; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
														mems++
														q = mem[p].lit
//line simplify.gw:874
														mems++
														vmem[q>>1].stable = 0
//line simplify.gw:875
														mems++
														ccbits |= mem[q].sig
//line simplify.gw:876
													}
													mems++
													mem[cc].sig = ccbits
//line simplify.gw:878

//line simplify.gw:899
													mems += 2
													mem[cc].cls--
//line simplify.gw:900
													if mem[cc].cls <= 1 {
														if mem[cc].cls == 0 {
															panic("sat: this can't happen (strengthening)")
														}
														mems += 2
														w = mem[mem[cc].right].lit
//line simplify.gw:905

//line simplify.gw:526
														kv = w >> 1
														mems++
														if w&1 != 0 {
															if vmem[kv].status == varNorm {
																mems++
																vmem[kv].status = forcedFalse
																vmem[kv].link = toDo
																toDo = kv
//line simplify.gw:531
															} else if vmem[kv].status == forcedTrue {
																goto unsat
															}
														} else {
															if vmem[kv].status == varNorm {
																mems++
																vmem[kv].status = forcedTrue
																vmem[kv].link = toDo
																toDo = kv
//line simplify.gw:537
															} else if vmem[kv].status == forcedFalse {
																goto unsat
															}
														}

//line simplify.gw:906
													}

//line simplify.gw:879
													mems++
													if cmem[cc-litHeadTop].link == 0 {
														mems++
														cmem[cc-litHeadTop].link = strengthened
														strengthened = cc
//line simplify.gw:882
													}
												} /*line simplify.gw:824*/
//line simplify.gw:825
											}
										}

//line simplify.gw:938

//line simplify.gw:591
										for toDo != 0 {
											k = toDo
											mems++
											toDo = vmem[k].link
//line simplify.gw:594
											if vmem[k].status != elimQuiet {
												if vmem[k].status == forcedTrue {
													l = k + k
												} else {
													l = k + k + 1
												}
												pre.erp = append(pre.erp, erpCell{Lit(l), erpDef})
												mems++
												vmem[k].stable = 1
//line simplify.gw:602

//line simplify.gw:672
												for mems, ll = mems+1, mem[l].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
													mems++
													cd = mem[ll].cls
//line simplify.gw:674
													for mems, p = mems+1, mem[cd].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
														if p != ll {
															mems++
															w = mem[p].lit
//line simplify.gw:677

//line simplify.gw:693
															mems++
															q, r = mem[p].up, mem[p].down
//line simplify.gw:694
															mems += 2
															mem[q].down = r
															mem[r].up = q
//line simplify.gw:695
															mems++
															vmem[w>>1].stable = 0
//line simplify.gw:696
															mems += 2
															mem[w].lit--
//line simplify.gw:697
															if mem[w].lit == 0 {

//line simplify.gw:550
																kv = w >> 1
																mems++
																if vmem[kv].status == varNorm {
																	mems++
																	if w&1 != 0 {
																		vmem[kv].status = forcedTrue
																	} else {
																		vmem[kv].status = forcedFalse
																	}
																	vmem[kv].link = toDo
																	toDo = kv
//line simplify.gw:560
																} else if w&1 != 0 && vmem[kv].status == forcedFalse || w&1 == 0 && vmem[kv].status == forcedTrue {
																	mems++
																	vmem[kv].status = elimQuiet
																	vmem[kv].stable = 1
//line simplify.gw:562
																}

//line simplify.gw:699
															}

//line simplify.gw:678
														}
													}
													mems++
													mem[mem[cd].right].left = avail
													avail = mem[cd].left
//line simplify.gw:681
													mems++
													mem[cd].cls = 0
													clausesGone++
//line simplify.gw:682
												}

//line simplify.gw:603

//line simplify.gw:634
												for mems, ll = mems+1, mem[l^1].down; ll >= litHeadTop; mems, ll = mems+1, mem[ll].down {
													mems++
													cd = mem[ll].cls
//line simplify.gw:636
													mems++
													p, q = mem[ll].left, mem[ll].right
//line simplify.gw:637
													mems += 2
													mem[p].right = q
													mem[q].left = p
//line simplify.gw:638
													mems++
													mem[ll].left = avail
													avail = ll
//line simplify.gw:639
													mems++
													j = mem[cd].cls - 1
//line simplify.gw:640
													mems++
													mem[cd].cls = j
//line simplify.gw:641
													if j == 1 {
														mems++
														if p == cd {
															w = mem[q].lit
														} else {
															w = mem[p].lit
														}

//line simplify.gw:526
														kv = w >> 1
														mems++
														if w&1 != 0 {
															if vmem[kv].status == varNorm {
																mems++
																vmem[kv].status = forcedFalse
																vmem[kv].link = toDo
																toDo = kv
//line simplify.gw:531
															} else if vmem[kv].status == forcedTrue {
																goto unsat
															}
														} else {
															if vmem[kv].status == varNorm {
																mems++
																vmem[kv].status = forcedTrue
																vmem[kv].link = toDo
																toDo = kv
//line simplify.gw:537
															} else if vmem[kv].status == forcedFalse {
																goto unsat
															}
														}

//line simplify.gw:649
													}

//line simplify.gw:655
													bits2 = 0
													for mems, t2 = mems+1, mem[cd].right; t2 >= clsHeadTop; mems, t2 = mems+1, mem[t2].right {
														mems += 2
														bits2 |= mem[mem[t2].lit].sig
//line simplify.gw:658
													}
													mems++
													mem[cd].sig = bits2

//line simplify.gw:651

//line simplify.gw:662
													mems++
													if cmem[cd-litHeadTop].link == 0 {
														mems++
														cmem[cd-litHeadTop].link = strengthened
														strengthened = cd
//line simplify.gw:665
													}

//line simplify.gw:652
												}

//line simplify.gw:604
											}
											varsGone++
										}

//line simplify.gw:613
										if mems > par.Timeout {
											err = ErrTimeout
											goto finishUp
										}
										if mems >= nextCheck {
											nextCheck = mems + checkEvery
											if e := ctx.Err(); e != nil {
												err = e
												goto finishUp
											}
										}

//line simplify.gw:939
										mems++
										mem[c].lit = round
//line simplify.gw:940
										mems++
										cmem[c-litHeadTop].size = 0
//line simplify.gw:941
									}

//line simplify.gw:929
								}
							}
							c = csave

//line simplify.gw:1482
						}
					} /*line simplify.gw:1459*/
//line simplify.gw:1460
				} /*line simplify.gw:1430*/
//line simplify.gw:1431
				mems++
				cmem[c-litHeadTop].size = 0
//line simplify.gw:1432
			}
		}

//line simplify.gw:1393
	}
	round = min(round, uint32(par.MaxRounds))

//line simplify.gw:255
finishUp:

//line simplify.gw:1508
	for c = litHeadTop; c < clsHeadTop; c++ {
		mems++
		if mem[c].cls != 0 {
			first := firstLit
			for mems, p = mems+1, mem[c].right; p >= clsHeadTop; mems, p = mems+1, mem[p].right {
				mems++
				pre.cells = append(pre.cells, Lit(mem[p].lit)|first)
//line simplify.gw:1514
				first = 0
			}
		}
	}
	switch {
	case varsGone == vars:
		if clausesGone != clauses {
			panic("sat: this can't happen (vars gone but not clauses)")
		}
		status = Sat
	case clausesGone == clauses:
		panic("sat: this can't happen (clauses gone but not vars)")
	default:
		status = Unknown
	}

//line simplify.gw:257
	goto record
unsat:
	status, pre.unsat = Unsat, true
record:

//line simplify.gw:1533
	if err == ErrMemory {
		status = Unknown
	} else {
		s.pre = pre
	}
	s.simpStats = SimplifyStats{IMems: imems, Mems: mems, Bytes: bytes, Cells: xcells,
		Subsumptions: subTotal, Strengthenings: strTotal, SubTries: subTries, SubFalse: subFalse,
		StrTries: strTries, StrFalse: strFalse, ElimTries: elimTries, FuncDeps: funcTotal,
		Vars: vars, VarsGone: varsGone, ClausesGone: clausesGone, Rounds: round,
		Unsat: status == Unsat}

//line simplify.gw:262
	return status, err
}

//line simplify.gw:1553
func (s *Solver) solvePreprocessed(ctx context.Context) (Status, error) {
	pre := s.pre
	s.model, s.truth, s.stats = nil, nil, Stats{}
	if pre.unsat {
		return Unsat, nil
	}
	var sol []Lit
	if len(pre.cells) > 0 {

//line simplify.gw:1574
		red := New()
		red.Params = s.Params
		renum, old := make([]int, s.NumVars()+1), []int{0}
		var clause []Lit
		for i, l := range pre.cells {
			if l&firstLit != 0 && i > 0 {
				red.AddClause(clause...)
				clause = clause[:0]
			}
			l &^= firstLit

//line simplify.gw:1589
			if renum[l.Var()] == 0 {
				renum[l.Var()] = red.NewVar().Var()
				old = append(old, l.Var())
			}
			nl := Pos(renum[l.Var()])
			if l.IsNeg() {
				nl = nl.Not()
			}
			clause = append(clause, nl)

//line simplify.gw:1585
		}
		red.AddClause(clause...)

//line simplify.gw:1562

//line simplify.gw:1600
		st, err := red.Solve(ctx)
		s.stats = red.stats
		if st != Sat {
			return st, err
		}
		for _, l := range red.model {
			ol := Pos(old[l.Var()])
			if l.IsNeg() {
				ol = ol.Not()
			}
			sol = append(sol, ol)
		}

//line simplify.gw:1563
	}

//line simplify.gw:1620
	val := make([]int8, 2*s.NumVars()+2)
	model := make([]Lit, 0, s.NumVars())
	for i := len(sol) - 1; i >= 0; i-- {
		model = append(model, sol[i])
		val[sol[i]], val[sol[i]^1] = 1, -1
	}

//line simplify.gw:1642
	v := true
	for i := len(pre.erp); i > 0; {
		vv := false
		var e erpCell
		for {
			i--
			e = pre.erp[i]
			if e.flag == erpDef {
				break
			}

//line simplify.gw:1661
			if val[e.lit] == 0 {
				model = append(model, e.lit)
				val[e.lit], val[e.lit^1] = 1, -1
			}
			if val[e.lit] == 1 {
				vv = true
			}

//line simplify.gw:1653
			if e.flag == erpFirst {
				break
			}
		}

//line simplify.gw:1670
		if e.flag != erpDef {
			v = v && vv
			continue
		}
		if v {
			val[e.lit], val[e.lit^1] = 1, -1
			model = append(model, e.lit)
		} else {
			val[e.lit], val[e.lit^1] = -1, 1
			model = append(model, e.lit^1)
		}
		v = true

//line simplify.gw:1658
	}

//line simplify.gw:1627
	s.model = model
	s.truth = make([]bool, s.NumVars()+1)
	for _, l := range model {
		s.truth[l.Var()] = !l.IsNeg()
	}

//line simplify.gw:1565
	return Sat, nil
}

//line simplify.gw:1692
func (s *Solver) WriteSimplified(w io.Writer) error {
	if s.pre == nil {
		return errors.New("sat: there is no result of preprocessing")
	}
	var b strings.Builder
	for i, l := range s.pre.cells {
		if l&firstLit != 0 && i > 0 {
			b.WriteByte('\n')
		}
		b.WriteByte(' ')
		b.WriteString(s.LitName(l &^ firstLit))
	}
	if len(s.pre.cells) > 0 {
		b.WriteByte('\n')
	}
	_, err := io.WriteString(w, b.String())
	return err
}

//line simplify.gw:1715
func (s *Solver) WriteERP(w io.Writer) error {
	if s.pre == nil {
		return errors.New("sat: there is no result of preprocessing")
	}
	var b strings.Builder
	erp := s.pre.erp
	for i := 0; i < len(erp); /*line simplify.gw:1727*/ {
//line simplify.gw:1728
		j, k := i+1, 0
		for ; j < len(erp) && erp[j].flag != erpDef; j++ {
			if erp[j].flag == erpFirst {
				k++
			}
		}
		fmt.Fprintf(&b, "%s <-%d\n", s.LitName(erp[i].lit), k)
		for t := i + 1; t < j; t++ {
			if erp[t].flag == erpFirst && t > i+1 {
				b.WriteByte('\n')
			}
			b.WriteByte(' ')
			b.WriteString(s.LitName(erp[t].lit))
		}
		if k > 0 {
			b.WriteByte('\n')
		}
		i = j
	} /*line simplify.gw:1721*/
//line simplify.gw:1722
	_, err := io.WriteString(w, b.String())
	return err
}
