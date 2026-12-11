//line cdcl.gw:53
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

//line cdcl.gw:76
type Status int

const (
	Unknown Status = iota // 답을 내지 못했다
	Sat                   // 만족할 수 있다
	Unsat                 // 만족할 수 없다
)

//line cdcl.gw:101
var (
	ErrTimeout  = errors.New("sat: mem 한도에 이르렀다")
	ErrDoomsday = errors.New("sat: 배운 절의 수가 doomsday에 이르렀다")
	ErrMemory   = errors.New("sat: mem 배열이 모자란다")

//line cdcl.gw:105
)

//line cdcl.gw:113
type Params struct {
	Seed               int     // \.s: 난수 씨앗 (0)
	MemLog             int     // \.m: |mem| 칸 수의 이진 로그 (26)
	TrivialLimit       int     // \.t: 자명한 절로 바꾸는 문턱 (10)
	Warmups            int     // \.w: 다시 시작한 뒤의 전체 달리기 수 (0)
	RecycleBump        uint64  // \.j: 첫 재활용까지의 충돌 수 (1000)
	RecycleInc         uint64  // \.J: 재활용 간격이 느는 양 (500)
	RestartPsiFraction float32 // \.f: 다시 시작하는 agility 문턱 (0.05)
	Alpha              float32 // \.a: 절 점수에서 거짓 수준의 무게 (0.4)
	VarRho             float32 // \.r: 변수 활동도의 감쇠 (0.9)
	ClauseRho          float32 // \.R: 절 활동도의 감쇠 (0.9995)
	RandProb           float32 // \.p: 결정 변수를 무작위로 고를 확률 (0.02)
	TrueProb           float32 // \.P: 처음 값을 참으로 둘 확률 (0.5)
	Timeout            uint64  // \.T: mem 한도
	Doomsday           uint64  // \.D: 배운 절 수의 한도
	LearnSave          int     // \.K: 증서에 적을 절 길이의 문턱 (10000)
}

//line cdcl.gw:134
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

//line cdcl.gw:223
type Stats struct {
	IMems, Mems     uint64  // 준비와 풀이에 든 mem
	Bytes           uint64  // 주 자료 구조의 바이트 수 (원본의 크기로 셈)
	Nodes           uint64  // 결정한 횟수
	Learned         uint64  // 배운 절의 수
	CellsPrelearned float64 // 줄이기 전 배운 절들의 길이 합
	CellsLearned    float64 // 줄인 뒤의 길이 합
	MemCells        int     // |mem|에서 쓴 칸 수의 최댓값
	Trivials        uint64  // 자명한 절로 바꾼 수
	Discards        uint64  // 곧바로 버린 배운 절의 수
	Subsumptions    uint64  // 즉석에서 포섭한 절의 수
	Restarts        uint64  // 실제로 다시 시작한 수
}

//line cdcl.gw:497
const (
	clauseExtra       = 3          // 모든 절의 머리 칸 수
	learnedSupplement = 2          // 배운 절에 더 붙는 머리 칸 수
	learnedExtra      = 5          // 배운 절의 머리 칸 수
	signBit           = 0x80000000 // 지워진 리터럴의 표
	unset             = 0xffffffff // 값이 없는 변수의 |value|
)

//line cdcl.gw:530
type literal struct {
	reason    int // 까닭: 절 번호, 이진 절이면 $-$(참인 리터럴), 결정이면 0
	watch     int // 이 리터럴이 감시하는 첫 절
	bimpStart int // |bmem|에서 이진 함의가 시작하는 곳
	bimpEnd   int // 끝나는 곳 (없으면 0)
}

type variable struct {
	activity float64 // 활동도
	value    int     // $2\times$수준$+$부호, 값이 없으면 |unset|
	tloc     int     // 트레일에서의 자리
	hloc     int     // 힙에서의 자리, 힙에 없으면 $-1$
	oldval   int     // 지난번 값 (``위상 저장'')
	stamp    int     // 충돌 분석에 쓰는 도장
}

//line cdcl.gw:1200
const (
	tiny       = 2.225073858507201383e-308
	singleTiny = 1.1754943508222875080e-38

//line cdcl.gw:1203
)

//line cdcl.gw:1751
const (
	buckets  = 256  // 눈금에 올린 범위의 가짓수
	badlevel = 16.0 // 이보다 큰 범위는 사실상 무한
)

//line cdcl.gw:2161
const checkEvery = 1 << 22 // |context|를 묻는 mem 간격

//line cdcl.gw:2580
type cdclState struct {
	key                  Params // |Timeout|과 |Doomsday|를 0으로 둔 매개변수
	unsat                bool   // 가정 없이도 만족할 수 없는가
	rng                  *gbflip.RNG
	vars, clauses, cells int
	bytes                uint64

//line cdcl.gw:2592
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

//line cdcl.gw:2587
}

//line cdcl.gw:85
func (st Status) String() string {
	switch st {
	case Sat:
		return "SAT"
	case Unsat:
		return "UNSAT"
	}
	return "UNKNOWN"
}

//line cdcl.gw:156
func (p *Params) Set(opt string) error {
	if opt == "" {
		return errors.New("sat: 빈 선택")
	}
	arg := opt[1:]
	var err error
	switch opt[0] {

//line cdcl.gw:177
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

//line cdcl.gw:164

//line cdcl.gw:200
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

//line cdcl.gw:165
	case 'v', 'c', 'H', 'h', 'b', 'd':
		_, err = strconv.ParseInt(arg, 10, 64)
	default:
		return fmt.Errorf("sat: 모르거나 지원하지 않는 선택 %q", opt)
	}
	if err != nil {
		return fmt.Errorf("sat: 선택 %q: %v", opt, err)
	}
	return nil
}

//line cdcl.gw:238
func (s *Solver) Stats() Stats { return s.stats }

//line cdcl.gw:244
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

//line cdcl.gw:259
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

//line cdcl.gw:255
	return b.String()
}

//line cdcl.gw:274
func plural(n uint64, one, many string) string {
	if n == 1 {
		return one
	}
	return many
}

//line cdcl.gw:285
func (s *Solver) Model() []Lit { return slices.Clone(s.model) }

func (s *Solver) Value(l Lit) bool {
	if s.truth == nil {
		panic("sat: 찾은 해가 없다")
	}
	return s.truth[l.Var()] != l.IsNeg()
}

//line cdcl.gw:304
func (s *Solver) SetProof(w io.Writer) { s.proof = w }

//line cdcl.gw:318
func (s *Solver) SetTrace(f func(level int, trail []Lit)) { s.trace = f }

//line cdcl.gw:324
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

//line cdcl.gw:359
func (s *Solver) Solve(ctx context.Context, assumptions ...Lit) (Status, error) {

//line cdcl.gw:410
	var (
		h, hp, i, j, jj, k, kk int
		l, ll, lll, p, q, r    int
		sz, st, t, u, v        int
		c, cc, endc            int
		au, av                 float64
	)

//line cdcl.gw:419
	var (
		status                    Status
		err                       error
		par                       Params      // 매개변수의 사본
		rng                       *gbflip.RNG // 원본의 |gb_flip|과 같은 난수열
		vars, clauses, cells      int         // 변수, 절, 리터럴의 수
		imems, mems, bytes, nodes uint64
	)

//line cdcl.gw:506
	var (
		mem                      []uint32 // 절들의 큰 배열
		memsize                  int      // |mem|이 자랄 수 있는 한도
		minLearned, firstLearned int      // 입력 절과 배운 절의 경계
		maxLearned               int      // |mem|에서 아직 쓰지 않은 첫 자리
		maxCellsUsed             int      // |mem|에서 쓴 칸 수의 최댓값
		maxLit                   int      // 가장 큰 리터럴
	)

//line cdcl.gw:550
	var (
		bmem     []uint32   // 이진 함의
		lmem     []literal  // 리터럴마다
		vmem     []variable // 변수마다
		heap     []int      // 활동도의 최대 힙
		hn       int        // 힙에 든 변수의 수
		trail    []int      // 참으로 둔 리터럴들
		eptr     int        // 트레일의 끝
		ebptr    int        // 이진 함의를 아직 보지 않은 곳
		lptr     int        // 긴 절 함의를 아직 보지 않은 곳
		lbptr    int        // 이진 함의를 훑는 자리
		llevel   int        // 지금 수준의 두 배
		leveldat []int      // 수준마다 트레일의 시작 자리, 그리고 충돌 자료
	)

//line cdcl.gw:645
	var (
		trueProbThresh int // $2^{31}\times$|TrueProb|
		cur            int // 임시 칸을 되감는 자리
	)

//line cdcl.gw:863
	var (
		lt, lat    int    // 트레일의 리터럴과 그 |bimpEnd|
		la         int    // |bmem|을 훑는 자리
		wa, nextWa int    // 감시 목록의 절과 그다음 절
		agility    uint32 // 값이 뒤집히는 매끄러운 확률
	)

//line cdcl.gw:1018
	var (
		fullRun       bool  // 전체 달리기 중인가
		conflictSeen  bool  // 이 수준에서 충돌을 보았는가
		conflictLevel int   // 기록된 충돌 더미의 꼭대기
		conflictdat   []int // 전체 달리기의 충돌 자료
	)

//line cdcl.gw:1206
	var (
		varBump          float64 = 1.0
		clauseBump       float32 = 1.0
		varBumpFactor    float64 // $1/|VarRho|$
		clauseBumpFactor float32 // $1/|ClauseRho|$
		ac               float32 // 절 활동도
		randProbThresh   int     // $2^{31}\times$|RandProb|
	)

//line cdcl.gw:1299
	var (
		curstamp        int   // 표시에 쓰는 새 값
		learn           []int // 배울 절의 헌 리터럴들
		oldptr          int   // 지금까지 모은 헌 리터럴의 수
		jumplev         int   // 배운 뒤 돌아갈 수준의 두 배
		tl              int   // 표시한 리터럴을 찾는 트레일의 자리
		xnew            int   // 충돌 절에 남은 여분의 새 리터럴 수
		clevels         int   // 충돌 절에 든 수준의 수
		learnedSize     int   // 배울 절의 리터럴 수
		prelearnedSize  int   // 줄이기 전의 |learnedSize|
		trivialLearning bool  // 배울 절을 결정들로만 이룬 절로 바꾸었는가
	)

//line cdcl.gw:1383
	var (
		stack    []int // 손수 다루는 재귀의 더미
		stackptr int   // 더미에 든 것의 수
		levstamp []int // 수준마다의 표시
	)

//line cdcl.gw:1449
	var subsumptions uint64 // 즉석 포섭의 수

//line cdcl.gw:1612
	var (
		prevLearned                   int     // 가장 최근에 배운 절
		cellsPrelearned, cellsLearned float64 // 배운 절들의 길이 합
		totalLearned                  uint64  // 배운 절의 수
		trivials, discards            uint64  // 자명한 절, 버린 절의 수
	)

//line cdcl.gw:1757
	var (
		rangedist      []int    // 눈금마다 절의 수
		asserts        int      // 남겨야 하는 까닭 절의 수
		minrange       int      // 이번에 본 가장 작은 눈금
		maxrange       int      // 가장 큰 눈금
		recyclePoint   int      // 이번 전체 달리기 뒤에 배운 첫 절
		budget         int      // 재활용 뒤에 남길 절의 수
		clauseHeap     []uint64 // 활동도로 일부 정렬하는 힙
		clauseHeapSize int      // 그 크기
		accum          uint64   // 힙에 넣을 값
		nextRecycle    uint64   // 이만큼 배우면 재활용한다
		recycleBump    uint64   // 다음 재활용까지의 간격
	)

//line cdcl.gw:2409
	var (
		warmupCycles              int    // 다시 시작한 뒤의 전체 달리기 수
		nextLearned               int    // |minjumplev|에서 배운 리터럴 더미의 꼭대기
		minjumplev                int    // 전체 달리기 뒤 돌아갈 수준
		restartU, restartV        int    // 주저하는 두 배 수열
		restartThresh, restartPsi uint64 // 다시 시작하는 |agility| 문턱
		nextRestart               uint64 // 이만큼 배우면 다시 시작을 살핀다
		actualRestarts            uint64 // 실제로 다시 시작한 수
		nextCheck                 uint64 // 다음에 |context|를 물을 mem
	)

//line cdcl.gw:2453
	var (
		asm    []Lit // 가정들
		ai     int   // 살핀 가정의 수
		acheck []int // 가정들이 모두 참이 된 수준
	)

//line cdcl.gw:2610
	var (
		key           Params // 상태를 이어 쓸 수 있는지 가르는 매개변수
		unsatisfiable bool   // 가정 없이도 만족할 수 없는가
		learnedBase   uint64 // 이번 풀이를 시작할 때의 |totalLearned|
		doomsday      uint64 // 이번 풀이에서 배운 절 수의 한도
	)

//line cdcl.gw:2717
	var (
		zero             []int    // 떼어 둔 수준 0의 리터럴들
		oldMem           []uint32 // 옮겨 심을 배운 절이 든 옛 |mem|
		oldFirst, oldMax int      // 옛 |mem|에서 배운 절의 구간
	)

//line cdcl.gw:361

//line cdcl.gw:2444
	s.failed = nil
	for _, a := range assumptions {
		if v := a.Var(); v == 0 || v >= len(s.names) {
			panic(fmt.Sprintf("sat: 없는 변수의 가정 %d", uint32(a)))
		}
	}
	asm, ai, acheck = assumptions, 0, make([]int, len(assumptions))

//line cdcl.gw:362

//line cdcl.gw:393
	if s.pre != nil {
		if len(assumptions) != 0 {
			return Unknown, errors.New("sat: 전처리한 솔버에는 가정을 줄 수 없다")
		}
		return s.solvePreprocessed(ctx)
	}
	if s.empty {
		s.model, s.truth, s.stats, s.state = nil, nil, Stats{}, nil
		return Unsat, nil
	}

//line cdcl.gw:363

//line cdcl.gw:432
	par = s.Params
	if par.MemLog < 2 || par.MemLog > 31 || par.TrivialLimit <= 0 || par.Alpha < 0 ||
		par.Alpha > 1 || par.RandProb < 0 || par.TrueProb < 0 || par.VarRho <= 0 ||
		par.ClauseRho <= 0 {
		return Unknown, errors.New("sat: 매개변수가 범위를 벗어났다")
	}
	key = par
	key.Timeout, key.Doomsday = 0, 0

//line cdcl.gw:364
	if s.state != nil && s.state.key == key {

//line cdcl.gw:2662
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

//line cdcl.gw:2651
		if unsatisfiable {
			goto unsat
		}

//line cdcl.gw:2682
		if llevel != 0 {
			jumplev = 0

//line cdcl.gw:2223
			mems++
			k = leveldat[jumplev+2]
//line cdcl.gw:2224
			for eptr > k {
				eptr--
				mems++
				l = trail[eptr]
				v = l >> 1
//line cdcl.gw:2226
				mems += 2
				vmem[v].oldval = vmem[v].value
//line cdcl.gw:2227
				mems++
				vmem[v].value = unset
//line cdcl.gw:2228
				mems++
				lmem[l].reason = 0
//line cdcl.gw:2229
				if eptr < lptr {
					mems++
					if vmem[v].hloc < 0 {

//line cdcl.gw:1075
						mems++
						av = vmem[v].activity
//line cdcl.gw:1076
						h = hn
						hn++
						j = 0
//line cdcl.gw:1077
						if h > 0 {

//line cdcl.gw:1051
							hp = (h - 1) >> 1
							mems++
							u = heap[hp]
//line cdcl.gw:1053
							mems++
							if vmem[u].activity < av {
								for {
									mems++
									heap[h] = u
//line cdcl.gw:1057
									mems++
									vmem[u].hloc = h
//line cdcl.gw:1058
									h = hp
									if h == 0 {
										break
									}
									hp = (h - 1) >> 1
									mems++
									u = heap[hp]
//line cdcl.gw:1064
									mems++
									if vmem[u].activity >= av {
										break
									}
								}
								mems++
								heap[h] = v
//line cdcl.gw:1070
								mems++
								vmem[v].hloc = h
//line cdcl.gw:1071
								j = 1
							}

//line cdcl.gw:1079
						}
						if j == 0 {
							mems += 2
							heap[h] = v
							vmem[v].hloc = h
//line cdcl.gw:1082
						}

//line cdcl.gw:2233
					}
				}
			}
			lptr = eptr
			llevel = jumplev

//line cdcl.gw:2685
		}

//line cdcl.gw:2655
		if vars != s.NumVars() || cells != len(s.cells) {

//line cdcl.gw:2698
			zero = append(zero[:0], trail[:eptr]...)
			for _, l = range zero {
				mems++
				vmem[l>>1].value = unset
//line cdcl.gw:2701
			}
			oldMem, oldFirst, oldMax = mem, firstLearned, maxLearned
			vars, clauses, cells = s.NumVars(), s.clauses, len(s.cells)
			bytes = uint64(vars+1)*40 + uint64(vars)*4

//line cdcl.gw:609
			if par.TrueProb >= 1.0 {
				trueProbThresh = 0x80000000
			} else {
				trueProbThresh = int(float64(par.TrueProb) * 2147483648.0)
			}

//line cdcl.gw:2728
			for k = len(vmem); k <= vars; k++ {
				mems++
				vmem = append(vmem, variable{value: unset, tloc: -1, oldval: 1})
//line cdcl.gw:2730
				heap = append(heap, 0)
				v = k
				if trueProbThresh != 0 {
					mems += 4
					if int(rng.Next()) < trueProbThresh {
						vmem[v].oldval = 0
					}
				}

//line cdcl.gw:1075
				mems++
				av = vmem[v].activity
//line cdcl.gw:1076
				h = hn
				hn++
				j = 0
//line cdcl.gw:1077
				if h > 0 {

//line cdcl.gw:1051
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1053
					mems++
					if vmem[u].activity < av {
						for {
							mems++
							heap[h] = u
//line cdcl.gw:1057
							mems++
							vmem[u].hloc = h
//line cdcl.gw:1058
							h = hp
							if h == 0 {
								break
							}
							hp = (h - 1) >> 1
							mems++
							u = heap[hp]
//line cdcl.gw:1064
							mems++
							if vmem[u].activity >= av {
								break
							}
						}
						mems++
						heap[h] = v
//line cdcl.gw:1070
						mems++
						vmem[v].hloc = h
//line cdcl.gw:1071
						j = 1
					}

//line cdcl.gw:1079
				}
				if j == 0 {
					mems += 2
					heap[h] = v
					vmem[v].hloc = h
//line cdcl.gw:1082
				}

//line cdcl.gw:2739
			}

//line cdcl.gw:657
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

//line cdcl.gw:675
			maxLit = vars + vars + 1
			lmem = make([]literal, maxLit+1)
			bytes += uint64(maxLit+1) * 16
			trail = make([]int, vars)
			bytes += uint64(vars) * 4
			bmem = make([]uint32, 2*s.binaries)
			bytes += uint64(2*s.binaries)*4 + uint64(vars)

//line cdcl.gw:699
			eptr = 0
			for l = 2; l <= maxLit; l++ {
				mems += 2
				lmem[l].reason = 0
				lmem[l].watch = 0
				lmem[l].bimpEnd = 0
//line cdcl.gw:702
			}
			cur = cells
			for c, j, jj = clauseExtra, clauses, minLearned+2; j != 0; j-- {

//line cdcl.gw:721
				for k = 0; ; {
					cur--
					i = int(s.cells[cur])
					mems++
					mem[c+k] = uint32(i &^ int(firstLit))
					k++
//line cdcl.gw:725
					if i&int(firstLit) != 0 {
						break
					}
				}

//line cdcl.gw:706
				if k <= 2 {

//line cdcl.gw:736
					if k < 2 {
						l = int(mem[c])

//line cdcl.gw:749
						v = l >> 1
						mems++
						if vmem[v].value == unset {
							mems++
							vmem[v].value = l & 1
							vmem[v].tloc = eptr
//line cdcl.gw:753
							mems++
							trail[eptr] = l
							eptr++
//line cdcl.gw:754
						} else if vmem[v].value != l&1 {
							goto unsat
						}

//line cdcl.gw:739
					} else {
						l, ll = int(mem[c]), int(mem[c+1])
						mems += 2
						lmem[l^1].bimpEnd++
//line cdcl.gw:742
						mems += 2
						lmem[ll^1].bimpEnd++
//line cdcl.gw:743
						mems++
						mem[jj] = uint32(l)
						mem[jj+1] = uint32(ll)
						jj += 2
//line cdcl.gw:744
					}

//line cdcl.gw:708
				} else {
					mems++
					mem[c-1] = uint32(k)
//line cdcl.gw:710
					l = int(mem[c])
					mems += 3
					mem[c-2] = uint32(lmem[l].watch)
					lmem[l].watch = c
//line cdcl.gw:712
					l = int(mem[c+1])
					mems += 3
					mem[c-3] = uint32(lmem[l].watch)
					lmem[l].watch = c
//line cdcl.gw:714
					c += k + clauseExtra
				}
			}
			mems++
			mem[c-clauseExtra] = 0

//line cdcl.gw:762
			for l, jj = 2, 0; l <= maxLit; l++ {
				mems++
				k = lmem[l].bimpEnd
//line cdcl.gw:764
				if k != 0 {
					mems++
					lmem[l].bimpStart = jj
					lmem[l].bimpEnd = jj
					jj += k
//line cdcl.gw:766
				}
			}
			for jj, j = minLearned+2, s.binaries; j != 0; j-- {
				mems++
				l = int(mem[jj])
				ll = int(mem[jj+1])
				jj += 2
//line cdcl.gw:770
				mems += 3
				k = lmem[l^1].bimpEnd
				bmem[k] = uint32(ll)
				lmem[l^1].bimpEnd = k + 1
//line cdcl.gw:771
				mems += 3
				k = lmem[ll^1].bimpEnd
				bmem[k] = uint32(l)
				lmem[ll^1].bimpEnd = k + 1
//line cdcl.gw:772
			}

//line cdcl.gw:789
			leveldat = make([]int, 2*vars+4)
			learn = make([]int, vars)
			stack = make([]int, 2*vars+4)
			conflictdat = make([]int, 2*vars+4)
			levstamp = make([]int, 2*vars+4)
			bytes += uint64(vars)*(8+4+8+8+8) + 12 + buckets*4
			for k = 0; k < vars; k++ {
				mems++
				levstamp[k+k] = 0
//line cdcl.gw:797
			}
			rangedist = make([]int, buckets+1) // 끝의 한 칸은 늘 0
			for k = 0; k+k < buckets; k++ {
				mems++
				rangedist[k+k] = 0
				rangedist[k+k+1] = 0
//line cdcl.gw:801
			}
			clauseHeapSize = int(par.RecycleBump >> 1)
			clauseHeap = make([]uint64, clauseHeapSize)
			bytes += uint64(clauseHeapSize) * 8

//line cdcl.gw:2195
			for k = 0; k <= vars; k++ {
				mems++
				leveldat[k+k] = -1
				leveldat[k+k+1] = 0
//line cdcl.gw:2197
			}
			mems++
			leveldat[k+k] = -1

//line cdcl.gw:2710
			for _, l = range zero {

//line cdcl.gw:749
				v = l >> 1
				mems++
				if vmem[v].value == unset {
					mems++
					vmem[v].value = l & 1
					vmem[v].tloc = eptr
//line cdcl.gw:753
					mems++
					trail[eptr] = l
					eptr++
//line cdcl.gw:754
				} else if vmem[v].value != l&1 {
					goto unsat
				}

//line cdcl.gw:2712
			}

//line cdcl.gw:2747
			for q = oldFirst; q < oldMax; q = endc + learnedExtra {
				mems++
				endc = q + int(oldMem[q-1])
				jj = endc
//line cdcl.gw:2749
				for {
					mems++
					if oldMem[endc]&signBit == 0 {
						break
					}
					endc++
				}

//line cdcl.gw:2761
				c = maxLearned

//line cdcl.gw:2791
				t = c + jj - q + learnedExtra
				if t > maxCellsUsed {
					if t >= memsize {
						err = ErrMemory
						goto allDone
					}
					bytes += uint64(t-maxCellsUsed) * 4
					maxCellsUsed = t

//line cdcl.gw:687
					if maxCellsUsed > len(mem) {
						grown := make([]uint32, min(memsize, max(2*len(mem), maxCellsUsed)))
						copy(grown, mem)
						mem = grown
					}

//line cdcl.gw:2800
				}

//line cdcl.gw:2763
				for kk, k = c, q; k < jj; k++ {
					mems++
					l = int(oldMem[k])
//line cdcl.gw:2765
					mems++
					v = vmem[l>>1].value
//line cdcl.gw:2766
					if v != unset {
						if (v^l)&1 != 0 {
							continue
						}
						break
					}
					mems++
					mem[kk] = uint32(l)
					kk++
//line cdcl.gw:2773
				}
				if k < jj {
					continue
				}
				if kk >= c+2 {
					mems += 3
					mem[c-1] = uint32(kk - c)
					mem[c-5] = oldMem[q-5]
					mem[c-4] = 0
//line cdcl.gw:2779

//line cdcl.gw:2064
					mems++
					l = int(mem[c])
//line cdcl.gw:2065
					mems += 3
					mem[c-2] = uint32(lmem[l].watch)
					lmem[l].watch = c
//line cdcl.gw:2066
					l = int(mem[c+1])
					mems += 3
					mem[c-3] = uint32(lmem[l].watch)
					lmem[l].watch = c

//line cdcl.gw:2780
					maxLearned = kk + learnedExtra
				} else if kk == c {
					goto unsat
				} else {
					mems++
					l = int(mem[c])
//line cdcl.gw:2785

//line cdcl.gw:749
					v = l >> 1
					mems++
					if vmem[v].value == unset {
						mems++
						vmem[v].value = l & 1
						vmem[v].tloc = eptr
//line cdcl.gw:753
						mems++
						trail[eptr] = l
						eptr++
//line cdcl.gw:754
					} else if vmem[v].value != l&1 {
						goto unsat
					}

//line cdcl.gw:2786
				}

//line cdcl.gw:2757
			}
			mems++
			mem[maxLearned-learnedExtra] = 0

//line cdcl.gw:2714
			lptr, prevLearned = 0, 0

//line cdcl.gw:2657
		}
		imems, mems = mems, 0

//line cdcl.gw:2179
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

//line cdcl.gw:366
	} else {

//line cdcl.gw:448
		vars, clauses, cells = s.NumVars(), s.clauses, len(s.cells)
		rng = gbflip.New(int64(par.Seed))
		for k = 0; k < 736; k++ {
			rng.Next()
		}

//line cdcl.gw:368

//line cdcl.gw:580
		vmem = make([]variable, vars+1)
		bytes += uint64(vars+1) * 40
		for k = 1; k <= vars; k++ {
			mems++
			vmem[k].value = unset
			vmem[k].tloc = -1
//line cdcl.gw:584
		}
		heap = make([]int, vars)
		bytes += uint64(vars) * 4

//line cdcl.gw:609
		if par.TrueProb >= 1.0 {
			trueProbThresh = 0x80000000
		} else {
			trueProbThresh = int(float64(par.TrueProb) * 2147483648.0)
		}

//line cdcl.gw:593
		for k = 1; k <= vars; k++ {
			mems++
			heap[k-1] = k
//line cdcl.gw:595
		}
		for hn = vars; hn > 1; {

//line cdcl.gw:635
			t = 0x80000000 - 0x80000000%hn
			for {
				mems += 4
				r = int(rng.Next())
//line cdcl.gw:638
				if r < t {
					break
				}
			}
			h = r % hn

//line cdcl.gw:598
			hn--
			if h != hn {
				mems++
				k = heap[h]
//line cdcl.gw:601
				mems += 3
				heap[h] = heap[hn]
				heap[hn] = k
//line cdcl.gw:602
			}
		}

//line cdcl.gw:616
		for h = 0; h < vars; h++ {
			mems++
			v = heap[h]
//line cdcl.gw:618
			mems++
			vmem[v].hloc = h
//line cdcl.gw:619
			vmem[v].oldval = 1
			if trueProbThresh != 0 {
				mems += 4
				if int(rng.Next()) < trueProbThresh {
					vmem[v].oldval = 0
				}
			}
			mems++
			vmem[v].activity = 0
//line cdcl.gw:627
		}
		hn = vars

//line cdcl.gw:657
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

//line cdcl.gw:675
		maxLit = vars + vars + 1
		lmem = make([]literal, maxLit+1)
		bytes += uint64(maxLit+1) * 16
		trail = make([]int, vars)
		bytes += uint64(vars) * 4
		bmem = make([]uint32, 2*s.binaries)
		bytes += uint64(2*s.binaries)*4 + uint64(vars)

//line cdcl.gw:699
		eptr = 0
		for l = 2; l <= maxLit; l++ {
			mems += 2
			lmem[l].reason = 0
			lmem[l].watch = 0
			lmem[l].bimpEnd = 0
//line cdcl.gw:702
		}
		cur = cells
		for c, j, jj = clauseExtra, clauses, minLearned+2; j != 0; j-- {

//line cdcl.gw:721
			for k = 0; ; {
				cur--
				i = int(s.cells[cur])
				mems++
				mem[c+k] = uint32(i &^ int(firstLit))
				k++
//line cdcl.gw:725
				if i&int(firstLit) != 0 {
					break
				}
			}

//line cdcl.gw:706
			if k <= 2 {

//line cdcl.gw:736
				if k < 2 {
					l = int(mem[c])

//line cdcl.gw:749
					v = l >> 1
					mems++
					if vmem[v].value == unset {
						mems++
						vmem[v].value = l & 1
						vmem[v].tloc = eptr
//line cdcl.gw:753
						mems++
						trail[eptr] = l
						eptr++
//line cdcl.gw:754
					} else if vmem[v].value != l&1 {
						goto unsat
					}

//line cdcl.gw:739
				} else {
					l, ll = int(mem[c]), int(mem[c+1])
					mems += 2
					lmem[l^1].bimpEnd++
//line cdcl.gw:742
					mems += 2
					lmem[ll^1].bimpEnd++
//line cdcl.gw:743
					mems++
					mem[jj] = uint32(l)
					mem[jj+1] = uint32(ll)
					jj += 2
//line cdcl.gw:744
				}

//line cdcl.gw:708
			} else {
				mems++
				mem[c-1] = uint32(k)
//line cdcl.gw:710
				l = int(mem[c])
				mems += 3
				mem[c-2] = uint32(lmem[l].watch)
				lmem[l].watch = c
//line cdcl.gw:712
				l = int(mem[c+1])
				mems += 3
				mem[c-3] = uint32(lmem[l].watch)
				lmem[l].watch = c
//line cdcl.gw:714
				c += k + clauseExtra
			}
		}
		mems++
		mem[c-clauseExtra] = 0

//line cdcl.gw:762
		for l, jj = 2, 0; l <= maxLit; l++ {
			mems++
			k = lmem[l].bimpEnd
//line cdcl.gw:764
			if k != 0 {
				mems++
				lmem[l].bimpStart = jj
				lmem[l].bimpEnd = jj
				jj += k
//line cdcl.gw:766
			}
		}
		for jj, j = minLearned+2, s.binaries; j != 0; j-- {
			mems++
			l = int(mem[jj])
			ll = int(mem[jj+1])
			jj += 2
//line cdcl.gw:770
			mems += 3
			k = lmem[l^1].bimpEnd
			bmem[k] = uint32(ll)
			lmem[l^1].bimpEnd = k + 1
//line cdcl.gw:771
			mems += 3
			k = lmem[ll^1].bimpEnd
			bmem[k] = uint32(l)
			lmem[ll^1].bimpEnd = k + 1
//line cdcl.gw:772
		}

//line cdcl.gw:778
		for c = vars; c != 0; c-- {
			mems += 2
			vmem[c].stamp = 0
//line cdcl.gw:780
		}

//line cdcl.gw:789
		leveldat = make([]int, 2*vars+4)
		learn = make([]int, vars)
		stack = make([]int, 2*vars+4)
		conflictdat = make([]int, 2*vars+4)
		levstamp = make([]int, 2*vars+4)
		bytes += uint64(vars)*(8+4+8+8+8) + 12 + buckets*4
		for k = 0; k < vars; k++ {
			mems++
			levstamp[k+k] = 0
//line cdcl.gw:797
		}
		rangedist = make([]int, buckets+1) // 끝의 한 칸은 늘 0
		for k = 0; k+k < buckets; k++ {
			mems++
			rangedist[k+k] = 0
			rangedist[k+k+1] = 0
//line cdcl.gw:801
		}
		clauseHeapSize = int(par.RecycleBump >> 1)
		clauseHeap = make([]uint64, clauseHeapSize)
		bytes += uint64(clauseHeapSize) * 8

//line cdcl.gw:369
		imems, mems = mems, 0

//line cdcl.gw:2179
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

//line cdcl.gw:2169
		recycleBump = par.RecycleBump
		nextRecycle = min(recycleBump, doomsday)
		restartU, restartV, nextRestart = 1, 1, 1

//line cdcl.gw:2195
		for k = 0; k <= vars; k++ {
			mems++
			leveldat[k+k] = -1
			leveldat[k+k+1] = 0
//line cdcl.gw:2197
		}
		mems++
		leveldat[k+k] = -1

//line cdcl.gw:2173
		llevel, warmupCycles, lptr = 0, 0, 0

//line cdcl.gw:371
	}

//line cdcl.gw:2077
startup:
	conflictLevel = 0
	fullRun = warmupCycles < par.Warmups
proceed:
	conflictSeen = false

//line cdcl.gw:2205
	ebptr = eptr
	for lptr < eptr {
		mems++
		lt = trail[lptr]
		lptr++
//line cdcl.gw:2208
		if lptr <= ebptr {
			mems++
			lat = lmem[lt].bimpEnd
//line cdcl.gw:2210
			if lat != 0 {
				l = lt

//line cdcl.gw:820
				for lbptr = eptr; ; {
					for la = lmem[l].bimpStart; la < lat; la++ {
						mems++
						ll = int(bmem[la])
//line cdcl.gw:823
						mems++
						if vmem[ll>>1].value != unset {
							if (vmem[ll>>1].value^ll)&1 != 0 {

//line cdcl.gw:987
								if fullRun && llevel != 0 {
									if !conflictSeen {
										conflictSeen = true
										mems++
										leveldat[llevel+1] = -l
//line cdcl.gw:991
										mems++
										conflictdat[llevel+1] = ll
//line cdcl.gw:992
										conflictdat[llevel] = conflictLevel
										conflictLevel = llevel
//line cdcl.gw:993
									}
								} else {
									c = -l
									goto confl
								}

//line cdcl.gw:827
							}
						} else {

//line cdcl.gw:853
							mems++
							trail[eptr] = ll
//line cdcl.gw:854
							mems++
							lmem[ll].reason = -l
//line cdcl.gw:855
							mems++
							vmem[ll>>1].value = llevel + ll&1
							vmem[ll>>1].tloc = eptr
							eptr++
//line cdcl.gw:856
							agility -= agility >> 13
							mems++
							if (vmem[ll>>1].oldval+ll)&1 != 0 {
								agility += 1 << 19
							}

//line cdcl.gw:830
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
//line cdcl.gw:838
						mems++
						lat = lmem[l].bimpEnd
//line cdcl.gw:839
						if lat != 0 {
							break
						}
					}
					if l == 0 {
						break
					}
				}

//line cdcl.gw:2213
			}
		}

//line cdcl.gw:879
		mems++
		wa = lmem[lt^1].watch
//line cdcl.gw:880
		if wa != 0 {
			for q = 0; wa != 0; wa = nextWa {

//line cdcl.gw:895
				mems++
				ll = int(mem[wa])
//line cdcl.gw:896
				if ll == lt^1 {
					mems++
					ll = int(mem[wa+1])
//line cdcl.gw:898
					mems += 2
					mem[wa] = uint32(ll)
					mem[wa+1] = uint32(lt ^ 1)
//line cdcl.gw:899
					mems++
					nextWa = int(mem[wa-2])
//line cdcl.gw:900
					mems++
					mem[wa-2] = mem[wa-3]
					mem[wa-3] = uint32(nextWa)
//line cdcl.gw:901
				} else {
					mems++
					nextWa = int(mem[wa-3])
//line cdcl.gw:903
				}

//line cdcl.gw:883

//line cdcl.gw:909
				mems++
				if vmem[ll>>1].value != unset && (vmem[ll>>1].value^ll)&1 == 0 {

//line cdcl.gw:921
					if q == 0 {
						mems++
						lmem[lt^1].watch = wa
//line cdcl.gw:923
					} else {
						mems++
						mem[q-3] = uint32(wa)
//line cdcl.gw:925
					}
					q = wa

//line cdcl.gw:912
					continue
				}

//line cdcl.gw:884

//line cdcl.gw:933
				mems++
				sz = int(mem[wa-1])
//line cdcl.gw:934
				for j = wa + sz - 1; j > wa+1; j-- {
					mems++
					l = int(mem[j])
//line cdcl.gw:936
					mems++
					if vmem[l>>1].value == unset || (vmem[l>>1].value^l)&1 == 0 {
						break
					}
					if vmem[l>>1].value < 2 && llevel != 0 {

//line cdcl.gw:946
						mems++
						sz--
						mem[wa-1] = uint32(sz)
//line cdcl.gw:947
						if j != wa+sz {
							mems += 2
							mem[j] = mem[wa+sz]
//line cdcl.gw:949
						}
						mems++
						mem[wa+sz] = uint32(l) + signBit

//line cdcl.gw:942
					}
				}

//line cdcl.gw:885
				if j > wa+1 {

//line cdcl.gw:953
					mems += 2
					mem[wa+1] = uint32(l)
					mem[j] = uint32(lt ^ 1)
//line cdcl.gw:954
					mems++
					mem[wa-3] = uint32(lmem[l].watch)
//line cdcl.gw:955
					mems++
					lmem[l].watch = wa
//line cdcl.gw:956
					continue

//line cdcl.gw:887
				}

//line cdcl.gw:921
				if q == 0 {
					mems++
					lmem[lt^1].watch = wa
//line cdcl.gw:923
				} else {
					mems++
					mem[q-3] = uint32(wa)
//line cdcl.gw:925
				}
				q = wa

//line cdcl.gw:889

//line cdcl.gw:963
				if vmem[ll>>1].value != unset {

//line cdcl.gw:1000
					if fullRun && llevel != 0 {
						if !conflictSeen {
							conflictSeen = true
							mems++
							leveldat[llevel+1] = wa
//line cdcl.gw:1004
							mems++
							conflictdat[llevel] = conflictLevel
							conflictLevel = llevel
//line cdcl.gw:1005
						}
					} else {
						c = wa
						goto confl
					}

//line cdcl.gw:965
				} else {
					mems++
					trail[eptr] = ll
//line cdcl.gw:967
					mems++
					vmem[ll>>1].tloc = eptr
					eptr++
//line cdcl.gw:968
					vmem[ll>>1].value = llevel + ll&1
					agility -= agility >> 13
					mems++
					if (vmem[ll>>1].oldval+ll)&1 != 0 {
						agility += 1 << 19
					}
					mems++
					lmem[ll].reason = wa
//line cdcl.gw:975
					mems++
					lat = lmem[ll].bimpEnd
//line cdcl.gw:976
					if lat != 0 {
						l = ll

//line cdcl.gw:820
						for lbptr = eptr; ; {
							for la = lmem[l].bimpStart; la < lat; la++ {
								mems++
								ll = int(bmem[la])
//line cdcl.gw:823
								mems++
								if vmem[ll>>1].value != unset {
									if (vmem[ll>>1].value^ll)&1 != 0 {

//line cdcl.gw:987
										if fullRun && llevel != 0 {
											if !conflictSeen {
												conflictSeen = true
												mems++
												leveldat[llevel+1] = -l
//line cdcl.gw:991
												mems++
												conflictdat[llevel+1] = ll
//line cdcl.gw:992
												conflictdat[llevel] = conflictLevel
												conflictLevel = llevel
//line cdcl.gw:993
											}
										} else {
											c = -l
											goto confl
										}

//line cdcl.gw:827
									}
								} else {

//line cdcl.gw:853
									mems++
									trail[eptr] = ll
//line cdcl.gw:854
									mems++
									lmem[ll].reason = -l
//line cdcl.gw:855
									mems++
									vmem[ll>>1].value = llevel + ll&1
									vmem[ll>>1].tloc = eptr
									eptr++
//line cdcl.gw:856
									agility -= agility >> 13
									mems++
									if (vmem[ll>>1].oldval+ll)&1 != 0 {
										agility += 1 << 19
									}

//line cdcl.gw:830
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
//line cdcl.gw:838
								mems++
								lat = lmem[l].bimpEnd
//line cdcl.gw:839
								if lat != 0 {
									break
								}
							}
							if l == 0 {
								break
							}
						}

//line cdcl.gw:979
					}
				}

//line cdcl.gw:890
			}

//line cdcl.gw:921
			if q == 0 {
				mems++
				lmem[lt^1].watch = wa
//line cdcl.gw:923
			} else {
				mems++
				mem[q-3] = uint32(wa)
//line cdcl.gw:925
			}
			q = wa

//line cdcl.gw:892
		}

//line cdcl.gw:2216
	}

//line cdcl.gw:2083

//line cdcl.gw:2148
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

//line cdcl.gw:2084
	if eptr == vars {
		if conflictLevel == 0 {

//line cdcl.gw:2474
			l = 0
			for ai > 0 && acheck[ai-1] > llevel {
				ai--
			}
			for ; ai < len(asm); ai++ {

//line cdcl.gw:2487
				t = 0
				if ai > 0 {
					t = acheck[ai-1]
				}
				mems++
				u = int(asm[ai])
				v = vmem[u>>1].value
//line cdcl.gw:2492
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

//line cdcl.gw:2480
			}

//line cdcl.gw:2087
			goto satisfied
		}
		goto finishFull
	}
	if conflictLevel == 0 {

//line cdcl.gw:2102
		if totalLearned >= doomsday {
			err = ErrDoomsday
			goto allDone
		}
		if totalLearned >= nextRecycle {
			fullRun = true
		} else if totalLearned >= nextRestart {

//line cdcl.gw:2366
			if restartU&-restartU == restartV {
				restartU++
				restartV = 1
				restartThresh = restartPsi
//line cdcl.gw:2368
			} else {
				restartV <<= 1
				restartThresh += restartThresh >> 4
//line cdcl.gw:2370
			}
			nextRestart = min(totalLearned+uint64(restartV), doomsday)
			if uint64(agility) <= restartThresh {

//line cdcl.gw:2383
				actualRestarts++
				if llevel != 0 {
					for {
						mems++
						v = heap[0]
//line cdcl.gw:2387
						mems++
						if vmem[v].value == unset {
							break
						}

//line cdcl.gw:1088
						mems++
						vmem[v].hloc = -1
//line cdcl.gw:1089
						hn--
						if hn != 0 {
							mems++
							u = heap[hn]
//line cdcl.gw:1092
							mems++
							au = vmem[u].activity
//line cdcl.gw:1093
							for h, hp = 0, 1; hp < hn; h, hp = hp, 2*hp+1 {

//line cdcl.gw:1106
								mems += 2
								av = vmem[heap[hp]].activity
//line cdcl.gw:1107
								if hp+1 < hn {
									mems += 2
									if vmem[heap[hp+1]].activity > av {
										hp++
										av = vmem[heap[hp]].activity
//line cdcl.gw:1111
									}
								}

//line cdcl.gw:1095
								if au >= av {
									break
								}
								mems++
								heap[h] = heap[hp]
//line cdcl.gw:1099
								mems++
								vmem[heap[hp]].hloc = h
//line cdcl.gw:1100
							}
							mems++
							heap[h] = u
//line cdcl.gw:1102
							mems++
							vmem[u].hloc = h
//line cdcl.gw:1103
						}

//line cdcl.gw:2392
					}
					mems++
					av = vmem[v].activity
//line cdcl.gw:2394
					for jumplev = 0; jumplev < llevel; jumplev += 2 {
						mems += 2
						v = trail[leveldat[jumplev+2]] >> 1
//line cdcl.gw:2396
						mems++
						if vmem[v].activity < av {
							break
						}
					}
					if jumplev < llevel {

//line cdcl.gw:2223
						mems++
						k = leveldat[jumplev+2]
//line cdcl.gw:2224
						for eptr > k {
							eptr--
							mems++
							l = trail[eptr]
							v = l >> 1
//line cdcl.gw:2226
							mems += 2
							vmem[v].oldval = vmem[v].value
//line cdcl.gw:2227
							mems++
							vmem[v].value = unset
//line cdcl.gw:2228
							mems++
							lmem[l].reason = 0
//line cdcl.gw:2229
							if eptr < lptr {
								mems++
								if vmem[v].hloc < 0 {

//line cdcl.gw:1075
									mems++
									av = vmem[v].activity
//line cdcl.gw:1076
									h = hn
									hn++
									j = 0
//line cdcl.gw:1077
									if h > 0 {

//line cdcl.gw:1051
										hp = (h - 1) >> 1
										mems++
										u = heap[hp]
//line cdcl.gw:1053
										mems++
										if vmem[u].activity < av {
											for {
												mems++
												heap[h] = u
//line cdcl.gw:1057
												mems++
												vmem[u].hloc = h
//line cdcl.gw:1058
												h = hp
												if h == 0 {
													break
												}
												hp = (h - 1) >> 1
												mems++
												u = heap[hp]
//line cdcl.gw:1064
												mems++
												if vmem[u].activity >= av {
													break
												}
											}
											mems++
											heap[h] = v
//line cdcl.gw:1070
											mems++
											vmem[v].hloc = h
//line cdcl.gw:1071
											j = 1
										}

//line cdcl.gw:1079
									}
									if j == 0 {
										mems += 2
										heap[h] = v
										vmem[v].hloc = h
//line cdcl.gw:1082
									}

//line cdcl.gw:2233
								}
							}
						}
						lptr = eptr
						llevel = jumplev

//line cdcl.gw:2403
					}
				}
				warmupCycles = 0
				goto startup

//line cdcl.gw:2374
			}

//line cdcl.gw:2110
		}

//line cdcl.gw:2093
	}

//line cdcl.gw:2117
	if s.trace != nil {

//line cdcl.gw:2137
		t := make([]Lit, eptr)
		for i := 0; i < eptr; i++ {
			t[i] = Lit(trail[i])
		}
		s.trace(llevel>>1, t)

//line cdcl.gw:2119
	}

//line cdcl.gw:2474
	l = 0
	for ai > 0 && acheck[ai-1] > llevel {
		ai--
	}
	for ; ai < len(asm); ai++ {

//line cdcl.gw:2487
		t = 0
		if ai > 0 {
			t = acheck[ai-1]
		}
		mems++
		u = int(asm[ai])
		v = vmem[u>>1].value
//line cdcl.gw:2492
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

//line cdcl.gw:2480
	}

//line cdcl.gw:2121
	llevel += 2
	if l == 0 {

//line cdcl.gw:1121
		h = 0
		if randProbThresh != 0 {
			mems += 4
			h = int(rng.Next())
//line cdcl.gw:1124
			if h < randProbThresh {

//line cdcl.gw:635
				t = 0x80000000 - 0x80000000%hn
				for {
					mems += 4
					r = int(rng.Next())
//line cdcl.gw:638
					if r < t {
						break
					}
				}
				h = r % hn

//line cdcl.gw:1126
				mems++
				v = heap[h]
//line cdcl.gw:1127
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
//line cdcl.gw:1138

//line cdcl.gw:1088
				mems++
				vmem[v].hloc = -1
//line cdcl.gw:1089
				hn--
				if hn != 0 {
					mems++
					u = heap[hn]
//line cdcl.gw:1092
					mems++
					au = vmem[u].activity
//line cdcl.gw:1093
					for h, hp = 0, 1; hp < hn; h, hp = hp, 2*hp+1 {

//line cdcl.gw:1106
						mems += 2
						av = vmem[heap[hp]].activity
//line cdcl.gw:1107
						if hp+1 < hn {
							mems += 2
							if vmem[heap[hp+1]].activity > av {
								hp++
								av = vmem[heap[hp]].activity
//line cdcl.gw:1111
							}
						}

//line cdcl.gw:1095
						if au >= av {
							break
						}
						mems++
						heap[h] = heap[hp]
//line cdcl.gw:1099
						mems++
						vmem[heap[hp]].hloc = h
//line cdcl.gw:1100
					}
					mems++
					heap[h] = u
//line cdcl.gw:1102
					mems++
					vmem[u].hloc = h
//line cdcl.gw:1103
				}

//line cdcl.gw:1139
				mems++
				if vmem[v].value == unset {
					break
				}
			}
		}
		mems++
		l = v + v + vmem[v].oldval&1

//line cdcl.gw:2124
	}
	mems++
	lmem[l].reason = 0
//line cdcl.gw:2126
	nodes++
	mems++
	leveldat[llevel] = eptr
//line cdcl.gw:2128
	mems++
	trail[eptr] = l
	eptr++
//line cdcl.gw:2129
	mems++
	vmem[l>>1].tloc = lptr
//line cdcl.gw:2130
	vmem[l>>1].value = llevel + l&1
	agility -= agility >> 13

//line cdcl.gw:2095
	goto proceed

//line cdcl.gw:2277
finishFull:
	if totalLearned >= nextRecycle {

//line cdcl.gw:1832
		recyclePoint = maxLearned
		minrange, maxrange = buckets, 0
		asserts = 0
		for k = 0; k < vars; k++ {
			mems++
			levstamp[k+k+1] = 0
//line cdcl.gw:1837
		}
		for h, c = 0, firstLearned; c < maxLearned; h, c = h+1, endc+learnedExtra {
			mems++
			endc = c + int(mem[c-1])
//line cdcl.gw:1840

//line cdcl.gw:1780
			mems++
			l = int(mem[c])
//line cdcl.gw:1781
			mems++
			if lmem[l].reason == c {
				mems++
				if vmem[l>>1].value&^1 != 0 {
					mems++
					mem[c-4] = 0
					asserts++
//line cdcl.gw:1786
				} else {
					v = buckets + 1
					mems++
					mem[c-4] = buckets + 1
//line cdcl.gw:1789
					goto rangeSet
				}
			} else {

//line cdcl.gw:1806
				p, q = 0, 0
				for k = c + int(mem[c-1]) - 1; k >= c; k-- {
					mems += 2
					l = int(mem[k])
					v = vmem[l>>1].value
//line cdcl.gw:1809
					if v < 2 {
						if (v^l)&1 != 0 {
							continue
						}
						v = buckets + 1
						mems++
						mem[c-4] = buckets + 1
//line cdcl.gw:1815
						goto rangeSet
					}
					mems++
					if levstamp[(v&^1)+1] < c {
						mems++
						levstamp[(v&^1)+1] = c
						q++
//line cdcl.gw:1820
					}
					if levstamp[(v&^1)+1] == c && (l^v)&1 == 0 {
						mems++
						levstamp[(v&^1)+1] = c + 1
						p++
//line cdcl.gw:1823
					}
				}

//line cdcl.gw:1793
				v = int(buckets / badlevel * float64(float32(p)+float32(par.Alpha*float32(q-p))))
				if v >= buckets {
					v = buckets - 1
				}
				mems++
				mem[c-4] = uint32(v)
//line cdcl.gw:1798
				minrange, maxrange = min(minrange, v), max(maxrange, v)
				mems += 2
				rangedist[v]++
//line cdcl.gw:1800
			}
		rangeSet:

//line cdcl.gw:1841

//line cdcl.gw:1849
			for {
				mems++
				if mem[endc]&signBit == 0 {
					break
				}
				endc++
			}

//line cdcl.gw:1842
		}
		budget = h / 2
		prevLearned = 0

//line cdcl.gw:2280
	} else {
		warmupCycles++
	}
	mems++
	leveldat[llevel+2] = eptr
//line cdcl.gw:2284
	minjumplev = maxLit
learnFull:
	if conflictLevel == 0 {
		goto learnedFull
	}
	mems++
	jumplev = conflictLevel
	conflictLevel = conflictdat[conflictLevel]
//line cdcl.gw:2290

//line cdcl.gw:2223
	mems++
	k = leveldat[jumplev+2]
//line cdcl.gw:2224
	for eptr > k {
		eptr--
		mems++
		l = trail[eptr]
		v = l >> 1
//line cdcl.gw:2226
		mems += 2
		vmem[v].oldval = vmem[v].value
//line cdcl.gw:2227
		mems++
		vmem[v].value = unset
//line cdcl.gw:2228
		mems++
		lmem[l].reason = 0
//line cdcl.gw:2229
		if eptr < lptr {
			mems++
			if vmem[v].hloc < 0 {

//line cdcl.gw:1075
				mems++
				av = vmem[v].activity
//line cdcl.gw:1076
				h = hn
				hn++
				j = 0
//line cdcl.gw:1077
				if h > 0 {

//line cdcl.gw:1051
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1053
					mems++
					if vmem[u].activity < av {
						for {
							mems++
							heap[h] = u
//line cdcl.gw:1057
							mems++
							vmem[u].hloc = h
//line cdcl.gw:1058
							h = hp
							if h == 0 {
								break
							}
							hp = (h - 1) >> 1
							mems++
							u = heap[hp]
//line cdcl.gw:1064
							mems++
							if vmem[u].activity >= av {
								break
							}
						}
						mems++
						heap[h] = v
//line cdcl.gw:1070
						mems++
						vmem[v].hloc = h
//line cdcl.gw:1071
						j = 1
					}

//line cdcl.gw:1079
				}
				if j == 0 {
					mems += 2
					heap[h] = v
					vmem[v].hloc = h
//line cdcl.gw:1082
				}

//line cdcl.gw:2233
			}
		}
	}
	lptr = eptr
	llevel = jumplev

//line cdcl.gw:2291
	mems++
	c = leveldat[llevel+1]
//line cdcl.gw:2292
	if c < 0 {
		mems++
		l = -c
		ll = conflictdat[llevel+1]
//line cdcl.gw:2294
	}
	goto prepClause
storeClause:

//line cdcl.gw:2308
	if trivialLearning && conflictLevel != 0 {
		cellsPrelearned -= float64(prelearnedSize)
		cellsLearned -= float64(learnedSize)
		totalLearned--
		trivials--
//line cdcl.gw:2311
	} else {
		if jumplev <= minjumplev {
			if jumplev < minjumplev {
				minjumplev = jumplev
				nextLearned = 0
//line cdcl.gw:2315
			}
			mems++
			conflictdat[llevel] = nextLearned
			conflictdat[llevel+1] = lll
//line cdcl.gw:2317
			nextLearned = llevel
		}
		if learnedSize == 1 {
			mems++
			leveldat[llevel+1] = 0
//line cdcl.gw:2321
			if s.proof != nil {
				s.writeProof([]uint32{uint32(lll)}, false)
			}
		} else {

//line cdcl.gw:1640
			if prevLearned != 0 {
				mems++
				l = int(mem[prevLearned])
//line cdcl.gw:1642
				if !trivialLearning {
					mems++
					if lmem[l].reason == 0 {
						mems++
						if vmem[l>>1].value == unset {

//line cdcl.gw:1671
							mems++
							for k, q = int(mem[prevLearned-1])-1, learnedSize; q != 0 && k >= q; k-- {
								mems += 2
								l = int(mem[prevLearned+k])
								r = vmem[l>>1].value &^ 1
//line cdcl.gw:1674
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
//line cdcl.gw:1685
								mems++
								l = int(mem[c])
								r = int(mem[c-2])
//line cdcl.gw:1686

//line cdcl.gw:1430
								mems++
								for wa, q = lmem[l].watch, 0; wa != c; q, wa = wa, nextWa {
									mems++
									p = int(mem[wa])
//line cdcl.gw:1433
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
//line cdcl.gw:1442
								} else if p == l {
									mems++
									mem[q-2] = uint32(r)
//line cdcl.gw:1444
								} else {
									mems++
									mem[q-3] = uint32(r)
//line cdcl.gw:1446
								}

//line cdcl.gw:1687
								mems += 2
								l = int(mem[c+1])
								r = int(mem[c-3])
//line cdcl.gw:1688

//line cdcl.gw:1430
								mems++
								for wa, q = lmem[l].watch, 0; wa != c; q, wa = wa, nextWa {
									mems++
									p = int(mem[wa])
//line cdcl.gw:1433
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
//line cdcl.gw:1442
								} else if p == l {
									mems++
									mem[q-2] = uint32(r)
//line cdcl.gw:1444
								} else {
									mems++
									mem[q-3] = uint32(r)
//line cdcl.gw:1446
								}

//line cdcl.gw:1689
							}

//line cdcl.gw:1648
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

//line cdcl.gw:687
				if maxCellsUsed > len(mem) {
					grown := make([]uint32, min(memsize, max(2*len(mem), maxCellsUsed)))
					copy(grown, mem)
					mem = grown
				}

//line cdcl.gw:1662
			}
			mems++
			mem[c+learnedSize] = 0

//line cdcl.gw:1696
			if mem[c-5] != 0 {
				panic("sat: 이럴 수는 없다 (bumps)")
			}
			mem[c-1] = uint32(learnedSize)
			mems++
			mem[c] = uint32(lll)
//line cdcl.gw:1701
			mems += 2
			mem[c-2] = uint32(lmem[lll].watch)
//line cdcl.gw:1702
			mems++
			lmem[lll].watch = c
//line cdcl.gw:1703
			if trivialLearning {
				for j, k = 1, jumplev; k != 0; j, k = j+1, k-2 {
					mems += 2
					l = trail[leveldat[k]] ^ 1
//line cdcl.gw:1706
					if j == 1 {
						mems += 3
						mem[c-3] = uint32(lmem[l].watch)
						lmem[l].watch = c
//line cdcl.gw:1708
					}
					mems++
					mem[c+j] = uint32(l)
//line cdcl.gw:1710
				}
			} else {

//line cdcl.gw:1716
				for k, j, jj = 1, 0, 1; k < learnedSize; j++ {
					mems++
					l = learn[j]
//line cdcl.gw:1718
					mems++
					if vmem[l>>1].stamp == curstamp {
						mems++
						r = vmem[l>>1].value
//line cdcl.gw:1721
						if jj != 0 && r >= jumplev {
							mems++
							mem[c+1] = uint32(l)
//line cdcl.gw:1723
							mems += 2
							mem[c-3] = uint32(lmem[l].watch)
//line cdcl.gw:1724
							mems++
							lmem[l].watch = c
//line cdcl.gw:1725
							jj = 0
						} else {
							mems++
							mem[c+k+jj] = uint32(l)
//line cdcl.gw:1728
						}
						k++
					}
				}

//line cdcl.gw:1713
			}

//line cdcl.gw:1627
			prevLearned = c
			if s.proof != nil && learnedSize <= par.LearnSave {
				s.writeProof(mem[c:c+learnedSize], false)
			}

//line cdcl.gw:2326
			mems++
			leveldat[llevel+1] = c
//line cdcl.gw:2327
		}
	}

//line cdcl.gw:2298
	goto learnFull
learnedFull:

//line cdcl.gw:2333
	if recyclePoint != 0 {
		jumplev = 0
	} else {
		jumplev = minjumplev
	}

//line cdcl.gw:2223
	mems++
	k = leveldat[jumplev+2]
//line cdcl.gw:2224
	for eptr > k {
		eptr--
		mems++
		l = trail[eptr]
		v = l >> 1
//line cdcl.gw:2226
		mems += 2
		vmem[v].oldval = vmem[v].value
//line cdcl.gw:2227
		mems++
		vmem[v].value = unset
//line cdcl.gw:2228
		mems++
		lmem[l].reason = 0
//line cdcl.gw:2229
		if eptr < lptr {
			mems++
			if vmem[v].hloc < 0 {

//line cdcl.gw:1075
				mems++
				av = vmem[v].activity
//line cdcl.gw:1076
				h = hn
				hn++
				j = 0
//line cdcl.gw:1077
				if h > 0 {

//line cdcl.gw:1051
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1053
					mems++
					if vmem[u].activity < av {
						for {
							mems++
							heap[h] = u
//line cdcl.gw:1057
							mems++
							vmem[u].hloc = h
//line cdcl.gw:1058
							h = hp
							if h == 0 {
								break
							}
							hp = (h - 1) >> 1
							mems++
							u = heap[hp]
//line cdcl.gw:1064
							mems++
							if vmem[u].activity >= av {
								break
							}
						}
						mems++
						heap[h] = v
//line cdcl.gw:1070
						mems++
						vmem[v].hloc = h
//line cdcl.gw:1071
						j = 1
					}

//line cdcl.gw:1079
				}
				if j == 0 {
					mems += 2
					heap[h] = v
					vmem[v].hloc = h
//line cdcl.gw:1082
				}

//line cdcl.gw:2233
			}
		}
	}
	lptr = eptr
	llevel = jumplev

//line cdcl.gw:2339
	if jumplev == minjumplev {

//line cdcl.gw:2350
		for nextLearned != 0 {
			mems++
			lll = conflictdat[nextLearned+1]
//line cdcl.gw:2352
			mems++
			c = leveldat[nextLearned+1]
//line cdcl.gw:2353
			nextLearned = conflictdat[nextLearned]
			mems++
			vmem[lll>>1].value = llevel + lll&1
			vmem[lll>>1].tloc = eptr
//line cdcl.gw:2355
			mems++
			lmem[lll].reason = c
//line cdcl.gw:2356
			mems++
			trail[eptr] = lll
			eptr++
//line cdcl.gw:2357
		}

//line cdcl.gw:2341
	}

//line cdcl.gw:1192
	varBump *= varBumpFactor
	clauseBump *= clauseBumpFactor

//line cdcl.gw:2343
	if recyclePoint != 0 {

//line cdcl.gw:1873
		mems++
		j = minrange
		sz = asserts + rangedist[j]
//line cdcl.gw:1874
		for sz < budget && j < maxrange {
			j++
			mems++
			sz += rangedist[j]
//line cdcl.gw:1876
		}
		if sz > budget {

//line cdcl.gw:1945
			t = sz - budget
			jj = min(rangedist[j]-t, clauseHeapSize)
			if jj <= 0 {
				j--
			} else {

//line cdcl.gw:1960
				for h, c = 0, firstLearned; h < jj; c = endc + learnedExtra {
					if c >= recyclePoint {
						panic("sat: 이럴 수는 없다 (rangedist1)")
					}
					mems++
					endc = c + int(mem[c-1])
//line cdcl.gw:1965

//line cdcl.gw:1849
					for {
						mems++
						if mem[endc]&signBit == 0 {
							break
						}
						endc++
					}

//line cdcl.gw:1966
					mems++
					if int(mem[c-4]) == j {
						clauseHeap[h] = uint64(mem[c-5])<<32 + uint64(c)
						h++
//line cdcl.gw:1969
					}
				}

//line cdcl.gw:1951

//line cdcl.gw:1973
				for h = jj >> 1; h != 0; {
					q = h + h
					h--
					p = h
//line cdcl.gw:1975
					mems++
					accum = clauseHeap[p]
//line cdcl.gw:1976

//line cdcl.gw:1982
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
//line cdcl.gw:1995
						p, q = q, q+q+2
					}
					mems++
					clauseHeap[p] = accum

//line cdcl.gw:1977
				}

//line cdcl.gw:1952

//line cdcl.gw:2003
				for ; ; c = endc + learnedExtra {
					if c >= recyclePoint {
						panic("sat: 이럴 수는 없다 (rangedist2)")
					}
					mems++
					if int(mem[c-4]) == j {
						mems++
						accum = uint64(mem[c-5])<<32 + uint64(c)
//line cdcl.gw:2010
						mems++
						if accum < clauseHeap[0] {
							mems++
							mem[c-4] = uint32(j + 1)
//line cdcl.gw:2013
							if t--; t == 0 {
								break
							}
						} else {
							mems++
							mem[int(clauseHeap[0]&0xffffffff)-4] = uint32(j + 1)
//line cdcl.gw:2018
							if t--; t == 0 {
								break
							}
							p, q = 0, 2

//line cdcl.gw:1982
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
//line cdcl.gw:1995
								p, q = q, q+q+2
							}
							mems++
							clauseHeap[p] = accum

//line cdcl.gw:2023
						}
					}
					mems++
					endc = c + int(mem[c-1])
//line cdcl.gw:2026

//line cdcl.gw:1849
					for {
						mems++
						if mem[endc]&signBit == 0 {
							break
						}
						endc++
					}

//line cdcl.gw:2027
				}

//line cdcl.gw:1953
			}

//line cdcl.gw:1879
		}
		for k = minrange >> 1; k+k <= maxrange; k++ {
			mems++
			rangedist[k+k] = 0
			rangedist[k+k+1] = 0
//line cdcl.gw:1882
		}
		for h, cc, c = 0, firstLearned, firstLearned; c < maxLearned; c = endc + learnedExtra {

//line cdcl.gw:1893
			mems++
			endc = c + int(mem[c-1])
			jj = endc
//line cdcl.gw:1894
			for {
				mems++
				if mem[endc]&signBit == 0 {
					break
				}
				mems++
				mem[endc] = 0
				endc++
//line cdcl.gw:1900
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
//line cdcl.gw:1909
				mems++
				v = vmem[l>>1].value
//line cdcl.gw:1910
				if v != unset {
					if (v^l)&1 != 0 {
						continue
					}
					break
				}
				mems++
				mem[kk] = uint32(l)
				kk++
//line cdcl.gw:1917
			}
			if k < jj {
				continue
			}
			h++

//line cdcl.gw:2035
			if kk >= cc+2 {
				mems += 3
				mem[cc-1] = uint32(kk - cc)
				mem[cc-5] = mem[c-5]
				cc = kk + learnedExtra
//line cdcl.gw:2037
			} else if kk == cc {
				goto unsat
			} else {
				mems++
				l = int(mem[cc])
//line cdcl.gw:2041
				mems++
				vmem[l>>1].value = l & 1
				vmem[l>>1].tloc = eptr
//line cdcl.gw:2042
				mems++
				trail[eptr] = l
				eptr++
//line cdcl.gw:2043
			}

//line cdcl.gw:1885
		}
		maxLearned = cc
		prevLearned = 0
//line cdcl.gw:1887
		mems++
		mem[maxLearned-learnedExtra] = 0

//line cdcl.gw:2050
		for l = 2; l <= maxLit; l++ {
			mems++
			lmem[l].watch = 0
//line cdcl.gw:2052
		}
		for c = clauseExtra; c < minLearned; c = endc + clauseExtra {
			mems++
			endc = c + int(mem[c-1])
//line cdcl.gw:2055

//line cdcl.gw:2064
			mems++
			l = int(mem[c])
//line cdcl.gw:2065
			mems += 3
			mem[c-2] = uint32(lmem[l].watch)
			lmem[l].watch = c
//line cdcl.gw:2066
			l = int(mem[c+1])
			mems += 3
			mem[c-3] = uint32(lmem[l].watch)
			lmem[l].watch = c

//line cdcl.gw:2056

//line cdcl.gw:1849
			for {
				mems++
				if mem[endc]&signBit == 0 {
					break
				}
				endc++
			}

//line cdcl.gw:2057
		}
		for c = firstLearned; c < maxLearned; c = endc + learnedExtra {
			mems++
			endc = c + int(mem[c-1])
//line cdcl.gw:2060

//line cdcl.gw:2064
			mems++
			l = int(mem[c])
//line cdcl.gw:2065
			mems += 3
			mem[c-2] = uint32(lmem[l].watch)
			lmem[l].watch = c
//line cdcl.gw:2066
			l = int(mem[c+1])
			mems += 3
			mem[c-3] = uint32(lmem[l].watch)
			lmem[l].watch = c

//line cdcl.gw:2061
		}

//line cdcl.gw:1860
		recyclePoint = 0

//line cdcl.gw:2345
		recycleBump += par.RecycleInc
		nextRecycle = min(totalLearned+recycleBump, doomsday)
	}

//line cdcl.gw:2301
	goto startup

//line cdcl.gw:2245
confl:
	if llevel == 0 {
		goto unsat
	}
prepClause:

//line cdcl.gw:1232
	oldptr, jumplev, xnew, clevels = 0, 0, 0, 0

//line cdcl.gw:1289
	if curstamp >= 0xfffffffe {
		for k = 1; k <= vars; k++ {
			mems += 2
			vmem[k].stamp = 0
			levstamp[k+k-2] = 0
//line cdcl.gw:1292
		}
		curstamp = 1
	} else {
		curstamp += 3
	}

//line cdcl.gw:1234
	if c < 0 {

//line cdcl.gw:1273
		mems++
		tl = vmem[ll>>1].tloc
//line cdcl.gw:1274
		mems++
		vmem[ll>>1].stamp = curstamp
//line cdcl.gw:1275
		l = ll

//line cdcl.gw:1035
		v = l >> 1
		mems++
		av = vmem[v].activity + varBump
//line cdcl.gw:1037
		mems++
		vmem[v].activity = av
//line cdcl.gw:1038
		if av >= 1e100 {

//line cdcl.gw:1153
			for vv := 1; vv <= vars; vv++ {
				mems++
				a := vmem[vv].activity
//line cdcl.gw:1155
				if a != 0 {
					mems++
					vmem[vv].activity = max(a*1e-100, tiny)
//line cdcl.gw:1157
				}
			}
			varBump *= 1e-100

//line cdcl.gw:1040
		}
		mems++
		h = vmem[v].hloc
//line cdcl.gw:1042
		if h > 0 {

//line cdcl.gw:1051
			hp = (h - 1) >> 1
			mems++
			u = heap[hp]
//line cdcl.gw:1053
			mems++
			if vmem[u].activity < av {
				for {
					mems++
					heap[h] = u
//line cdcl.gw:1057
					mems++
					vmem[u].hloc = h
//line cdcl.gw:1058
					h = hp
					if h == 0 {
						break
					}
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1064
					mems++
					if vmem[u].activity >= av {
						break
					}
				}
				mems++
				heap[h] = v
//line cdcl.gw:1070
				mems++
				vmem[v].hloc = h
//line cdcl.gw:1071
				j = 1
			}

//line cdcl.gw:1044
		}

//line cdcl.gw:1277
		l = -c
		mems++
		if vmem[l>>1].tloc > tl {
			tl = vmem[l>>1].tloc
		}
		mems++
		vmem[l>>1].stamp = curstamp

//line cdcl.gw:1035
		v = l >> 1
		mems++
		av = vmem[v].activity + varBump
//line cdcl.gw:1037
		mems++
		vmem[v].activity = av
//line cdcl.gw:1038
		if av >= 1e100 {

//line cdcl.gw:1153
			for vv := 1; vv <= vars; vv++ {
				mems++
				a := vmem[vv].activity
//line cdcl.gw:1155
				if a != 0 {
					mems++
					vmem[vv].activity = max(a*1e-100, tiny)
//line cdcl.gw:1157
				}
			}
			varBump *= 1e-100

//line cdcl.gw:1040
		}
		mems++
		h = vmem[v].hloc
//line cdcl.gw:1042
		if h > 0 {

//line cdcl.gw:1051
			hp = (h - 1) >> 1
			mems++
			u = heap[hp]
//line cdcl.gw:1053
			mems++
			if vmem[u].activity < av {
				for {
					mems++
					heap[h] = u
//line cdcl.gw:1057
					mems++
					vmem[u].hloc = h
//line cdcl.gw:1058
					h = hp
					if h == 0 {
						break
					}
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1064
					mems++
					if vmem[u].activity >= av {
						break
					}
				}
				mems++
				heap[h] = v
//line cdcl.gw:1070
				mems++
				vmem[v].hloc = h
//line cdcl.gw:1071
				j = 1
			}

//line cdcl.gw:1044
		}

//line cdcl.gw:1284
		xnew = 1

//line cdcl.gw:1236
	} else {

//line cdcl.gw:1255
		tl, xnew = 0, -1
		if c >= firstLearned && c < maxLearned {

//line cdcl.gw:1165
			mems++
			ac = math.Float32frombits(mem[c-5]) + clauseBump
//line cdcl.gw:1166
			mems++
			mem[c-5] = math.Float32bits(ac)
//line cdcl.gw:1167
			if ac >= 1e20 {

//line cdcl.gw:1172
				for c2 := firstLearned; c2 < maxLearned; {
					mems++
					e2 := c2 + int(mem[c2-1])
//line cdcl.gw:1174
					mems++
					a := float64(math.Float32frombits(mem[c2-5]))
//line cdcl.gw:1175
					if a != 0 {
						mems++
						mem[c2-5] = math.Float32bits(float32(max(a*1e-20, singleTiny)))
//line cdcl.gw:1177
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

//line cdcl.gw:1169
			}

//line cdcl.gw:1258
		}
		mems++
		sz = int(mem[c-1])
//line cdcl.gw:1260
		for k = c + sz - 1; k >= c; k-- {
			mems++
			l = int(mem[k]) ^ 1
//line cdcl.gw:1262
			j = vmem[l>>1].tloc
			if j > tl {
				tl = j
			}

//line cdcl.gw:1361
			mems++
			jj = vmem[l>>1].value &^ 1
//line cdcl.gw:1362
			mems++
			vmem[l>>1].stamp = curstamp

//line cdcl.gw:1035
			v = l >> 1
			mems++
			av = vmem[v].activity + varBump
//line cdcl.gw:1037
			mems++
			vmem[v].activity = av
//line cdcl.gw:1038
			if av >= 1e100 {

//line cdcl.gw:1153
				for vv := 1; vv <= vars; vv++ {
					mems++
					a := vmem[vv].activity
//line cdcl.gw:1155
					if a != 0 {
						mems++
						vmem[vv].activity = max(a*1e-100, tiny)
//line cdcl.gw:1157
					}
				}
				varBump *= 1e-100

//line cdcl.gw:1040
			}
			mems++
			h = vmem[v].hloc
//line cdcl.gw:1042
			if h > 0 {

//line cdcl.gw:1051
				hp = (h - 1) >> 1
				mems++
				u = heap[hp]
//line cdcl.gw:1053
				mems++
				if vmem[u].activity < av {
					for {
						mems++
						heap[h] = u
//line cdcl.gw:1057
						mems++
						vmem[u].hloc = h
//line cdcl.gw:1058
						h = hp
						if h == 0 {
							break
						}
						hp = (h - 1) >> 1
						mems++
						u = heap[hp]
//line cdcl.gw:1064
						mems++
						if vmem[u].activity >= av {
							break
						}
					}
					mems++
					heap[h] = v
//line cdcl.gw:1070
					mems++
					vmem[v].hloc = h
//line cdcl.gw:1071
					j = 1
				}

//line cdcl.gw:1044
			}

//line cdcl.gw:1364
			if jj >= llevel {
				xnew++
			} else {
				if jj > jumplev {
					jumplev = jj
				}
				mems++
				learn[oldptr] = l ^ 1
				oldptr++
//line cdcl.gw:1371
				mems++
				if levstamp[jj] < curstamp {
					mems++
					levstamp[jj] = curstamp
					clevels++
//line cdcl.gw:1374
				} else if levstamp[jj] == curstamp {
					mems++
					levstamp[jj] = curstamp + 1
//line cdcl.gw:1376
				}
			}

//line cdcl.gw:1267
		}

//line cdcl.gw:1238
	}

//line cdcl.gw:1318
	for xnew != 0 {
		for {
			mems++
			l = trail[tl]
			tl--
//line cdcl.gw:1321
			mems++
			if vmem[l>>1].stamp == curstamp {
				break
			}
		}
		xnew--

//line cdcl.gw:1331
		mems++
		c = lmem[l].reason
//line cdcl.gw:1332
		if c < 0 {
			l = -c
			mems++
			if vmem[l>>1].stamp != curstamp {

//line cdcl.gw:1361
				mems++
				jj = vmem[l>>1].value &^ 1
//line cdcl.gw:1362
				mems++
				vmem[l>>1].stamp = curstamp

//line cdcl.gw:1035
				v = l >> 1
				mems++
				av = vmem[v].activity + varBump
//line cdcl.gw:1037
				mems++
				vmem[v].activity = av
//line cdcl.gw:1038
				if av >= 1e100 {

//line cdcl.gw:1153
					for vv := 1; vv <= vars; vv++ {
						mems++
						a := vmem[vv].activity
//line cdcl.gw:1155
						if a != 0 {
							mems++
							vmem[vv].activity = max(a*1e-100, tiny)
//line cdcl.gw:1157
						}
					}
					varBump *= 1e-100

//line cdcl.gw:1040
				}
				mems++
				h = vmem[v].hloc
//line cdcl.gw:1042
				if h > 0 {

//line cdcl.gw:1051
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1053
					mems++
					if vmem[u].activity < av {
						for {
							mems++
							heap[h] = u
//line cdcl.gw:1057
							mems++
							vmem[u].hloc = h
//line cdcl.gw:1058
							h = hp
							if h == 0 {
								break
							}
							hp = (h - 1) >> 1
							mems++
							u = heap[hp]
//line cdcl.gw:1064
							mems++
							if vmem[u].activity >= av {
								break
							}
						}
						mems++
						heap[h] = v
//line cdcl.gw:1070
						mems++
						vmem[v].hloc = h
//line cdcl.gw:1071
						j = 1
					}

//line cdcl.gw:1044
				}

//line cdcl.gw:1364
				if jj >= llevel {
					xnew++
				} else {
					if jj > jumplev {
						jumplev = jj
					}
					mems++
					learn[oldptr] = l ^ 1
					oldptr++
//line cdcl.gw:1371
					mems++
					if levstamp[jj] < curstamp {
						mems++
						levstamp[jj] = curstamp
						clevels++
//line cdcl.gw:1374
					} else if levstamp[jj] == curstamp {
						mems++
						levstamp[jj] = curstamp + 1
//line cdcl.gw:1376
					}
				}

//line cdcl.gw:1337
			}
		} else if c != 0 {
			if c >= firstLearned {

//line cdcl.gw:1165
				mems++
				ac = math.Float32frombits(mem[c-5]) + clauseBump
//line cdcl.gw:1166
				mems++
				mem[c-5] = math.Float32bits(ac)
//line cdcl.gw:1167
				if ac >= 1e20 {

//line cdcl.gw:1172
					for c2 := firstLearned; c2 < maxLearned; {
						mems++
						e2 := c2 + int(mem[c2-1])
//line cdcl.gw:1174
						mems++
						a := float64(math.Float32frombits(mem[c2-5]))
//line cdcl.gw:1175
						if a != 0 {
							mems++
							mem[c2-5] = math.Float32bits(float32(max(a*1e-20, singleTiny)))
//line cdcl.gw:1177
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

//line cdcl.gw:1169
				}

//line cdcl.gw:1341
			}
			mems++
			sz = int(mem[c-1])
//line cdcl.gw:1343
			for k = c + sz - 1; k > c; k-- {
				mems++
				l = int(mem[k]) ^ 1
//line cdcl.gw:1345
				mems++
				if vmem[l>>1].stamp != curstamp {

//line cdcl.gw:1361
					mems++
					jj = vmem[l>>1].value &^ 1
//line cdcl.gw:1362
					mems++
					vmem[l>>1].stamp = curstamp

//line cdcl.gw:1035
					v = l >> 1
					mems++
					av = vmem[v].activity + varBump
//line cdcl.gw:1037
					mems++
					vmem[v].activity = av
//line cdcl.gw:1038
					if av >= 1e100 {

//line cdcl.gw:1153
						for vv := 1; vv <= vars; vv++ {
							mems++
							a := vmem[vv].activity
//line cdcl.gw:1155
							if a != 0 {
								mems++
								vmem[vv].activity = max(a*1e-100, tiny)
//line cdcl.gw:1157
							}
						}
						varBump *= 1e-100

//line cdcl.gw:1040
					}
					mems++
					h = vmem[v].hloc
//line cdcl.gw:1042
					if h > 0 {

//line cdcl.gw:1051
						hp = (h - 1) >> 1
						mems++
						u = heap[hp]
//line cdcl.gw:1053
						mems++
						if vmem[u].activity < av {
							for {
								mems++
								heap[h] = u
//line cdcl.gw:1057
								mems++
								vmem[u].hloc = h
//line cdcl.gw:1058
								h = hp
								if h == 0 {
									break
								}
								hp = (h - 1) >> 1
								mems++
								u = heap[hp]
//line cdcl.gw:1064
								mems++
								if vmem[u].activity >= av {
									break
								}
							}
							mems++
							heap[h] = v
//line cdcl.gw:1070
							mems++
							vmem[v].hloc = h
//line cdcl.gw:1071
							j = 1
						}

//line cdcl.gw:1044
					}

//line cdcl.gw:1364
					if jj >= llevel {
						xnew++
					} else {
						if jj > jumplev {
							jumplev = jj
						}
						mems++
						learn[oldptr] = l ^ 1
						oldptr++
//line cdcl.gw:1371
						mems++
						if levstamp[jj] < curstamp {
							mems++
							levstamp[jj] = curstamp
							clevels++
//line cdcl.gw:1374
						} else if levstamp[jj] == curstamp {
							mems++
							levstamp[jj] = curstamp + 1
//line cdcl.gw:1376
						}
					}

//line cdcl.gw:1348
				}
			}
			if xnew+oldptr+1 < sz && xnew != 0 {

//line cdcl.gw:1402
				l = int(mem[c])
				mems++
				sz--
				mem[c-1] = uint32(sz)
				subsumptions++
//line cdcl.gw:1404
				if s.proof != nil && sz <= par.LearnSave {
					s.writeProof(mem[c+1:c+sz+1], true)
				}
				mems++
				r = int(mem[c-2])

//line cdcl.gw:1430
				mems++
				for wa, q = lmem[l].watch, 0; wa != c; q, wa = wa, nextWa {
					mems++
					p = int(mem[wa])
//line cdcl.gw:1433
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
//line cdcl.gw:1442
				} else if p == l {
					mems++
					mem[q-2] = uint32(r)
//line cdcl.gw:1444
				} else {
					mems++
					mem[q-3] = uint32(r)
//line cdcl.gw:1446
				}

//line cdcl.gw:1409
				mems++
				ll = int(mem[c+sz])
//line cdcl.gw:1410
				for lll, k = ll, c+sz; ; k-- {
					mems++
					r = vmem[lll>>1].value &^ 1
//line cdcl.gw:1412
					if r == llevel {
						break
					}
					mems++
					lll = int(mem[k-1])
//line cdcl.gw:1416
				}
				if k == c+1 {
					panic("sat: 이럴 수는 없다 (on-the-fly subsumption)")
				}
				if lll != ll {
					mems++
					mem[k] = uint32(ll)
//line cdcl.gw:1422
				}
				mems += 2
				mem[c+sz] = uint32(l) + signBit
				mem[c] = uint32(lll)
//line cdcl.gw:1424
				mems += 3
				mem[c-2] = uint32(lmem[lll].watch)
				lmem[lll].watch = c

//line cdcl.gw:1352
			}
		}

//line cdcl.gw:1328
	}

//line cdcl.gw:1240
	for {
		mems++
		l = trail[tl]
		tl--
//line cdcl.gw:1242
		mems++
		if vmem[l>>1].stamp == curstamp {
			break
		}
	}
	lll = l ^ 1

//line cdcl.gw:2251

//line cdcl.gw:1468
	learnedSize = oldptr + 1
	cellsPrelearned += float64(learnedSize)
	prelearnedSize = learnedSize
//line cdcl.gw:1470
	for kk = 0; kk < oldptr; kk++ {
		mems++
		l = learn[kk] ^ 1
//line cdcl.gw:1472
		mems += 2
		st = levstamp[vmem[l>>1].value&^1]
//line cdcl.gw:1473
		if st < curstamp+1 {
			continue
		}

//line cdcl.gw:1491
		if stackptr != 0 {
			panic("sat: 이럴 수는 없다 (stack)")
		}
	test:
		ll = l
		mems++
		if vmem[l>>1].value&^1 == 0 {
			goto isRed
		}
		mems++
		c = lmem[l].reason
//line cdcl.gw:1501
		if c == 0 {
			goto clearStack
		}
		if c < 0 {

//line cdcl.gw:1520
			l = -c ^ 1
			mems++
			st = vmem[l>>1].stamp
//line cdcl.gw:1522
			if st >= curstamp {
				if st == curstamp+2 {
					goto clearStack
				}
			} else {
				mems++
				stack[stackptr] = ll
				stackptr++
//line cdcl.gw:1528
				goto test
			}
			goto isRed

//line cdcl.gw:1506
		}
		mems++
		k = c + int(mem[c-1]) - 1

//line cdcl.gw:1537
	scan:
		if k <= c {
			goto isRed
		}
		mems += 2
		l = int(mem[k]) ^ 1
		st = vmem[l>>1].stamp
//line cdcl.gw:1542
		if st >= curstamp {
			if st == curstamp+2 {
				goto clearStack
			}
			goto next
		}
		mems++
		st = vmem[l>>1].value &^ 1
//line cdcl.gw:1549
		if st == 0 {
			goto next
		}
		mems++
		st = levstamp[st]
//line cdcl.gw:1553
		if st < curstamp {
			mems++
			vmem[l>>1].stamp = curstamp + 2
//line cdcl.gw:1555
			goto clearStack
		}
		mems++
		stack[stackptr] = k
		stack[stackptr+1] = ll
		stackptr += 2
//line cdcl.gw:1558
		goto test
	next:
		k--
		goto scan

//line cdcl.gw:1568
	isRed:
		mems++
		vmem[ll>>1].stamp = curstamp + 1
//line cdcl.gw:1570
		if stackptr != 0 {
			mems += 2
			stackptr--
			ll = stack[stackptr]
			c = lmem[ll].reason
//line cdcl.gw:1572
			if c < 0 {
				goto isRed
			}
			mems++
			stackptr--
			k = stack[stackptr]
//line cdcl.gw:1576
			goto next
		}
		goto redundant

//line cdcl.gw:1586
	clearStack:
		if stackptr != 0 {
			mems++
			vmem[ll>>1].stamp = curstamp + 2
//line cdcl.gw:1589
			mems++
			stackptr--
			ll = stack[stackptr]
//line cdcl.gw:1590
			mems++
			c = lmem[ll].reason
//line cdcl.gw:1591
			if c > 0 {
				stackptr--
			}
			goto clearStack
		}

//line cdcl.gw:1477
		continue
	redundant:
		learnedSize--
	}

//line cdcl.gw:1603
	if learnedSize <= (jumplev>>1)+par.TrivialLimit {
		trivialLearning = false
	} else {
		trivialLearning = true
		clevels = jumplev >> 1
		learnedSize = clevels + 1
		trivials++
//line cdcl.gw:1608
	}
	cellsLearned += float64(learnedSize)
	totalLearned++

//line cdcl.gw:2252
	if fullRun {
		goto storeClause
	}

//line cdcl.gw:2223
	mems++
	k = leveldat[jumplev+2]
//line cdcl.gw:2224
	for eptr > k {
		eptr--
		mems++
		l = trail[eptr]
		v = l >> 1
//line cdcl.gw:2226
		mems += 2
		vmem[v].oldval = vmem[v].value
//line cdcl.gw:2227
		mems++
		vmem[v].value = unset
//line cdcl.gw:2228
		mems++
		lmem[l].reason = 0
//line cdcl.gw:2229
		if eptr < lptr {
			mems++
			if vmem[v].hloc < 0 {

//line cdcl.gw:1075
				mems++
				av = vmem[v].activity
//line cdcl.gw:1076
				h = hn
				hn++
				j = 0
//line cdcl.gw:1077
				if h > 0 {

//line cdcl.gw:1051
					hp = (h - 1) >> 1
					mems++
					u = heap[hp]
//line cdcl.gw:1053
					mems++
					if vmem[u].activity < av {
						for {
							mems++
							heap[h] = u
//line cdcl.gw:1057
							mems++
							vmem[u].hloc = h
//line cdcl.gw:1058
							h = hp
							if h == 0 {
								break
							}
							hp = (h - 1) >> 1
							mems++
							u = heap[hp]
//line cdcl.gw:1064
							mems++
							if vmem[u].activity >= av {
								break
							}
						}
						mems++
						heap[h] = v
//line cdcl.gw:1070
						mems++
						vmem[v].hloc = h
//line cdcl.gw:1071
						j = 1
					}

//line cdcl.gw:1079
				}
				if j == 0 {
					mems += 2
					heap[h] = v
					vmem[v].hloc = h
//line cdcl.gw:1082
				}

//line cdcl.gw:2233
			}
		}
	}
	lptr = eptr
	llevel = jumplev

//line cdcl.gw:2256
	if learnedSize > 1 {

//line cdcl.gw:1640
		if prevLearned != 0 {
			mems++
			l = int(mem[prevLearned])
//line cdcl.gw:1642
			if !trivialLearning {
				mems++
				if lmem[l].reason == 0 {
					mems++
					if vmem[l>>1].value == unset {

//line cdcl.gw:1671
						mems++
						for k, q = int(mem[prevLearned-1])-1, learnedSize; q != 0 && k >= q; k-- {
							mems += 2
							l = int(mem[prevLearned+k])
							r = vmem[l>>1].value &^ 1
//line cdcl.gw:1674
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
//line cdcl.gw:1685
							mems++
							l = int(mem[c])
							r = int(mem[c-2])
//line cdcl.gw:1686

//line cdcl.gw:1430
							mems++
							for wa, q = lmem[l].watch, 0; wa != c; q, wa = wa, nextWa {
								mems++
								p = int(mem[wa])
//line cdcl.gw:1433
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
//line cdcl.gw:1442
							} else if p == l {
								mems++
								mem[q-2] = uint32(r)
//line cdcl.gw:1444
							} else {
								mems++
								mem[q-3] = uint32(r)
//line cdcl.gw:1446
							}

//line cdcl.gw:1687
							mems += 2
							l = int(mem[c+1])
							r = int(mem[c-3])
//line cdcl.gw:1688

//line cdcl.gw:1430
							mems++
							for wa, q = lmem[l].watch, 0; wa != c; q, wa = wa, nextWa {
								mems++
								p = int(mem[wa])
//line cdcl.gw:1433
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
//line cdcl.gw:1442
							} else if p == l {
								mems++
								mem[q-2] = uint32(r)
//line cdcl.gw:1444
							} else {
								mems++
								mem[q-3] = uint32(r)
//line cdcl.gw:1446
							}

//line cdcl.gw:1689
						}

//line cdcl.gw:1648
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

//line cdcl.gw:687
			if maxCellsUsed > len(mem) {
				grown := make([]uint32, min(memsize, max(2*len(mem), maxCellsUsed)))
				copy(grown, mem)
				mem = grown
			}

//line cdcl.gw:1662
		}
		mems++
		mem[c+learnedSize] = 0

//line cdcl.gw:1696
		if mem[c-5] != 0 {
			panic("sat: 이럴 수는 없다 (bumps)")
		}
		mem[c-1] = uint32(learnedSize)
		mems++
		mem[c] = uint32(lll)
//line cdcl.gw:1701
		mems += 2
		mem[c-2] = uint32(lmem[lll].watch)
//line cdcl.gw:1702
		mems++
		lmem[lll].watch = c
//line cdcl.gw:1703
		if trivialLearning {
			for j, k = 1, jumplev; k != 0; j, k = j+1, k-2 {
				mems += 2
				l = trail[leveldat[k]] ^ 1
//line cdcl.gw:1706
				if j == 1 {
					mems += 3
					mem[c-3] = uint32(lmem[l].watch)
					lmem[l].watch = c
//line cdcl.gw:1708
				}
				mems++
				mem[c+j] = uint32(l)
//line cdcl.gw:1710
			}
		} else {

//line cdcl.gw:1716
			for k, j, jj = 1, 0, 1; k < learnedSize; j++ {
				mems++
				l = learn[j]
//line cdcl.gw:1718
				mems++
				if vmem[l>>1].stamp == curstamp {
					mems++
					r = vmem[l>>1].value
//line cdcl.gw:1721
					if jj != 0 && r >= jumplev {
						mems++
						mem[c+1] = uint32(l)
//line cdcl.gw:1723
						mems += 2
						mem[c-3] = uint32(lmem[l].watch)
//line cdcl.gw:1724
						mems++
						lmem[l].watch = c
//line cdcl.gw:1725
						jj = 0
					} else {
						mems++
						mem[c+k+jj] = uint32(l)
//line cdcl.gw:1728
					}
					k++
				}
			}

//line cdcl.gw:1713
		}

//line cdcl.gw:1627
		prevLearned = c
		if s.proof != nil && learnedSize <= par.LearnSave {
			s.writeProof(mem[c:c+learnedSize], false)
		}

//line cdcl.gw:2258
		mems++
		lmem[lll].reason = c
//line cdcl.gw:2259
	} else if s.proof != nil {
		s.writeProof([]uint32{uint32(lll)}, false)
	}
	mems++
	vmem[lll>>1].value = llevel + lll&1
	vmem[lll>>1].tloc = eptr
//line cdcl.gw:2263
	mems++
	trail[eptr] = lll
	eptr++
//line cdcl.gw:2264
	agility -= agility >> 13
	agility += 1 << 19

//line cdcl.gw:1192
	varBump *= varBumpFactor
	clauseBump *= clauseBumpFactor

//line cdcl.gw:2267
	goto proceed

//line cdcl.gw:373
unsat:
	status, unsatisfiable = Unsat, true
	goto allDone
failed:

//line cdcl.gw:1289
	if curstamp >= 0xfffffffe {
		for k = 1; k <= vars; k++ {
			mems += 2
			vmem[k].stamp = 0
			levstamp[k+k-2] = 0
//line cdcl.gw:1292
		}
		curstamp = 1
	} else {
		curstamp += 3
	}

//line cdcl.gw:2513
	mems++
	vmem[l>>1].stamp = curstamp
//line cdcl.gw:2514
	if llevel != 0 {
		mems++
		t = leveldat[2]
//line cdcl.gw:2516
		for j = eptr - 1; j >= t; j-- {
			mems++
			ll = trail[j]
//line cdcl.gw:2518
			mems++
			if vmem[ll>>1].stamp != curstamp {
				continue
			}

//line cdcl.gw:2530
			mems++
			c = lmem[ll].reason
//line cdcl.gw:2531
			if c == 0 {
				mems++
				vmem[ll>>1].stamp = curstamp + 1
//line cdcl.gw:2533
			} else if c < 0 {
				lll = -c

//line cdcl.gw:2545
				mems++
				if vmem[lll>>1].value&^1 != 0 {
					mems++
					vmem[lll>>1].stamp = curstamp
//line cdcl.gw:2548
				}

//line cdcl.gw:2536
			} else {
				mems++
				sz = int(mem[c-1])
//line cdcl.gw:2538
				for k = c + sz - 1; k > c; k-- {
					mems++
					lll = int(mem[k])
//line cdcl.gw:2540

//line cdcl.gw:2545
					mems++
					if vmem[lll>>1].value&^1 != 0 {
						mems++
						vmem[lll>>1].stamp = curstamp
//line cdcl.gw:2548
					}

//line cdcl.gw:2541
				}
			}

//line cdcl.gw:2523
		}
	}

//line cdcl.gw:2554
	for i = 0; i < len(asm); i++ {
		u = int(asm[i])
		v = u >> 1
//line cdcl.gw:2556
		mems++
		if u == l {
			l = 0
		} else if vmem[v].stamp == curstamp+1 && (vmem[v].value^u)&1 == 0 {
			mems++
			vmem[v].stamp = curstamp + 2
//line cdcl.gw:2561
		} else {
			continue
		}
		s.failed = append(s.failed, Lit(u))
	}

//line cdcl.gw:378
	status = Unsat
	goto allDone
satisfied:
	status = Sat

//line cdcl.gw:458
	s.model = make([]Lit, vars)
	s.truth = make([]bool, vars+1)
	for k = 0; k < vars; k++ {
		mems++
		s.model[k] = Lit(trail[k])
//line cdcl.gw:462
		s.truth[trail[k]>>1] = trail[k]&1 == 0
	}

//line cdcl.gw:383
allDone:

//line cdcl.gw:466
	if status != Sat {
		s.model, s.truth = nil, nil
	}
	s.stats = Stats{IMems: imems, Mems: mems, Bytes: bytes, Nodes: nodes,
		Learned: totalLearned - learnedBase, CellsPrelearned: cellsPrelearned, CellsLearned: cellsLearned,
		MemCells: maxCellsUsed, Trivials: trivials, Discards: discards,
		Subsumptions: subsumptions, Restarts: actualRestarts}

//line cdcl.gw:385

//line cdcl.gw:2623
	if err == ErrMemory {
		s.state = nil
	} else {
		s.state = &cdclState{key: key, unsat: unsatisfiable, rng: rng,
			vars: vars, clauses: clauses, cells: cells, bytes: bytes,

//line cdcl.gw:2633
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

//line cdcl.gw:2629
		}
	}

//line cdcl.gw:386
	return status, err
}

//line cdcl.gw:2439
func (s *Solver) Failed() []Lit { return slices.Clone(s.failed) }
