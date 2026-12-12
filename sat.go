//line sat.gw:71
package sat

import (
	"fmt"
	"io"
	"iter"
	"strconv"
)

//line sat.gw:95
type Lit uint32

//line sat.gw:132
type Solver struct {

//line sat.gw:143
	names []string       // |names[v]| is the name of variable |v|
	index map[string]int // from names to variable numbers

//line sat.gw:164
	cells []Lit // the literals of all clauses accepted
	start int   // where the current clause begins in |cells|

//line sat.gw:174
	stamp  []int // $\pm$|serial| if the variable is in clause |serial|
	serial int   // the number of clauses begun so far

//line sat.gw:188
	clauses  int  // the number of clauses accepted
	unaries  int  // how many of them have one literal
	binaries int  // how many have two
	empty    bool // have we been given an empty clause?

//line sat.gw:200
	Params Params     // parameters that govern the solving
	stats  Stats      // statistics of the last solve
	model  []Lit      // the solution it found, in trail order
	truth  []bool     // |truth[v]| is the value of |v| in that solution
	failed []Lit      // the assumptions that made it unsatisfiable
	state  *cdclState // what we keep between solves, or nil
	proof  io.Writer  // where to write learned clauses, or nil

	trace func(level int, trail []Lit) // called before each decision, or nil

//line sat.gw:216
	SimplifyParams SimplifyParams // parameters of the preprocessor
	simpStats      SimplifyStats  // statistics of the last preprocessing
	pre            *preprocessed  // the result of preprocessing, or nil

//line sat.gw:134
}

//line sat.gw:156
const (
	firstLit Lit = 1 << 31   // marks the first literal of a clause
	maxVar       = 1<<30 - 1 // the largest variable number
)

//line sat.gw:100
func Pos(v int) Lit { return Lit(v) << 1 }

func Neg(v int) Lit { return Lit(v)<<1 | 1 }

//line sat.gw:108
func (l Lit) Var() int { return int(l >> 1) }

func (l Lit) Not() Lit { return l ^ 1 }

func (l Lit) IsNeg() bool { return l&1 != 0 }

//line sat.gw:224
func New() *Solver {
	return &Solver{names: []string{""}, stamp: []int{0}, index: map[string]int{},
		Params: defaultParams, SimplifyParams: defaultSimplifyParams}
}

//line sat.gw:234
func (s *Solver) NewVar() Lit {
	v := len(s.names)
	if v > maxVar {
		panic("sat: too many variables")
	}
	s.names = append(s.names, "")
	s.stamp = append(s.stamp, 0)
	return Pos(v)
}

//line sat.gw:248
func (s *Solver) Lookup(name string) Lit {
	if v, ok := s.index[name]; ok {
		return Pos(v)
	}

//line sat.gw:266
	if name == "" || name[0] == '~' {
		panic(fmt.Sprintf("sat: unusable name %q", name))
	}
	for i := 0; i < len(name); i++ {
		if name[i] <= ' ' || name[i] > '~' {
			panic(fmt.Sprintf("sat: unusable name %q", name))
		}
	}

//line sat.gw:253
	l := s.NewVar()
	s.names[l.Var()] = name
	s.index[name] = l.Var()
	return l
}

//line sat.gw:279
func (s *Solver) NumVars() int { return len(s.names) - 1 }

func (s *Solver) NumClauses() int { return s.clauses }

func (s *Solver) NumLiterals() int { return len(s.cells) }

//line sat.gw:290
func (s *Solver) Name(v int) string {
	if s.names[v] == "" {
		return "#" + strconv.Itoa(v)
	}
	return s.names[v]
}

func (s *Solver) LitName(l Lit) string {
	if l.IsNeg() {
		return "~" + s.Name(l.Var())
	}
	return s.Name(l.Var())
}

//line sat.gw:324
func (s *Solver) beginClause() {
	s.pre = nil
	s.serial++
	s.start = len(s.cells)
}

//line sat.gw:342
func (s *Solver) addLit(l Lit) bool {
	v := l.Var()
	if st := s.stamp[v]; st == s.serial || st == -s.serial {
		if (st > 0) == l.IsNeg() {
			s.cells = s.cells[:s.start]
			return false
		}
		return true
	}

//line sat.gw:356
	if l.IsNeg() {
		s.stamp[v] = -s.serial
	} else {
		s.stamp[v] = s.serial
	}
	if len(s.cells) == s.start {
		l |= firstLit
	}
	s.cells = append(s.cells, l)

//line sat.gw:352
	return true
}

//line sat.gw:369
func (s *Solver) endClause() {
	switch len(s.cells) - s.start {
	case 0:
		s.empty = true
		return
	case 1:
		s.unaries++
	case 2:
		s.binaries++
	}
	s.clauses++
}

//line sat.gw:388
func (s *Solver) AddClause(lits ...Lit) {
	s.beginClause()
	for _, l := range lits {

//line sat.gw:404
		if v := l.Var(); v == 0 || v >= len(s.names) {
			panic(fmt.Sprintf("sat: literal %d of a nonexistent variable", uint32(l)))
		}

//line sat.gw:392
		if !s.addLit(l) {
			return
		}
	}
	s.endClause()
}

//line sat.gw:413
func (s *Solver) Clauses() iter.Seq[[]Lit] {
	return func(yield func([]Lit) bool) {
		for i := 0; i < len(s.cells); {
			j := i + 1
			for j < len(s.cells) && s.cells[j]&firstLit == 0 {
				j++
			}
			c := make([]Lit, j-i)
			for k := range c {
				c[k] = s.cells[i+k] &^ firstLit
			}
			if !yield(c) {
				return
			}
			i = j
		}
	}
}
