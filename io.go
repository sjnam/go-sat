//line io.gw:25
package sat

import (
	"bufio"
	"fmt"
	"io"
	"strconv"
)

//line io.gw:45
type ParseError struct {
	Line int    // the offending line, counting from 1
	Msg  string // what's wrong with it
}

//line io.gw:51
func (e *ParseError) Error() string {
	return fmt.Sprintf("sat: line %d: %s", e.Line, e.Msg)
}

//line io.gw:100
func (s *Solver) ReadKnuth(r io.Reader) error {
	sc := bufio.NewScanner(r)
	sc.Buffer(nil, 1<<30)
	line := 0
lines:
	for sc.Scan() {
		line++
		buf := sc.Bytes()
		s.beginClause()
		for j := 0; ; {
			for j < len(buf) && buf[j] == ' ' {
				j++
			}
			if j == len(buf) {
				break
			}

//line io.gw:133
			if buf[j] < ' ' || buf[j] > '~' {
				return &ParseError{line, fmt.Sprintf("illegal character %#02x", buf[j])}
			}
			neg := buf[j] == '~'
			if neg {
				j++
			}
			i := j
			for j < len(buf) && buf[j] > ' ' && buf[j] <= '~' {
				j++
			}
			if i == j {
				s.cells = s.cells[:s.start]
				continue lines
			}

//line io.gw:156
			if buf[i] == '~' {
				return &ParseError{line, fmt.Sprintf("the name %q begins with ~", buf[i:j])}
			}
			v, ok := s.index[string(buf[i:j])]
			if !ok {
				v = s.Lookup(string(buf[i:j])).Var()
			}
			l := Pos(v)
			if neg {
				l = l.Not()
			}

//line io.gw:117
			if !s.addLit(l) {
				continue lines
			}
		}
		if len(s.cells) > s.start {
			s.endClause()
		}
	}
	return sc.Err()
}

//line io.gw:205
func (s *Solver) ReadDIMACS(r io.Reader) error {
	sc := bufio.NewScanner(r)
	sc.Buffer(nil, 1<<30)
	var dimacs []int
	open, dead := false, false
	line := 0
lines:
	for sc.Scan() {
		line++
		buf := sc.Bytes()

//line io.gw:230
		j := 0
		for j < len(buf) && (buf[j] == ' ' || buf[j] == '\t') {
			j++
		}
		switch {
		case j == len(buf) || buf[j] == 'c':
			continue
		case buf[j] == '%':
			break lines
		case buf[j] == 'p':

//line io.gw:257
			if dimacs != nil {
				return &ParseError{line, "there are two p cnf lines"}
			}
			var n, m int
			_, err := fmt.Sscanf(string(buf[j:]), "p cnf %d %d", &n, &m)
			if err != nil || n < 0 || n > maxVar || m < 0 {
				return &ParseError{line, "the problem line should be `p cnf <variables> <clauses>'"}
			}
			dimacs = make([]int, n+1)

//line io.gw:241
			continue
		case dimacs == nil:
			return &ParseError{line, "a clause precedes the p cnf line"}
		}
		for {
			for j < len(buf) && (buf[j] == ' ' || buf[j] == '\t') {
				j++
			}
			if j == len(buf) {
				break
			}

//line io.gw:273
			neg := buf[j] == '-'
			if neg {
				j++
			}
			i, x := j, 0
			for j < len(buf) && '0' <= buf[j] && buf[j] <= '9' && x <= maxVar {
				x = x*10 + int(buf[j]-'0')
				j++
			}
			if i == j || (j < len(buf) && buf[j] != ' ' && buf[j] != '\t') {
				return &ParseError{line, "something is not an integer"}
			}
			if x >= len(dimacs) {
				return &ParseError{line, fmt.Sprintf("variable %d exceeds the %d of the p cnf line", x, len(dimacs)-1)}
			}

//line io.gw:253

//line io.gw:295
			if !open {
				s.beginClause()
				open, dead = true, false
			}
			if x == 0 {
				if !dead {
					s.endClause()
				}
				open = false
				continue
			}
			if dead {
				continue
			}
			if dimacs[x] == 0 {
				dimacs[x] = s.Lookup(strconv.Itoa(x)).Var()
			}
			l := Pos(dimacs[x])
			if neg {
				l = l.Not()
			}
			dead = !s.addLit(l)

//line io.gw:254
		}

//line io.gw:216
	}
	if err := sc.Err(); err != nil {
		return err
	}
	if open && !dead {
		s.endClause()
	}
	return nil
}
