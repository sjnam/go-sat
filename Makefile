# The SAT package is a literate program. Only the .gw files are sources; every .go
# and .pdf file is generated from them. `make` tangles the .gw files into Go and
# builds the package, and `make pdf` typesets them.
#
# The .go files of the library itself are nevertheless kept in the repository, and
# `make clean` leaves them alone, because we can't ask people to install GWEB when
# all they want is to import this package with `go get`.
#
#   sat.gw       literals, the face of the solver, and the storing of clauses
#   io.gw        reading clauses in Knuth's format and in DIMACS format
#   cdcl.gw      the heart of SAT13 (Algorithm 7.2.2.2C)
#   simplify.gw  SAT12's preprocessing, and SAT12-ERP's restoration of solutions
#
# The examples are literate programs too.
#
#   waerden.gw  van der Waerden numbers
#   queens.gw   the n queens problem: find one solution, or count them all
#   sudoku.gw   solve a sudoku, and prove that its solution is unique
#   life.gw     run the Game of Life in reverse, to find ancestors
#   factor.gw   run a multiplier circuit in reverse, to find factors
#   hamsat.gw   find Hamiltonian cycles by adding cutset clauses
#
# Knuth's original CWEB programs aren't kept here, because the copies would have to
# be revised whenever he revises the originals. Read them on his home page,
# https://www-cs-faculty.stanford.edu/~knuth/programs.html, side by side with ours.
# The small problems in testdata/ were picked from his SATexamples.tgz.
#
# The documents are typeset with luatex, because a web may contain characters that
# aren't ASCII (such as the multiplication sign in factor.gw).
#
# The names GTANGLE and GWEAVE are used because GNU Make has built-in variables
# called TANGLE and WEAVE, which refer to the CWEB tools.

GO      ?= go
GTANGLE ?= gtangle
GWEAVE  ?= gweave
LUATEX  ?= luatex -interaction=nonstopmode

LIB      := sat io cdcl simplify
EXAMPLES := waerden queens sudoku life factor hamsat
EXGO     := $(foreach e,$(EXAMPLES),examples/$(e)/$(e).go)
EXPDF    := $(foreach e,$(EXAMPLES),examples/$(e)/$(e).pdf)
JUNK     := tex pdf idx scn log toc dvi

.PHONY: all build test vet tangle pdf check clean

all: build

# When a .gw file changes, tangle it again. Each web also yields a test file.
sat.go sat_test.go: sat.gw
	$(GTANGLE) $<
	gofmt -w sat.go sat_test.go

io.go io_test.go: io.gw
	$(GTANGLE) $<
	gofmt -w io.go io_test.go

cdcl.go cdcl_test.go: cdcl.gw
	$(GTANGLE) $<
	gofmt -w cdcl.go cdcl_test.go

simplify.go simplify_test.go: simplify.gw
	$(GTANGLE) $<
	gofmt -w simplify.go simplify_test.go

# Each example is tangled in its own directory. This is a static pattern rule, so it
# takes precedence over the implicit %-rule below.
$(EXGO): examples/%.go: examples/%.gw
	cd $(dir $@) && $(GTANGLE) $(notdir $<)
	gofmt -w $@

tangle: $(addsuffix .go,$(LIB)) $(EXGO)

build: tangle
	$(GO) build ./...

test: tangle $(addsuffix _test.go,$(LIB))
	$(GO) test ./...

vet: tangle
	$(GO) vet ./...

# We typeset everything twice; the second pass gets the cross-references right.
pdf: $(addsuffix .pdf,$(LIB)) $(EXPDF)

%.pdf: %.gw
	$(GWEAVE) $<
	$(LUATEX) $*.tex
	$(LUATEX) $*.tex

$(EXPDF): examples/%.pdf: examples/%.gw
	cd $(dir $@) && $(GWEAVE) $(notdir $<)
	cd $(dir $@) && $(LUATEX) $(notdir $*).tex
	cd $(dir $@) && $(LUATEX) $(notdir $*).tex

# Check the typesetting: fail if any log contains even one warning or error.
check: pdf
	@bad=0; for f in $(LIB) $(foreach e,$(EXAMPLES),examples/$(e)/$(e)); do \
	  n=$$(grep -ac 'Overfull\|Underfull\|Error\|Missing\|Undefined\|^!' $$f.log); \
	  echo "$$f.log: $$n"; [ "$$n" = 0 ] || bad=1; \
	done; exit $$bad

# Remove everything that was generated from the .gw files, except the library's .go files.
clean:
	rm -f $(addsuffix _test.go,$(LIB))
	rm -f $(foreach x,$(JUNK),$(addsuffix .$(x),$(LIB)))
	rm -f $(EXGO)
	rm -f $(foreach e,$(EXAMPLES),$(foreach x,$(JUNK),examples/$(e)/$(e).$(x)))
	rm -f $(foreach e,$(EXAMPLES),examples/$(e)/$(e))
