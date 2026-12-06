# Build the write-ups in docs/claimed-proof/.
#
# Four independent LaTeX documents, each with its own bibliography pass:
#   sl2-flagship-paper.tex        main Route A paper
#   psl23-unconditional-cert.tex  unconditional PSL2(F23) certificate
#   psl23-separator-scoping.tex   negative scoping analysis
#   flagship-roadb-restatement.tex Route B restatement
#
# All four load the shared igwriteup.sty and read the shared refs.bib, so both
# live here as well. Usage:
#
#   make            build all four PDFs
#   make check      build and fail on any warning that indicates a broken ref
#   make clean      remove generated files (keeps the PDFs)
#   make distclean  also remove the PDFs
#
# Requirements: a TeX distribution providing pdflatex, biber, biblatex,
# cleveref, booktabs, enumitem, mathtools, and microtype.

SHELL := /bin/sh

DOCS := sl2-flagship-paper psl23-unconditional-cert psl23-separator-scoping flagship-roadb-restatement
PDFS := $(addsuffix .pdf,$(DOCS))

LATEX  ?= pdflatex
BIBER  ?= biber
LATEXFLAGS ?= -interaction=nonstopmode -halt-on-error

# Intermediate files produced by the LaTeX/biber runs.
AUXEXT := aux bcf run.xml bbl blg log toc out fls fdb_latexmk synctex.gz

.PHONY: all check clean distclean

all: $(PDFS)

# ---------------------------------------------------------------- build rules
# Each document needs three LaTeX passes around one biber pass: the first
# writes the .bcf that biber reads, and two more resolve cross-references and
# the bibliography.
%.pdf: %.tex igwriteup.sty refs.bib
	$(LATEX) $(LATEXFLAGS) $< >/dev/null
	$(BIBER) $* > $*.biber.log 2>&1 || { echo "biber failed for $*:"; cat $*.biber.log; exit 1; }
	$(LATEX) $(LATEXFLAGS) $< >/dev/null
	$(LATEX) $(LATEXFLAGS) $< >/dev/null
	@if grep -q '^!' $*.log; then echo "LaTeX errors in $*.tex:"; grep -A3 '^!' $*.log; exit 1; fi
	@echo "built $@"

# ------------------------------------------------------------------- checks
# A document that "compiles" with undefined citations or references is still
# broken: cite keys silently become [?] in the PDF. check upgrades those
# warnings to errors so CI catches a missing bib entry or stale \ref.
#
# It rebuilds from scratch first. Otherwise a stale PDF that is newer than its
# .tex would satisfy `all`, the .log would never be regenerated, and the greps
# below would silently pass on a missing file.
check:
	@$(MAKE) --no-print-directory distclean
	@$(MAKE) --no-print-directory all
	@status=0; \
	for d in $(DOCS); do \
	  if [ ! -f $$d.log ]; then \
	    echo "ERROR: $$d.log was not produced"; status=1; continue; \
	  fi; \
	  if grep -q 'Citation.*undefined' $$d.log; then \
	    echo "ERROR: $$d.tex has undefined citations:"; \
	    grep 'Citation.*undefined' $$d.log; status=1; \
	  fi; \
	  if grep -q 'Reference.*undefined' $$d.log; then \
	    echo "ERROR: $$d.tex has undefined references:"; \
	    grep 'Reference.*undefined' $$d.log; status=1; \
	  fi; \
	done; \
	if [ $$status -eq 0 ]; then echo "all documents cite and reference cleanly"; fi; \
	exit $$status

# -------------------------------------------------------------------- cleaning
clean:
	@rm -f $(foreach d,$(DOCS),$(foreach e,$(AUXEXT),$(d).$(e)))
	@rm -f $(addsuffix .biber.log,$(DOCS))
	@echo "removed generated files"

distclean: clean
	@rm -f $(PDFS)
	@echo "removed PDFs"
