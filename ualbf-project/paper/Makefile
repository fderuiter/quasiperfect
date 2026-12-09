DOC = main
INGEST_FLAGS ?= --publication-mode

.PHONY: all clean telemetry

all: telemetry $(DOC).pdf

telemetry:
	@if [ -n "$${UALBF_CERT_PATH:-}" ]; then \
		echo "Using certificate at $${UALBF_CERT_PATH}"; \
		PYTHONPATH="..:$$PYTHONPATH" python3 ingest_cert.py $(INGEST_FLAGS) --cert "$${UALBF_CERT_PATH}"; \
	else \
		echo "Generating publication-mode macros from verified Lean 4 manifests..."; \
		PYTHONPATH="..:$$PYTHONPATH" python3 ingest_cert.py --publication-mode; \
	fi

PARSE_LATEX_LOG ?= $(CURDIR)/../scripts/parse_latex_log.py

$(DOC).pdf: $(DOC).tex references.bib lean-setup.tex telemetry
	pdflatex -shell-escape -interaction=nonstopmode -halt-on-error $(DOC).tex
	bibtex $(DOC)
	pdflatex -shell-escape -interaction=nonstopmode -halt-on-error $(DOC).tex
	pdflatex -shell-escape -interaction=nonstopmode -halt-on-error $(DOC).tex
	python3 $(PARSE_LATEX_LOG) $(DOC).log $(DOC).blg

clean:
	rm -f *.aux *.log *.out *.bbl *.blg *.toc *.fls *.fdb_latexmk
	rm -f *.bbl
	rm -rf _minted-main/
	rm -f telemetry.tex
