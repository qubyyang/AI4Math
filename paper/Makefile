.PHONY: all clean arxiv

all: main.pdf

main.pdf: main.tex references.bib
	pdflatex -interaction=nonstopmode main.tex
	bibtex main
	pdflatex -interaction=nonstopmode main.tex
	pdflatex -interaction=nonstopmode main.tex

arxiv:
	tar -czf arxiv-submission.tar.gz main.tex references.bib

clean:
	rm -f main.aux main.bbl main.blg main.log main.out main.pdf arxiv-submission.tar.gz
