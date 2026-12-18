PDF = exp-dust.pdf

all: $(PDF)

$(PDF): exp-dust.tex
	pdflatex -interaction=nonstopmode -halt-on-error exp-dust.tex
	pdflatex -interaction=nonstopmode -halt-on-error exp-dust.tex

clean:
	rm -f *.aux *.log *.out *.toc

.PHONY: all clean
