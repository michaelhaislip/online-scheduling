# Building the manuscript

Use pdfLaTeX with BibTeX, Latin Modern, the AMS mathematical packages, geometry, booktabs and hyperref. In this directory run

    pdflatex -no-shell-escape -halt-on-error manuscript.tex
    bibtex manuscript
    pdflatex -no-shell-escape -halt-on-error manuscript.tex
    pdflatex -no-shell-escape -halt-on-error manuscript.tex

The included [PDF](manuscript.pdf) was built with pdfTeX 1.40.29 from TeX Live 2026. The [bibliography](references.bib) contains the five published or dissertation sources used in the text. The unpublished item is identified only through the survey that cites it. The [proof guide](../formal/README.md) explains the formal correspondence.
