# One-round unconstrained submodular maximization

This [research note](One_Round_Submodular_Maximization.pdf) gives the earlier proof
using stopping times. The [paper](../output/pdf/ai-proof-tight-bounds.pdf) presents
the finite proof verified in Lean. See the [comparison](../DIFFERENCES.md) for the
changes to the argument. The two references to the preceding manuscript in the note
have been reworded for this edition.

Run the following commands from this directory with TeX Live and Python 3.9 or newer.

```sh
pdflatex One_Round_Submodular_Maximization.tex
pdflatex One_Round_Submodular_Maximization.tex
python3 check_constants.py
```

The TeX source is self-contained. The Python script checks scalar inequalities and the graph orientation identities using exact rational arithmetic. The display of margins uses decimal approximations. The stochastic comparison and the oracle reduction are mathematical arguments in the note.
