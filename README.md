# One-round unconstrained submodular maximization

Lean verifies that the **supremum** of the expected approximation ratios of randomized,
polynomial-query, one-round algorithms is

$$
r = 2(\sqrt{39}-6) = 0.489995996796\ldots
$$

The input is a nonnegative submodular function on a finite ground set. The algorithm sends
one batch of value queries. Its answer may be any subset, including a set outside that batch.

* **Algorithm.** For every $\varepsilon>0$ there is an implementation with expected value
  at least $(r-\varepsilon)\operatorname{OPT}$. The number of queries and the number of
  real-arithmetic operations are polynomial in $n$ and $1/\varepsilon$.
* **Hardness.** For every $\varepsilon>0$ there are $c>0$ and $N$ such that for each
  $n\ge N$, every algorithm with at most $\exp(cn)$ queries fails to guarantee
  $r+\varepsilon$ on some input. The proof allows unrestricted processing of the answers.
* **Tightness.** Lean proves the least-upper-bound statement directly. Attainment exactly
  at $r$ is left open by this formulation.

## AI-generated paper

GPT-6.3 Asta generated [AI Proof of Tight Bounds for Non-Adaptive Non-Monotone Submodular Maximization](output/pdf/ai-proof-tight-bounds.pdf)
in response to the prompt “Give tight bounds for the problem in the attached paper”.
The attached manuscript was
*Non-adaptive Unconstrained Submodular Function Maximization*.

The paper presents the proof formalized in Lean. Its Theorem 1.1 gives the same sharp
guarantee as Theorem 1 of the [earlier research note](manuscript/One_Round_Submodular_Maximization.pdf).
The [comparison of the two proofs](DIFFERENCES.md) explains the finite Bellman
recursion, the threshold algorithm and the hard instances.

## Where to start

The [Lean companion](output/pdf/lean-companion.pdf) connects the argument to the formal
statements and explains how to check them.

Run `python3 paper/build.py` to rebuild both PDFs from [the LaTeX sources](paper/).
The script uses `latexmk`, `pdflatex` and `pdftotext`.

| File | Purpose |
| --- | --- |
| [OneRound/Challenge.lean](OneRound/Challenge.lean) | The independent target proposition `TightGuarantee` |
| [OneRound/Solution.lean](OneRound/Solution.lean) | The proof `OneRound.tight_guarantee` |
| [OneRound/Model.lean](OneRound/Model.lean) | Input, batch, decoder, ratio and query quantifiers |
| [OneRound/CostModel.lean](OneRound/CostModel.lean) | Arithmetic circuits, random draws and budget |
| [OneRound/Adversary.lean](OneRound/Adversary.lean) | A common finite hard distribution for every strategy of a given budget |
| [OneRound/README.md](OneRound/README.md) | Guide to the argument and Lean modules |
| [manuscript/](manuscript/) | Earlier research note, LaTeX source and exact arithmetic checks |

## Checking the proof

Use Lean via elan. The project pins the toolchain and Mathlib. From the repository root run

```sh
scripts/get-cache.sh
scripts/check.sh
```

The first command fetches compiled Mathlib files. The second runs `lake build`, type-checks
the theorem and each of its five fields, checks the transitive axioms, and runs Lean's
`leanchecker` on all modules of the `OneRound` library. For a quick check after a build, run
`lake env lean scripts/Check.lean`.

The axiom check permits only `propext`, `Classical.choice`, and `Quot.sound`.
The solution imports the definitions from `OneRound/Challenge.lean` and proves the theorem directly.

## Checking with Comparator

[Comparator](https://github.com/leanprover/comparator/tree/v4.30.0-rc1) checks that the
statement of `OneRound.tight_guarantee` and the definitions it depends on agree between
[Reference.lean](Reference.lean) and [OneRound/Solution.lean](OneRound/Solution.lean).
It verifies that the proof uses only the axioms listed in [comparator.json](comparator.json)
and replays the proof in Lean's kernel.

The reference imports only [OneRound/Challenge.lean](OneRound/Challenge.lean). Its
`sorry` stands in for the proof, so Lean warns when building `Reference`. The default
build and the solution never import `Reference`.

After `scripts/get-cache.sh`, run the following on Linux with
[Landrun](https://github.com/Zouuup/landrun) in your `PATH`.

```sh
scripts/compare.sh
```

On macOS or another system without Landrun, use the following command **only with a trusted
checkout**. It builds and exports the two modules without a sandbox, then invokes
Comparator's `verifyMatch` on the two exports.

```sh
scripts/compare.sh --local
```

The first run downloads Comparator for Lean `v4.30.0-rc1` and builds it with its pinned
`lean4export` dependency under `.lake/comparator`. Manually starting the
[CI workflow](.github/workflows/ci.yml) on GitHub also runs the `--local` check.

## Using the theorem

```lean
import OneRound

open OneRound
#check tight_guarantee
#check tight_guarantee.algorithm
#check tight_guarantee.hardness
#check tight_guarantee.supremum
```

The cost model counts exact real arithmetic, comparisons, random draws and query construction.
It assumes exact Bernoulli probabilities and a uniform pivot. Bit complexity and finite-precision
implementation are outside the theorem.
