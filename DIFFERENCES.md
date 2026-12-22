# The earlier research note and the Lean proof

Theorem 1 of the [earlier research note](manuscript/One_Round_Submodular_Maximization.pdf)
and Theorem 1.1 of the [paper](output/pdf/ai-proof-tight-bounds.pdf) give the same sharp
constant and the same two approximation guarantees. The paper follows the Lean proof.
The formalization uses a different finite algorithm and a different finite hard family
from the earlier note. Its proof bypasses the Brownian motion results in Lemma 2
and Theorem 3 of that note.

Write $L=\sqrt{39}-6$ and $r=2L$. Both proofs use $L^2+12L-3=0$. This identity
controls the diagonal term in the algorithm and gives the exact ratio in the lower bound.

## Main changes at a glance

| Earlier research note | Lean proof |
| --- | --- |
| §1.1 uses a common Brownian path, individual stopping times, Itô's formula and optional sampling. | A finite induction uses concavity of the multilinear extension and a common interval for all pending coordinates. |
| §§1.2–1.3 use a constant immediate-stop reserve on a central interval and a continuous pivot. | Direction-dependent continuous reserves and a midpoint sum control the diagonal correction. |
| §2 optimizes a randomized action rule by a two-column game. | Each element selects one deterministic threshold and direction from a finite list. Randomness remains in sampling, the shared pivot and rounding. |
| §2 uses Hoeffding bounds and interpolation of marginal estimates. | Variance controls the expected absolute error at the grid nodes. The proof propagates this error to expected value. |
| §3 proves a weak-closure identity for stopped-path measures. | A scalar integral inequality for two piecewise differentiable envelopes suffices. |
| §§4.2–4.3 aggregate continuous labels, repair degrees and clone vertices. | A finite grid of triples defines a quadratic objective directly. The proof bounds the error from ties. |
| §4.1 uses a logarithmic radial cutoff and a uniformly random balanced partition. | A sum of smooth transitions masks the variance near zero. Independent column permutations give an exponential bound from finite sums. |

## How the algorithm changes

### The comparison with the optimum

The normalized pivot is $t=(1-L)/2+Lz$. The three inclusion probabilities are still
$t-L,t,t+L$. To compare the raised coordinates with the optimum, the finite recursion
chooses a lower threshold separately for every omitted coordinate. Between the largest
pending threshold and the next record, all pending continuation expressions are affine.
Concavity bounds the objective between these two endpoints. At the lower endpoint one
coordinate can be removed. At the upper endpoint the next record has already been
handled by backward induction. This is the simultaneous comparison in
[Joint.lean](OneRound/Algorithm/Joint.lean).

For the upward direction the immediate term has weight
$\max(0,\min(0.021,2.1(0.8-z)))$. The downward direction uses its reflection.
Both are at full strength wherever $W(z)=t(1-t)-L>0$, since this implies
$0.21<z<0.79$. On the finite grid the tail comparison uses a maximum over finitely
many points. The concave quadratic $W$ has nonnegative midpoint sum. See
[Diagonal.lean](OneRound/Algorithm/Diagonal.lean) and
[OneSide.lean](OneRound/Algorithm/OneSide.lean).

### What replaces the transport identity

For a marginal curve $g$ bounded by $M$ with Lipschitz constant $K$, linearly
interpolate the Bellman values and subtract $(K+20M)/N$ on a grid of spacing $1/N$.
The result satisfies the slope inequalities in
[Balance.lean](OneRound/Transport/Balance.lean). Reflection gives the other envelope.
After including the immediate term, the two charges $U,D$ satisfy

$$
(1+c)\int_c^1 U(z)\,dz \le
(1-c)\left(\int_0^1 D(z)\,dz+\int_1^{1+c} g(z)\,dz\right)
\quad (0\le c\le 1).
$$

The proof integrates the slope bounds using explicit nonnegative weights. One auxiliary
distribution has density $1/4$ on $[-1/2,1]$ and atoms $7/48,23/48$ at the endpoints.
Another has an affine density on $[c,1]$. The masses, moments and inequalities are proved
in [Tail.lean](OneRound/Transport/Tail.lean) and
[Density.lean](OneRound/Transport/Density.lean). The argument requires only the displayed
inequality for the envelopes of each test curve. It bypasses the simultaneous realization
of measure identities for arbitrary finite collections of tests.

### Choosing the rule and bounding the error

At $J$ pivot midpoints the candidate list contains $2(J+1)$ rules. A rule either raises
on an initial segment or lowers on a final segment, and stays at the pivot elsewhere.
A first crossing of the two cumulative costs bounds both costs up to a grid error. The
decoder evaluates the list using the estimated marginals and takes the first minimizer
of the larger cost. The crossing argument applies to the true curves. Lipschitz bounds
transfer the guarantee to the estimated choice without assuming the estimates are monotone.
See [Game.lean](OneRound/Algorithm/Game.lean) and [Rule.lean](OneRound/Algorithm/Rule.lean).

For $n$ elements and $m=\lceil1/\varepsilon\rceil$, Lean takes $J=100(n+1)^2m$,
$N=2J$, and $J^4$ trials at each of $6J+1$ normalized nodes on $[-1,2]$.
The queries include both bit values and their complements. The two directions share
the sampled sets. The exact indexed query count is $4nJ^4(6J+1)$, allowing repetitions.
The final expected loss is at most

$$
L\,n(4n+98)M/J\ \le\ M/m\ \le\ \varepsilon M.
$$

No estimate of the optimum $M$ is an input. The sample budget and the coarse exponent
45 for the query bound prioritize a simple proof over practical constants.

## How the hard instances change

Use spins in $[-1,1]$ and the normalization corresponding to four times a directed cut.
A type is a triple $(r,u,v)$ of independent grid indices. With $t_i$ the midpoint
of interval $i$ in an equal partition of $[-1,1]$, the visible label is
$b=L(t_r+t_u)$, the hidden bit is $[v<u]$, and the pairing $p$ swaps $u,v$.
For a spin vector $x$, the unmasked objective is

$$
B(x)=1+\mathbb E_i[b_i x_i]-\mathbb E_i[x_{p(i)}x_i].
$$

A square completion bounds every visible assignment by $V=1+L^2/3$.
The hidden assignment attains at least $H-3/k$ for $H=2+L/3$ and grid size $k$.
The orientation from the note bounds $B$ below by $-56/k$ on the fine-label
subspace, including all grid ties. The key equality is **$rH=V$**.
See [Labels.lean](OneRound/Hardness/Labels.lean),
[Orientation.lean](OneRound/Hardness/Orientation.lean) and
[Gadgets.lean](OneRound/Hardness/Gadgets.lean).

Choose $k$ large enough that $56/k\le\delta$. With $\bar x=\mathbb E_i x_i$,
the smoothed objective is

$$
1+\mathbb E_i[b_i x_i]-\bar x^2+\delta(4-\bar x^2)
-\psi(\operatorname{Var}(x))\left(\mathbb E_i[x_{p(i)}x_i]-\bar x^2\right).
$$

Here $\psi$ vanishes on a neighborhood of zero and equals one from $\delta$ onward.
Its first two scaled derivatives are bounded by averaging rescaled transitions with
disjoint transition regions. The objective lies between $B+\delta$ and $B+5\delta$.
It has diminishing returns along every pair of nonnegative directions, including
directions that coincide. This gives a valid set function after projection to the
fine labels, with a witness of value at least $H$.
See [Cutoff.lean](OneRound/Hardness/Cutoff.lean), [Mask.lean](OneRound/Hardness/Mask.lean)
and [Oracle.lean](OneRound/Hardness/Oracle.lean).

The embedding uses as many complete columns of types as fit. Leftover elements have
no effect. Within each column, one permutation randomizes all positions and another
permutes within visible labels. Except on an exponentially rare event, a fixed query
gets exactly the same value as a simulated oracle independent of the second permutations.
The simulated output therefore admits a separate concentration bound over those
permutations. A union bound over the batch and averaging over the algorithm give
one finite distribution that defeats every strategy within the query budget.
This works at every sufficiently large ground-set size.

## Scope of the formal statement

* The guarantee is in expectation and compares against every feasible subset. This
  covers functions with optimum zero. The supremum statement makes no assertion of
  exact attainment by one polynomial-query algorithm.
* The arithmetic model uses exact real operations, comparisons, natural literals,
  the fixed algebraic constant $L$, and exact random draws. It gives a circuit-size
  bound for each size and precision. A uniform bit-level Turing-machine runtime or
  numerical stability theorem would be a separate claim.
* The lower bound permits a completely unrestricted decoder. In particular,
  [Adversary.lean](OneRound/Adversary.lean) provides the representation using an
  arbitrary law of the question batch and conditional output laws given the batch
  and the entire reply vector. Output sets need never have been queried.
* The hard inputs are smoothed submodular functions. The proof makes no hardness
  claim for unsmoothed directed cuts or for reconstructing a quadratic objective.
