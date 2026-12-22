# Guide to the Lean proof

Start with [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean).
The public theorem is `OneRound.tight_guarantee`. Its five fields cover the real-accuracy
algorithm, the polynomial query bound, worst-case hardness, a common hard distribution and
the supremum. The [comparison with the earlier note](../DIFFERENCES.md) explains the changes to
the mathematics.

## Reading the statement

* [Model.lean](Model.lean) defines `Valid` by nonnegativity and the diminishing-returns
  inequality. `Plan.ask` is fixed before any reply arrives. `Plan.decode` takes all replies
  together and returns a law on **all** subsets. `Guarantees` compares expected value with
  each subset, so the proof never divides by the optimum.
* [Probability.lean](Probability.lean) gives laws by normalized positive linear expectation
  and proves the finite-sum expansion, interchange of finite expectations and product
  identities. [Rounding.lean](Rounding.lean) defines independent Bernoulli rounding.
  [Adversary.lean](Adversary.lean) also expresses algorithms in terms of a law on batches
  and conditional output probabilities.
* [CostModel.lean](CostModel.lean) defines the arithmetic calculation of each output
  probability from the reply vector. A previously computed scalar can be stored once and
  reused. The initial register set is empty. Query bits are constants or functions of one
  sampled bit. The cost includes sampling, forming every query, and rounding the output.
* [Constants.lean](Constants.lean) defines the normalized coordinate, the immediate-term
  weight, and the sharp algebraic constant. [Supremum.lean](Supremum.lean) proves that
  achievability and exponential hardness imply the least-upper-bound statement, including
  the comparison of a fixed polynomial with an exponential.

## Algorithm

The construction can be read in execution order in [Batch.lean](Algorithm/Batch.lean),
[Recursion.lean](Algorithm/Recursion.lean), [Rule.lean](Algorithm/Rule.lean), and
[Average.lean](Algorithm/Average.lean). To read the proof in dependency order, use
the following guide.

| Part | Modules and key facts |
| --- | --- |
| Objective | [Multilinear](Algorithm/Multilinear.lean) and [Chains](Algorithm/Chains.lean) derive marginal monotonicity, Lipschitz bounds and concavity along comparable segments from set-function diminishing returns. |
| Discrete values | [Grid](Algorithm/Grid.lean) and [Recursion](Algorithm/Recursion.lean) define the descending Bellman table. The minimum is attained and the value is stable under perturbation of the data. |
| Joint bound | [Joint](Algorithm/Joint.lean) proves `Valid.thresholds` and `Valid.joint` by interpolation, induction on the remaining coordinates, and backward induction on the record. |
| Scalar comparison | [Envelope](Algorithm/Envelope.lean) converts local table inequalities to the slope bounds used by [Balance](Transport/Balance.lean). [Forward](Transport/Forward.lean), [Return](Transport/Return.lean), [Middle](Transport/Middle.lean), and [Tail](Transport/Tail.lean) prove integral comparisons. [Density](Transport/Density.lean) proves `Transport.transport`. |
| Threshold selection | [Quadrature](Algorithm/Quadrature.lean) bounds the midpoint errors. [Game](Algorithm/Game.lean) proves `Curve.weighted` and `Curve.crossing`. [Rule](Algorithm/Rule.lean) proves the estimated minimizer satisfies both constraints. |
| Diagonal and reflection | [Diagonal](Algorithm/Diagonal.lean) proves nonnegativity of the midpoint weight sum. [OneSide](Algorithm/OneSide.lean) applies the reserve correction. [Master](Algorithm/Master.lean) combines the two directions using the complement function. |
| Expected performance | [Average](Algorithm/Average.lean) averages over the shared pivot. [Sampling](Algorithm/Sampling.lean) bounds the expected error of an empirical mean. [Batch](Algorithm/Batch.lean) proves the actual run has the desired expectation. [Guarantee](Algorithm/Guarantee.lean) gives `Batch.achievable`. |
| Arithmetic cost | [Circuits](Algorithm/Circuits.lean) handles grid coefficients, sums and minima. [TableCost](Algorithm/TableCost.lean) uses one stored continuation per stage. [Tournament](Algorithm/Tournament.lean) implements the first minimizing rule. [Implementation](Algorithm/Implementation.lean) proves `Batch.implements` by definitional equality. [Polynomial](Algorithm/Polynomial.lean) proves `Batch.efficient`. |

## Hardness

The top-level argument is in [LowerBound.lean](Hardness/LowerBound.lean).
It constructs the distribution before quantifying over algorithms. Two independent
families of permutations separate the query and output estimates.

| Part | Modules and key facts |
| --- | --- |
| Smooth masking | [Cutoff](Hardness/Cutoff.lean) constructs a flat cutoff with controlled derivatives. [Moments](Hardness/Moments.lean) proves finite covariance inequalities. [Mask](Hardness/Mask.lean) proves uniform closeness and `mask_dr` in all nonnegative directions. |
| Finite family | [Instance](Hardness/Instance.lean) states the properties needed from paired labels. [Labels](Hardness/Labels.lean) proves the visible ceiling and the hidden witness bound. [Orientation](Hardness/Orientation.lean) bounds tie errors. [Gadgets](Hardness/Gadgets.lean) constructs an instance for every positive tolerance. |
| Valid oracle | [Permutations](Hardness/Permutations.lean) averages within labels. [Oracle](Hardness/Oracle.lean) lifts the construction to a set function and proves `valid` and `witness_le`. |
| Indistinguishability | [Concentration](Hardness/Concentration.lean) proves the exponential tail estimate. [Transcript](Hardness/Transcript.lean) proves exact agreement with simulated answers on the good event. [Output](Hardness/Output.lean) bounds the expected value of a fixed output over the inner permutations. |
| Arbitrary algorithms | [Comparison](Hardness/Comparison.lean) takes a union bound over the whole batch and exchanges finite expectations. [Exponential](Hardness/Exponential.lean) packs full columns, bounds the remainder and absorbs the query count. [LowerBound](Hardness/LowerBound.lean) gives `Hardness.distributional` and `Hardness.hardness`. |

The formalization uses Lean and Mathlib throughout. The
[arithmetic checks](../manuscript/check_constants.py) for the earlier note are independent
of the Lean proof.
