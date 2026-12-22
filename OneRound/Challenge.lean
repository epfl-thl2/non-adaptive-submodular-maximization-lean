import OneRound.CostModel
import OneRound.Adversary

/-!
# The sharp one-round guarantee

This file fixes the target independently of both proofs. The definitions of
the oracle model, arithmetic circuits and finite hard distributions are in
`Model`, `CostModel` and `Adversary`.
-/

noncomputable section
namespace OneRound

/-- The accuracy parameter is real. The budget includes the full query count
and arithmetic costs. The exponent is independent of the tolerance. -/
def ArbitraryAccuracy (r : ℝ) : Prop :=
  ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
    ∃ (Q : Type) (_ : Fintype Q) (B : Program n Q),
      B.Bounded ((n+⌈1/ε⌉₊+2)^d) ∧ Guarantees B.run (r-ε)

/-- Theorem 1, with a finite hard distribution and a uniform polynomial
query exponent for the constructive direction. -/
structure TightGuarantee (r : ℝ) : Prop where
  algorithm : ArbitraryAccuracy r
  polynomialQueries : Achievable r
  hardness : Hard r
  commonDistribution : DistributionalHard r
  supremum : IsLUB {s : ℝ | Attainable s} r

end OneRound
