import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Lattice

/-!
# The one-batch value-oracle model

A law is presented by its expectation functional. All the laws constructed below have
finite support. Allowing *any* positive normalized linear functional for the lower bound
also permits arbitrary mixtures of deterministic strategies on finite test families.
-/

noncomputable section
namespace OneRound

/-- Expectation on real tests. -/
structure Law (α : Type) where
  E : (α → ℝ) → ℝ
  const : ∀ r, E (fun _ => r) = r
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  scale : ∀ r f, E (fun x => r * f x) = r * E f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → E f ≤ E g

/-- The two hypotheses on the input, in diminishing returns form. -/
structure Valid {α : Type} (f : Set α → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  dr : ∀ ⦃S T : Set α⦄, S ⊆ T → ∀ i ∉ T, f (insert i T) - f T ≤ f (insert i S) - f S

/-- A fixed batch of queries. The entire vector of replies is available to the decoder.
    The decoder can return any subset, including one outside the batch. -/
structure Plan (α Q : Type) where
  ask : Q → Set α
  decode : (Q → ℝ) → Law (Set α)

/-- Randomness before the query round, including any private state used afterwards. -/
abbrev Algorithm (α Q : Type) := Law (Plan α Q)

def value {α Q : Type} (A : Algorithm α Q) (f : Set α → ℝ) : ℝ :=
  A.E fun p => (p.decode (fun q => f (p.ask q))).E f

/-- Comparison with every set is equivalent to comparison with a maximizer
    for nonnegative ratios on a finite ground set. -/
def Guarantees {α Q : Type} (A : Algorithm α Q) (r : ℝ) : Prop :=
  ∀ f, Valid f → ∀ S, r * f S ≤ value A f

def ratio : ℝ := 2 * (Real.sqrt 39 - 6)

/-- A single polynomial controls the query bound uniformly in the size and accuracy. -/
def Achievable (r : ℝ) : Prop :=
  ∃ d : ℕ, ∀ n m : ℕ, 0 < m →
    ∃ (Q : Type) (_ : Fintype Q) (A : Algorithm (Fin n) Q),
      Fintype.card Q ≤ (n + m + 2)^d ∧ Guarantees A (r - 1 / (m : ℝ))

/-- Worst-case exponential query lower bound at every strictly better ratio. -/
def Hard (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (Q : Type) [Fintype Q] (A : Algorithm (Fin n) Q),
      (Fintype.card Q : ℝ) ≤ Real.exp (c * n) → ¬ Guarantees A (r + ε)

/-- Fixed polynomial query bounds, with no restriction on the decoder. -/
def Attainable (r : ℝ) : Prop :=
  ∃ d : ℕ, ∀ n : ℕ, ∃ (Q : Type) (_ : Fintype Q) (A : Algorithm (Fin n) Q),
    Fintype.card Q ≤ (n + 2)^d ∧ Guarantees A r

end OneRound
