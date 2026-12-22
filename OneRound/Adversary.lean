import OneRound.Probability

/-! # A finite hard distribution, chosen before the algorithm -/

noncomputable section
namespace OneRound

/-- A finite input distribution defeats all strategies with this query budget.
Each input comes with a feasible comparison set of positive value. -/
def Defeats (n : ℕ) (Q : Type) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : Law I)
    (f : I → Set (Fin n) → ℝ) (S : I → Set (Fin n)),
    (∀ i, Valid (f i)) ∧ (∀ i, 0 < f i (S i)) ∧
    ∀ A : Algorithm (Fin n) Q,
      p.E (fun i => value A (f i)) < p.E (fun i => r * f i (S i))

def DistributionalHard (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (Q : Type) [Fintype Q], (Fintype.card Q : ℝ) ≤ Real.exp (c * n) →
      Defeats n Q (r + ε)

theorem DistributionalHard.hard {r : ℝ} (h : DistributionalHard r) : Hard r := by
  intro ε hε
  obtain ⟨c,hc,N,hN⟩ := h ε hε
  refine ⟨c,hc,N,?_⟩
  intro n hn Q inst A hq hg
  obtain ⟨I,fi,p,f,S,hf,_,ha⟩ := hN n hn Q hq
  exact (ha A).not_ge (p.mono fun i => hg _ (hf i) (S i))

/-- This includes any law on the finite set of batches with arbitrary
conditional output probabilities given the batch and the answers. -/
def fromBatch {α Q : Type} (p : Law (Q → Set α))
    (decoder : (Q → Set α) → (Q → ℝ) → Law (Set α)) : Algorithm α Q :=
  p.map fun u => ⟨u,decoder u⟩

theorem fromBatch_value {α Q : Type} (p : Law (Q → Set α))
    (decoder : (Q → Set α) → (Q → ℝ) → Law (Set α)) (f : Set α → ℝ) :
    value (fromBatch p decoder) f = p.E (fun u => (decoder u (fun q => f (u q))).E f) :=
  rfl

end OneRound
