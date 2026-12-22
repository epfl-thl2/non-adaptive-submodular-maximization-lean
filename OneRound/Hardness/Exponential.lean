import OneRound.Hardness.Concentration
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-! # Choosing the number of columns and absorbing the union bound -/

noncomputable section
open Real
namespace OneRound.Hardness

theorem pack (ι : Type) [Fintype ι] [Nonempty ι] {n : ℕ} (hn : Fintype.card ι ≤ n) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Fin m × ι ↪ Fin n) ∧ (n : ℝ) ≤ 2 * m * dim ι := by
  let k := Fintype.card ι
  have hk : 0 < k := Fintype.card_pos
  let m := n / k
  have hm : 0 < m := Nat.div_pos hn hk
  refine ⟨m,hm,Function.Embedding.nonempty_of_card_le ?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.div_mul_le_self n k
  · have a : n < (m+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self m)
    have b := Nat.mul_le_mul_right k (show m+1 ≤ 2*m by omega)
    unfold dim
    exact_mod_cast (a.le.trans b)

theorem total_error {c d ε k q n m : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hlarge : 64*k/ε ≤ c*n) (hdecay : 2*(c*n) ≤ rate d*m)
    (hq : q ≤ exp (c*n)) :
    8*(k*(2*exp (-rate d*m))) + 8*(q*(k*(2*exp (-rate d*m)))) ≤ ε/2 := by
  have hc : 0 ≤ c*n := le_trans (by positivity) hlarge
  have h1 : 1 ≤ exp (c*n) := one_le_exp_iff.mpr hc
  have h2 : exp (c*n) * exp (-rate d*m) ≤ exp (-(c*n)) := by
    rw [← exp_add,exp_le_exp]; linarith
  have h3 : 64*k ≤ ε * exp (c*n) := by
    have h := hlarge.trans (show c*n ≤ exp (c*n) by linarith [add_one_le_exp (c*n)])
    linarith [(div_le_iff₀ hε).mp h]
  calc
    _ = 16*k*((1+q)*exp (-rate d*m)) := by ring
    _ ≤ 16*k*((2*exp (c*n))*exp (-rate d*m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
        (exp_pos _).le) (by positivity)
    _ = 32*k*(exp (c*n)*exp (-rate d*m)) := by ring
    _ ≤ 32*k*exp (-(c*n)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ ε/2 := by
      rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      linarith

theorem budget (ι : Type) [Fintype ι] [Nonempty ι] {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, 0 < m ∧ Nonempty (Fin m × ι ↪ Fin n) ∧
      ∀ q : ℝ, q ≤ exp (c*n) →
      8*(dim ι*(2*exp (-rate d*m))) + 8*(q*(dim ι*(2*exp (-rate d*m)))) ≤ ε/2 := by
  let c := rate d / (4*dim ι)
  have hk := dim_pos ι
  have hr : 0 < rate d := by unfold rate; positivity
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (64*dim ι/ε/c)
  refine ⟨c,hc,max N (Fintype.card ι),?_⟩
  intro n hn
  obtain ⟨m,hm,he,hb⟩ := pack ι ((le_max_right _ _).trans hn)
  refine ⟨m,hm,he,?_⟩
  intro q hq
  apply total_error hk hε _ _ hq
  · have hn' : (N:ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    rw [mul_comm c]
    exact (div_le_iff₀ hc).mp (hN.le.trans hn')
  · unfold c
    field_simp
    linarith [mul_le_mul_of_nonneg_left hb hr.le]

end OneRound.Hardness
