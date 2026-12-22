import OneRound.Algorithm.Batch

/-! # Polynomial-query achievability of the sharp ratio -/

noncomputable section
open Finset
open scoped Classical
namespace OneRound.Batch
open Grid

def pivots (d m : ℕ) := 100*(d+1)^2*m

theorem pivots_pos (d : ℕ) {m : ℕ} (hm : 0 < m) : 0 < pivots d m := by
  unfold pivots; positivity

theorem tol_eq (α : Type) [Fintype α] {n : ℕ} (hn : 0 < n) (M : ℝ) :
    tol n M (lipConst α M) + 56*M/n = (4*Fintype.card α+98:ℝ)*M/n := by
  unfold tol error step lipConst
  push_cast
  field_simp
  ring

theorem loss_le (d : ℕ) {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 ≤ M) :
    L * (d * ((4*d+98:ℝ)*M/pivots d m)) ≤ 1/(m:ℝ)*M := by
  unfold pivots
  push_cast
  have h : (d:ℝ)*(4*d+98) ≤ 100*(d+1)^2 := by nlinarith [(Nat.cast_nonneg (α := ℝ) d)]
  have a := mul_le_mul_of_nonneg_right (show L ≤ 1 by linarith [L_hi])
    (show 0 ≤ (d:ℝ)*(4*d+98) by positivity)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (a.trans (by simpa using h)) hM]

theorem guarantee_all (α : Type) [Fintype α] {m : ℕ} (hm : 0 < m) :
    Guarantees (algorithm α (pivots_pos (Fintype.card α) hm)) (ratio-1/(m:ℝ)) := by
  intro f hf S
  obtain ⟨O,_,hO⟩ := exists_max_image (univ : Finset (Set α)) f univ_nonempty
  have hm' := pivots_pos (Fintype.card α) hm
  have a := guarantee hf O (fun A => hO A (mem_univ _)) hm'
  rw [tol_eq α hm'] at a
  by_cases hr : 0 ≤ ratio-1/(m:ℝ)
  · apply (mul_le_mul_of_nonneg_left (hO S (mem_univ _)) hr).trans
    linarith [loss_le (Fintype.card α) hm (hf.nonneg O)]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) (hf.nonneg S)).trans
      (Law.nonneg _ fun _ => Law.nonneg _ hf.nonneg)

theorem query_count (d n : ℕ) :
    Fintype.card (Query (Fin d) n) = 4*d*n^4*(6*n+1) := by
  simp [Query,Level,Trial,Fintype.card_prod]
  ring

theorem polynomial (d : ℕ) {m : ℕ} (hm : 0 < m) :
    Fintype.card (Query (Fin d) (pivots d m)) ≤ (d+m+2)^45 := by
  rw [query_count]
  let y := d+m+2
  have hy : 3 ≤ y := by unfold y; omega
  have hd : d+1 ≤ y := by unfold y; omega
  have h1 : 100 ≤ y^5 := by calc
    _ ≤ 3^5 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_left hy _
  have h2 : 28 ≤ y^4 := by calc
    _ ≤ 3^4 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_left hy _
  have h3 : pivots d m ≤ y^8 := by
    calc
      _ ≤ y^5*y^2*y := Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hd _)) (by unfold y; omega)
      _ = _ := by ring
  have hp := pivots_pos d hm
  calc
    _ ≤ 4*d*(pivots d m)^4*(7*pivots d m) := Nat.mul_le_mul_left _ (by omega)
    _ = 28*d*(pivots d m)^5 := by ring
    _ ≤ y^4*y*(y^8)^5 := Nat.mul_le_mul (Nat.mul_le_mul h2 (by omega)) (Nat.pow_le_pow_left h3 _)
    _ = (d+m+2)^45 := by
      change _ = y^45
      clear_value y
      ring

theorem achievable : Achievable ratio := by
  refine ⟨45,?_⟩
  intro d m hm
  refine ⟨_,inferInstance,_,?_,guarantee_all (Fin d) hm⟩
  rw [Fintype.card_fin]
  exact polynomial d hm

end OneRound.Batch
