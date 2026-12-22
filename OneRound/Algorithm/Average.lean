import OneRound.Algorithm.Master

/-! # Expected guarantee for a fixed table of estimates -/

noncomputable section
open Finset
open scoped Classical NNReal
namespace OneRound
open Grid

variable {α : Type} [Fintype α] {f : Set α → ℝ} {M : ℝ} {n : ℕ}

omit [Fintype α] in
theorem Valid.diff_bound (hf : Valid f) (hM : ∀ A, f A ≤ M) (i : α) (S : Set α) :
    |diff f i S| ≤ M := by
  unfold diff
  exact abs_sub_le_iff.mpr ⟨by linarith [hM (insert i S),hf.nonneg (S \ {i})],
    by linarith [hM (S \ {i}),hf.nonneg (insert i S)]⟩

def lipConst (α : Type) [Fintype α] (M : ℝ) := (Fintype.card α : ℝ)*(2*M)

theorem Valid.isCurve (hf : Valid f) (hM : ∀ A, f A ≤ M) (i : α) :
    Curve M (lipConst α M) (curve f i) := by
  have hm : 0 ≤ M := (hf.nonneg ∅).trans (hM _)
  have hk : 0 ≤ lipConst α M := by unfold lipConst; positivity
  have hl (x y : ℝ) : |curve f i x - curve f i y| ≤ lipConst α M * |x-y| := by
    let c (z : ℝ) := max (-1) (min 2 z)
    have hc (z : ℝ) : c z ∈ Set.Icc (-1:ℝ) 2 :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have h1 : |c x-c y| ≤ |x-y| := by
      have e := abs_le.mp (le_refl |x-y|)
      rw [abs_le]
      unfold c
      constructor <;> simp only [max_def,min_def] <;> split_ifs <;> linarith [e.1,e.2,abs_nonneg (x-y)]
    have h2 : |pivot (c x) - pivot (c y)| ≤ |x-y| := by
      rw [show pivot (c x) - pivot (c y) = L*(c x-c y) by unfold pivot; ring,abs_mul,
        abs_of_pos L_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [L_hi])).trans h1
    have h3 := F_lip (diag_box (α := α) (pivot_box (hc x))) (diag_box (pivot_box (hc y)))
      (fun _ => h2) (hf.diff_bound hM i)
    exact h3.trans_eq (by unfold lipConst; ring)
  refine ⟨hm,hk,?_,fun _ _ => Law.abs_le _ (hf.diff_bound hM i),?_,fun x _ y _ => hl x y⟩
  · apply LipschitzWith.continuous (K := (⟨lipConst α M,hk⟩ : ℝ≥0))
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact hl x y
  intro x hx y hy h
  rw [curve_at hx,curve_at hy]
  exact hf.grad_anti (diag_box (pivot_box hx)) (diag_box (pivot_box hy))
    (fun _ => pivot_strict.monotone h) i

/-- Draw the common pivot, then use independent inclusion coins. -/
def output (hn : 0 < n) (b : α → Rule n) : Law (Set α) :=
  haveI : NeZero n := ⟨hn.ne'⟩
  (Law.uniform (Fin n)).bind fun j => roundSet (vector b j.val)

theorem output_E (hn : 0 < n) (b : α → Rule n) (f : Set α → ℝ) :
    (output hn b).E f = step n * ∑ j ∈ range n, F f (vector b j) := by
  letI : NeZero n := ⟨hn.ne'⟩
  change (∑ j : Fin n, F f (vector b j.val)) / Fintype.card (Fin n) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => F f (vector b j)),Fintype.card_fin]
  unfold step; ring

theorem local_total (O : Set α) (b : α → Rule n) (i : α) :
    step n * (∑ j ∈ range n, localBill f O b j i) =
      if i ∈ O then bill (samples (2*n) (curve f i)) (b i)
      else bill (samples (2*n) (curve (dual f) i)) (swap (b i)) := by
  by_cases hi : i ∈ O
  · simp [localBill,hi,bill]
  simp only [localBill,if_neg hi,bill,rev]
  rw [sum_range_reflect]

theorem Valid.averaged (hf : Valid f) (O : Set α) (hn : 0 < n)
    (b : α → Rule n) (cost : α → ℝ)
    (hc : ∀ i, bill (samples (2*n) (curve f i)) (b i) ≤ cost i ∧
      bill (samples (2*n) (curve (dual f) i)) (swap (b i)) ≤ cost i) :
    ratio*f O ≤ (output hn b).E f + L * ∑ i, cost i := by
  obtain ⟨q,hq,hq'⟩ := tail_exists hf hn
  have hd : Valid (dual f) := hf.compl
  obtain ⟨r,hr,hr'⟩ := tail_exists hd hn
  have a := sum_le_sum (s := range n) (fun j hj =>
    hf.master O b hn (mem_range.mp hj) (hq' j (mem_range.mp hj)) (hr' _ (rev_lt (mem_range.mp hj))))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul _ _ q,← sum_mul _ _ r,← mul_sum _ _ L] at a
  unfold rev at a
  rw [sum_range_reflect (fun j => weight (mid n j))] at a
  have ha : (∑ _j ∈ range n, ratio*f O) ≤
      (∑ j ∈ range n, F f (vector b j)) + L * ∑ j ∈ range n, ∑ i, localBill f O b j i :=
    (le_add_of_nonneg_right (add_nonneg (mul_nonneg (sum_weight hn) hq)
      (mul_nonneg (sum_weight hn) hr))).trans a
  have ha' := mul_le_mul_of_nonneg_left ha (pos hn).le
  rw [average_const hn,mul_add,← output_E hn, mul_left_comm (step n) L,sum_comm
    (s := range n),mul_sum] at ha'
  apply ha'.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ L_pos.le
  apply sum_le_sum
  intro i _
  rw [local_total]
  split
  · exact (hc i).1
  · exact (hc i).2

def rules (n : ℕ) (g G : α → ℕ → ℝ) (i : α) : Rule n := chooseRule n (g i) (G i)

theorem Valid.estimated (hf : Valid f) (O : Set α) (hM : ∀ A, f A ≤ M) (hn : 0 < n)
    (g G : α → ℕ → ℝ) (e : α → ℝ)
    (hg : ∀ i k, k ≤ 3*(2*n) → |g i k - samples (2*n) (curve f i) k| ≤ e i)
    (hG : ∀ i k, k ≤ 3*(2*n) → |G i k - samples (2*n) (curve (dual f) i) k| ≤ e i) :
    ratio*f O ≤ (output hn (rules n g G)).E f + L * ∑ i, (tol n M (lipConst α M)+4*e i) := by
  apply hf.averaged
  intro i
  simp only [curve_dual] at hG ⊢
  exact choose_spec (hf.isCurve hM i) hn (hg i) (hG i)

end OneRound
