import OneRound.Algorithm.Chains
import OneRound.Algorithm.Quadrature

/-! # The diagonal correction on a symmetric midpoint grid -/

noncomputable section
open Finset
open scoped Classical
namespace OneRound
open Grid

variable {α : Type} [Fintype α] {f : Set α → ℝ}

def dual (f : Set α → ℝ) (A : Set α) := f Aᶜ
def Q (f : Set α → ℝ) (t : ℝ) := P f t / (t*(1-t))
def W (z : ℝ) := pivot z*(1-pivot z)-L

/-- Split the diagonal term between the two directions. Each pays for its own tail. -/
def weight (z : ℝ) := if 0 < W z then W z/2 else if 1/2 ≤ z then W z else 0

def base (f : Set α → ℝ) (z : ℝ) :=
  (pivot z*(1-pivot z-L)-weight z)*Q f (pivot z)

def TailAt (f : Set α → ℝ) (z q : ℝ) : Prop :=
  (W z ≤ 0 → 1/2 ≤ z → Q f (pivot z) ≤ q) ∧
  (0 < W z → ∃ s, pivot z ≤ s ∧ s ≤ pivot z+L ∧ s < 1 ∧ q ≤ Q f s)

theorem W_eq (z : ℝ) : W z = L^2*(1/12-(z-1/2)^2) := by
  unfold W pivot
  linear_combination - L_eq / 12

theorem W_flip (z : ℝ) : W (1-z) = W z := by rw [W_eq,W_eq]; ring

theorem weight_flip (z : ℝ) : weight z + weight (1-z) = W z := by
  unfold weight
  rw [W_flip]
  by_cases hz : z = 1/2
  · have hp : 0 < W z := by rw [W_eq,hz]; nlinarith [sq_pos_of_pos L_pos]
    rw [if_pos hp,if_pos hp]; ring
  rcases lt_or_gt_of_ne hz with hz|hz <;> split_ifs <;> first | ring1 | linarith

theorem center {z : ℝ} (hz : 0 < W z) : 0.21 < z ∧ z < 0.79 := by
  rw [W_eq] at hz
  have h := pos_of_mul_pos_right hz (sq_nonneg _)
  constructor <;> nlinarith

theorem reserve_cap {z : ℝ} (hz : UnitI z) (hp : 0 < W z) :
    weight z ≤ reserve z * (pivot z*(1-pivot z-L)) := by
  rw [weight,if_pos hp,reserve_full (center hp).2.le]
  have a := pivot_ctr hz
  unfold W
  -- Complete the square using the upper bound on L in the product.
  nlinarith [a.1,L_lo,L_hi,sq_nonneg (pivot z - 0.5054),
    mul_le_mul_of_nonneg_left L_hi.le (show 0 ≤ pivot z by linarith [a.1])]

theorem P_dual {t : ℝ} (ht : UnitI t) (f : Set α → ℝ) : P (dual f) t = P f (1-t) :=
  F_compl f (diag_box ht)

theorem Q_dual {t : ℝ} (ht : UnitI t) (f : Set α → ℝ) : Q (dual f) t = Q f (1-t) := by
  simp only [Q,P_dual ht,sub_sub_cancel,mul_comm t]

theorem q_eq {t : ℝ} (ha : 0 < t) (hb : t < 1) (f : Set α → ℝ) :
    t*(1-t)*Q f t = P f t := mul_div_cancel₀ _ (mul_pos ha (sub_pos.mpr hb)).ne'

theorem base_pair {z : ℝ} (hz : UnitI z) (f : Set α → ℝ) :
    base f z + base (dual f) (1-z) = P f (pivot z) := by
  have ht := pivot_ctr hz
  have hu : UnitI (1-pivot z) := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  unfold base
  rw [pivot_flip,Q_dual hu,sub_sub_cancel,
    ← q_eq (by linarith [ht.1] : 0 < pivot z) (by linarith [ht.2]) f]
  have e := weight_flip z
  unfold W at e
  linear_combination -Q f (pivot z)*e

theorem tail_exists (hf : Valid f) {n : ℕ} (hn : 0 < n) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ j < n, TailAt f (mid n j) q := by
  let S := insert (1:ℝ) ((range n).image (mid n))
  let T := S.filter fun x => 1/2 ≤ x ∧ W x ≤ 0
  have ht : T.Nonempty := by
    refine ⟨1,mem_filter.mpr ⟨mem_insert_self ..,by norm_num,?_⟩⟩
    exact le_of_not_gt fun e => by linarith [(center e).2]
  obtain ⟨y,hy,hm⟩ := exists_max_image T (fun z => Q f (pivot z)) ht
  obtain ⟨hys,hy1,hy2⟩ := mem_filter.mp hy
  have hyu : UnitI y := by
    rcases mem_insert.mp hys with h|h
    · rw [h]; exact ⟨zero_le_one,le_rfl⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mid_unit hn (mem_range.mp hj)
  have hyt := pivot_ctr hyu
  refine ⟨Q f (pivot y),div_nonneg (F_nonneg hf _)
    (mul_nonneg (by linarith [hyt.1]) (by linarith [hyt.2])),?_⟩
  intro j hj
  let z := mid n j
  have hz := mid_unit hn hj
  constructor
  · exact fun hw hhalf => hm _ (mem_filter.mpr
      ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr hj)),hhalf,hw⟩)
  intro hw
  have hzy : z ≤ y := by
    by_contra! h
    have a := W_eq z
    have b := W_eq y
    change 0 < W z at hw
    have hsq : (y-1/2)^2 ≤ (z-1/2)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg L)]
  exact ⟨pivot y,pivot_strict.monotone hzy,by
    rw [← show pivot (mid n j+1) = pivot (mid n j)+L by rw [pivot_add,one_mul]]
    exact pivot_strict.monotone (by linarith [hyu.2,hz.1]),by linarith [hyt.2],le_rfl⟩

/-- The midpoint rule has a favorable error for the concave quadratic W. -/
theorem sum_W {n : ℕ} (hn : 0 < n) : 0 ≤ ∑ j ∈ range n, W (mid n j) := by
  let H (x : ℝ) := L^2*(x^2/2-x^3/3-x/6)
  have a (j : ℕ) : H (atX n (j+1))-H (atX n j) ≤
      2*step (2*n)*W (mid n j) := by
    rw [mid_right,show atX n j = mid n j-step (2*n) by linarith [mid_left n j],W_eq]
    unfold H
    linarith [mul_nonneg (sq_nonneg L) (pow_nonneg (pos (even hn)).le 3)]
  have e := sum_le_sum (s := range n) (fun j _ => a j)
  rw [sum_range_sub (fun j => H (atX n j)),atX_N hn,atX_zero,← mul_sum] at e
  have h0 : H 1 - H 0 = 0 := by unfold H; ring
  rw [h0] at e
  exact nonneg_of_mul_nonneg_right e (by linarith [pos (even hn)])

theorem sum_weight {n : ℕ} (hn : 0 < n) : 0 ≤ ∑ j ∈ range n, weight (mid n j) := by
  have h : (∑ j ∈ range n, weight (mid n j)) +
      (∑ j ∈ range n, weight (mid n (n-1-j))) = ∑ j ∈ range n, W (mid n j) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun j hj => by
      rw [show mid n (n-1-j) = 1 - mid n j from mid_rev hn (mem_range.mp hj),weight_flip])
  rw [sum_range_reflect (fun j => weight (mid n j))] at h
  linarith [sum_W hn]

end OneRound
