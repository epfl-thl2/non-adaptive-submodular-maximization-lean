import OneRound.Algorithm.Chains
import OneRound.Algorithm.Recursion

/-!
# Simultaneous comparison for omitted coordinates

A finite concavity proof replaces the common stopped path. At a fixed record, interpolate
between the highest of the remaining thresholds and the next record. At the former
endpoint remove one coordinate. At the latter use the induction hypothesis for the next
record. The lines of all coordinates still pending are affine throughout this interval.
-/

noncomputable section
open Finset
open scoped Classical
namespace OneRound
open Grid

variable {α : Type} [Fintype α] {f : Set α → ℝ}

def curve (f : Set α → ℝ) (i : α) (x : ℝ) := marg f i (pivot (max (-1) (min 2 x)))

theorem curve_at {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 2) (f : Set α → ℝ) (i : α) :
    curve f i x = marg f i (pivot x) := by
  simp only [curve,min_eq_right hx.2,max_eq_right hx.1]

theorem Valid.stop_one (hf : Valid f) (O : Set α) {B : Finset α} (hB : ∀ i ∈ B, i ∈ O)
    {i : α} (hi : i ∈ B) {t y : ℝ} (ht : UnitI t) (hy : UnitI y) (hyt : y ≤ t) :
    F f (state O (B.erase i) t y) - F f (state O B t y) ≤ (1-t)*marg f i y := by
  have a := hf.raise_cost (state_box O B ht hy) (state_box O (B.erase i) ht hy)
    hy (fun j => by unfold state diag; split_ifs <;> linarith [hy.2]) (sub_nonneg.mpr ht.2) {i} (by
      intro j
      by_cases e : j = i
      · subst j; simp [state,hi,hB i hi]
      · simp [state,e])
  simpa using a

def line (u s A B y : ℝ) := avg ((u-y)/(u-s)) A B

theorem line_bottom {s u : ℝ} (h : s < u) (A B : ℝ) : line u s A B s = A := by
  simp [line, avg, (sub_pos.mpr h).ne']

theorem line_top (s u A B : ℝ) : line u s A B u = B := by simp [line,avg]

theorem line_identity (s u A B l y : ℝ) :
    (u-l)*line u s A B y = (u-y)*line u s A B l + (y-l)*B := by
  unfold line avg
  by_cases h : u - s = 0
  · simp [h]; ring
  field_simp
  ring

theorem Valid.thresholds (hf : Valid f) (O : Set α)
    {t u : ℝ} (ht : UnitI t) (hu : UnitI u) (htu : t < u)
    (s W : α → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ t)
    (top : ∀ B : Finset α, (∀ i ∈ B, i ∈ O) →
      (1-u)*f O ≤ F f (state O B t u) + (1-t)*∑ i ∈ B, W i)
    (B : Finset α) (hB : ∀ i ∈ B, i ∈ O) {y : ℝ} (hy : UnitI y) (hyu : y ≤ u)
    (hsy : ∀ i ∈ B, s i ≤ y) :
    (1-y)*f O ≤ F f (state O B t y) + (1-t)*∑ i ∈ B, line u (s i) (marg f i (s i)) (W i) y := by
  induction B using Finset.strongInductionOn generalizing y with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with he|hne
    · subst B
      simpa [state,blocks] using hf.complete O hy
    obtain ⟨i,hi,hmax⟩ := B.exists_max_image s hne
    have hsi := hs i
    have hsu := hsi.2.trans_lt htu
    have hi' : UnitI (s i) := ⟨hsi.1,hsi.2.trans ht.2⟩
    have a := ih (B.erase i) (erase_ssubset hi) (fun j hj => hB j (mem_of_mem_erase hj))
      hi' hsu.le (fun j hj => hmax j (mem_of_mem_erase hj))
    let w (z : ℝ) (j : α) := line u (s j) (marg f j (s j)) (W j) z
    have b : (1-s i)*f O ≤ F f (state O B t (s i)) + (1-t)*∑ j ∈ B, w (s i) j := by
      rw [← sum_erase_add _ _ hi,show w (s i) i = marg f i (s i) from line_bottom hsu _ _]
      unfold w
      linarith only [a,hf.stop_one O hB hi ht hi' hsi.2]
    have c := top B hB
    have e : (u-s i)*(∑ j ∈ B, w y j) =
        (u-y)*(∑ j ∈ B, w (s i) j) + (y-s i)*(∑ j ∈ B, W j) := by
      simp only [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j _ => line_identity _ _ _ _ _ _
    have d := hf.state_interpolate O B ht hi' hu (hsy i hi) hyu hsu
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hsu)
    change (u-s i)*((1-y)*f O) ≤ (u-s i)*(F f (state O B t y)+(1-t)*∑ j ∈ B, w y j)
    linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hyu),
      mul_le_mul_of_nonneg_left c (sub_nonneg.mpr (hsy i hi)),d,congrArg ((1-t)*·) e]

theorem Valid.record_step (hf : Valid f) (O : Set α)
    {t u : ℝ} (ht : UnitI t) (hu : UnitI u) (htu : t < u) (ht1 : t < 1) (R : α → ℝ)
    (top : ∀ B : Finset α, (∀ i ∈ B, i ∈ O) →
      (1-u)*f O ≤ F f (state O B u u) + (1-u)*∑ i ∈ B, R i)
    (B : Finset α) (hB : ∀ i ∈ B, i ∈ O) :
    (1-u)*f O ≤ F f (state O B t u) +
      (1-t)*∑ i ∈ B, avg ((u-t)/(1-t)) (marg f i t) (R i) := by
  have a := hf.raise_cost (state_box O B ht hu) (state_box O B hu hu)
    ht (fun j => by unfold state diag; split_ifs <;> linarith [ht.2]) (sub_nonneg.mpr htu.le) B
    (fun i => by unfold state; split_ifs <;> ring)
  have e : (1-t)*(∑ i ∈ B, avg ((u-t)/(1-t)) (marg f i t) (R i)) =
      (u-t)*(∑ i ∈ B, marg f i t) + (1-u)*(∑ i ∈ B, R i) := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := sub_pos.mpr ht1
    unfold avg
    field_simp
    ring
  rw [e]
  linarith [top B hB]

theorem Valid.immediate_all (hf : Valid f) (O : Set α) {t : ℝ} (ht : UnitI t)
    (B : Finset α) (hB : ∀ i ∈ B, i ∈ O) :
    (1-t)*f O ≤ F f (state O B t t) + (1-t)*∑ i ∈ B, marg f i t := by
  have a := hf.raise_cost (state_box O B ht ht) (blocks_box O (show UnitI 1 from ⟨zero_le_one,le_rfl⟩) ht)
    ht (fun j => by unfold state diag; split_ifs <;> linarith [ht.2]) (sub_nonneg.mpr ht.2) B (by
      intro i; by_cases hi : i ∈ B
      · simp [blocks,state,hi,hB _ hi]
      · simp [blocks,state,hi])
  linarith [hf.complete O ht]

theorem record_prob {N j : ℕ} :
    (pivot (atX N (j+1))-pivot (atX N j))/(1-pivot (atX N j)) = record N j := by
  rw [atX_succ,pivot_add,pivot_top,add_sub_cancel_left,record]
  exact mul_div_mul_right _ _ L_pos.ne'

theorem hit_prob {N j i : ℕ} :
    (pivot (atX N (j+1))-pivot (atX N j))/(pivot (atX N (j+1))-pivot (pt N i)) =
      hit N j i := by
  have a (x y : ℝ) : pivot x - pivot y = (x-y)*L := by unfold pivot; ring
  rw [a,a,mul_div_mul_right _ _ L_pos.ne',atX_succ,add_sub_cancel_left,hit,atX_succ]

/-- The finite analogue of the omitted-coordinate comparison. -/
theorem Valid.joint (hf : Valid f) (O : Set α) {N j : ℕ} (hN : 0 < N) (hj : j ≤ 2*N)
    (B : Finset α) (hB : ∀ i ∈ B, i ∈ O) :
    (1-pivot (atX N j))*f O ≤ F f (state O B (pivot (atX N j)) (pivot (atX N j))) +
      (1-pivot (atX N j))*∑ i ∈ B, V N (curve f i) j := by
  induction hj using Nat.decreasingInduction generalizing B with
  | self =>
    have h : pt N (3*N) = atX N (2*N) := by rw [show 3*N = N+2*N by omega,pt_eq hN]
    simp only [V,val_top,samples,h,curve_at (x_range hN le_rfl)]
    exact hf.immediate_all O (pivot_box (x_range hN le_rfl)) B hB
  | of_succ j hj ih =>
    let t := pivot (atX N j)
    let u := pivot (atX N (j+1))
    have ht : UnitI t := pivot_box (x_range hN hj.le)
    have hu : UnitI u := pivot_box (x_range hN hj)
    have htu : t < u := pivot_strict (atX_strict hN (Nat.lt_succ_self _))
    let R := fun i => V N (curve f i) (j+1)
    let W := fun i => avg ((u-t)/(1-t)) (marg f i t) (R i)
    choose l hl el using fun i => val_eq hj (samples N (curve f i))
    let s := fun i => pivot (pt N (l i))
    have hr (i : α) : pt N (l i) ∈ Set.Icc (-1:ℝ) 2 := pt_bounds hN (by have := hl i; omega)
    have hs (i : α) : 0 ≤ s i ∧ s i ≤ t :=
      ⟨(pivot_box (hr i)).1,pivot_strict.monotone (pt_le hN (hl i))⟩
    have he (i : α) : V N (curve f i) j = line u (s i) (marg f i (s i)) (W i) t := by
      unfold V
      rw [el i]
      unfold line W t u s
      rw [record_prob,hit_prob]
      unfold R V cost next
      simp only [samples,curve_at (hr i),pt_eq hN,curve_at (x_range hN hj.le)]
    simp_rw [he]
    exact hf.thresholds O ht hu htu s W hs (hf.record_step O ht hu htu
      (htu.trans_le hu.2) R ih) B hB ht htu.le (fun i _ => (hs i).2)

end OneRound
