import OneRound.Transport.Balance

/-!
# Moving the atom at 1 into the right tail

The downward comparison uses density 1/4 on [-1/2, 1], mass 7/48 at -1/2
and mass 23/48 at 1. The remaining law after deleting the last atom has mean 1/25.
-/

noncomputable section
open Set intervalIntegral
namespace OneRound.Transport

variable {g d v : ℝ → ℝ}

theorem capacity {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    3/8*(1-x) ≤ (k+x)*(1/4 - reserve (1-x)) := by
  by_cases h : x ≤ 0.2
  · rw [reserve_zero (by linarith : 0.8 ≤ 1-x)]
    linarith [k_lo,hx.1]
  · have hn : 0 ≤ k+x := by linarith [k_lo,hx.1]
    nlinarith [k_lo, mul_le_mul_of_nonneg_left (reserve_le (1-x)) hn]

theorem aff_int (a b A B : ℝ) :
    (∫ x in a..b, A + B*x) = (b-a)*A + B*((b^2-a^2)/2) := by
  rw [integral_add (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => B*x) by fun_prop).intervalIntegrable _ _),
    integral_const, integral_const_mul, integral_id, smul_eq_mul]

theorem aff_mono {a b : ℝ} (hab : a ≤ b) {A B : ℝ} (hg : Continuous g)
    (hle : ∀ y ∈ Icc a b, A+B*y ≤ g y) :
    (b-a)*A + B*((b^2-a^2)/2) ≤ ∫ x in a..b, g x := by
  rw [← aff_int]
  exact integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hg.intervalIntegrable _ _) hle

def tailMean (g : ℝ → ℝ) :=
  (12 * (∫ x in (-0.5 : ℝ)..1, g x) + 7*g (-0.5))/25

theorem tail_above (cg : Continuous g) : Above g (-0.5) 1 (1/25) (tailMean g) := by
  intro A B h
  have h1 := aff_mono (by norm_num : (-0.5 : ℝ) ≤ 1) cg h
  have h2 := h (-0.5) ⟨le_rfl,by norm_num⟩
  unfold tailMean
  linarith

theorem below_one {b : ℝ} (hb : b ≤ 1) : Below g b 1 1 (g 1) :=
  fun _ _ h => h 1 ⟨hb,le_rfl⟩

theorem tail_down_pos (D : Lower g d) :
    (1/4)*(∫ x in (0:ℝ)..1, g x) + 3/8*g 1 + 3/8*d 0 ≤
      ∫ x in (0:ℝ)..1, down g d x := by
  have a := descend (H := fun x => 3/8*(1-x)) (s := fun _ => 1) (w := fun _ => 1/4)
    (r := fun x => reserve (1-x)) (a := 0) (b := 1) D (by norm_num) zero_le_one le_rfl
    (below_one le_rfl) le_rfl continuous_const continuous_const
    (reserve_cont.comp (continuous_const.sub continuous_id')) (by fun_prop) (by
      intro x hx
      refine ⟨by linarith [hx.2], by simpa using capacity (Ioo_subset_Icc_self hx), ?_⟩
      have hx' : 1-x ≠ 0 := by linarith [hx.2]
      convert ((hasDerivAt_id' x).const_sub 1).const_mul (3/8) using 1
      field_simp
      ring)
  simp only [integral_const_mul, integral_const, smul_eq_mul, one_mul] at a
  unfold down
  linarith

def tailFlow (x : ℝ) := (3/8 + x/4 - x^2/8)/(1-x)

theorem tail_flow {x : ℝ} (hx : x ∈ Ioo (-0.5:ℝ) 0) :
    0 ≤ tailFlow x ∧ tailFlow x ≤ (k+x)*(1/4 - 0*reserve (1-x)) ∧
      HasDerivAt tailFlow (1/4 - 0 + tailFlow x/(1-x)) x := by
  have hx' : 0 < 1-x := by linarith [hx.2]
  have hxx : x^2 ≤ -x/2 := by nlinarith [hx.1,hx.2]
  unfold tailFlow
  refine ⟨div_nonneg (by linarith [hx.1]) hx'.le, (div_le_iff₀ hx').mpr ?_, ?_⟩
  · nlinarith [hx.2, mul_le_mul_of_nonneg_right k_lo.le hx'.le]
  · have hp := (((hasDerivAt_id' x).div_const 4).const_add (3/8)).sub
      (((hasDerivAt_id' x).pow 2).div_const 8)
    convert hp.fun_div ((hasDerivAt_id' x).const_sub 1) hx'.ne' using 1
    simp only [Pi.sub_apply, Pi.pow_apply]
    field_simp
    ring

theorem tail_down (D : Lower g d) :
    25/48*tailMean g + 23/48*g 1 ≤ ∫ x in (0:ℝ)..1, down g d x := by
  have a := descend (H := tailFlow) (s := fun _ => 0) (w := fun _ => 1/4)
    (r := fun x => reserve (1-x)) (a := -0.5) (b := 0) D le_rfl (by norm_num) zero_le_one
    (below_one zero_le_one) zero_le_one continuous_const continuous_const
    (reserve_cont.comp (continuous_const.sub continuous_id'))
    (by
      unfold tailFlow
      exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => by
        dsimp; linarith [hx.2])) (fun _ hx => tail_flow hx)
  simp only [integral_const_mul, integral_const, smul_eq_mul, zero_mul, tailFlow] at a
  have b := tail_down_pos D
  have e := integral_add_adjacent_intervals (D.cg.intervalIntegrable (-0.5) 0)
    (D.cg.intervalIntegrable 0 1) (μ := MeasureTheory.volume)
  have le := D.le (-0.5) ⟨le_rfl,by norm_num⟩
  unfold tailMean
  linarith

def highFlow (c x : ℝ) := ((1+c-1/25)^2-(x-1/25)^2)/(2*(x-1/25))

theorem high_flow {c x : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (hx : x ∈ Ioo 1 (1+c)) :
    0 ≤ highFlow c x ∧ highFlow c x ≤ (h-x)*(1 - 0*reserve x) ∧
      HasDerivAt (highFlow c) (0 - 1 - highFlow c x/(x-1/25)) x := by
  have h0 : 0 < x-1/25 := by linarith [hx.1]
  have h1 : 0 < 2*(x-1/25) := by linarith
  unfold highFlow
  refine ⟨div_nonneg (by nlinarith [hx.2]) h1.le, (div_le_iff₀ h1).mpr ?_, ?_⟩
  · have h2 : x < 2 := by linarith [hx.2,hc.2]
    have h3 : (1+c-1/25)^2 ≤ (2-1/25 : ℝ)^2 := by nlinarith [hc.1,hc.2]
    nlinarith [hx.1, mul_le_mul_of_nonneg_right h_lo.le h1.le]
  · have hp := (hasDerivAt_id' x).sub_const (1/25)
    convert ((hp.pow 2).const_sub ((1+c-1/25)^2)).fun_div (hp.const_mul 2) h1.ne' using 1
    simp only [Pi.pow_apply]
    generalize x-1/25 = t at h0 ⊢
    field_simp
    ring

theorem tail (U : Upper g v) (D : Lower g d) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    (c+c^2)*v 1 ≤ (∫ x in (1:ℝ)..1+c, g x) + c^2*(∫ x in (0:ℝ)..1, down g d x) := by
  have a := ascend (H := highFlow c) (w := fun _ => 1) (s := fun _ => 0) (a := 1) (b := 1+c)
    U zero_le_one (by linarith [hc.1]) (by linarith [hc.2]) (tail_above U.cg)
    (by norm_num) continuous_const continuous_const
    (by
      unfold highFlow
      exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => by
        dsimp; linarith [hx.1])) (fun _ hx => high_flow hc hx)
  simp only [zero_mul, one_mul, integral_zero, integral_const, smul_eq_mul, highFlow,
    sub_self, zero_div] at a
  norm_num at a
  have b := mul_le_mul_of_nonneg_left (tail_down D) (sq_nonneg c)
  have e := mul_le_mul_of_nonneg_left (U.le 1 ⟨by norm_num, by norm_num⟩) (sq_nonneg c)
  linarith only [a,b,e]

end OneRound.Transport
