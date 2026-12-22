import OneRound.Transport.Return

/-! # Moving the upper source to 1 -/

noncomputable section
open Set intervalIntegral Filter
open MeasureTheory (volume)
open scoped Topology
namespace OneRound.Transport

variable {w g v : ℝ → ℝ} {s c m G J T : ℝ}

def forward (w : ℝ → ℝ) (s c m x : ℝ) :=
  (∫ y in c..x, (y-m)*(s-w y))/(x-m)

theorem forward_bound (_hc : c ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc 0 c)
    (hs : 0 ≤ s) (cw : Continuous w) (hw : ∀ x ∈ Icc c 1, w x ∈ Icc 0 s)
    {x : ℝ} (hx : x ∈ Icc c 1) :
    forward w s c m x ∈ Icc 0 (s*(x-c)*(1-(x-c)/2)) := by
  unfold forward
  by_cases he : x = m
  · have : x = c := le_antisymm (he.trans_le hm.2) hx.1
    simp [he, show m = c by linarith]
  have hpos := sub_pos.mpr ((hm.2.trans hx.1).lt_of_ne (Ne.symm he))
  have h1 : 0 ≤ ∫ y in c..x, (y-m)*(s-w y) := by
    apply integral_nonneg hx.1
    intro y hy
    exact mul_nonneg (sub_nonneg.mpr (hm.2.trans hy.1))
      (sub_nonneg.mpr (hw y ⟨hy.1,hy.2.trans hx.2⟩).2)
  have h2 : (∫ y in c..x, (y-m)*(s-w y)) ≤ ∫ y in c..x, -s*m + s*y := by
    apply integral_mono_on hx.1 (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro y hy
    have h := mul_nonneg (sub_nonneg.mpr (hm.2.trans hy.1)) (hw y ⟨hy.1,hy.2.trans hx.2⟩).1
    linarith
  rw [aff_int] at h2
  refine ⟨div_nonneg h1 hpos.le,(div_le_iff₀ hpos).mpr ?_⟩
  have h3 := mul_nonneg (mul_nonneg hs (sq_nonneg (x-c)))
    (by linarith [hx.2,hm.1] : 0 ≤ 1-(x-m))
  linarith

theorem forward_cont (hc : c ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc 0 c)
    (hs : 0 ≤ s) (cw : Continuous w) (hw : ∀ x ∈ Icc c 1, w x ∈ Icc 0 s) :
    ContinuousOn (forward w s c m) (Icc c 1) := by
  intro x hx
  by_cases he : x = m
  · have h : x = c := le_antisymm (he.trans_le hm.2) hx.1
    clear he
    subst x
    unfold ContinuousWithinAt
    rw [show forward w s c m c = 0 by simp [forward]]
    have h' : Tendsto (fun x : ℝ => s*(x-c)*(1-(x-c)/2)) (𝓝[Icc c 1] c) (𝓝 0) := by
      simpa using (show Continuous (fun x : ℝ => s*(x-c)*(1-(x-c)/2)) by fun_prop).continuousWithinAt
        (s := Icc c 1) (x := c) |>.tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
      (eventually_mem_nhdsWithin.mono fun _ hy => (forward_bound hc hm hs cw hw hy).1)
      (eventually_mem_nhdsWithin.mono fun _ hy => (forward_bound hc hm hs cw hw hy).2)
  have hf : Continuous (fun y => (y-m)*(s-w y)) := by fun_prop
  have ha := integral_hasDerivAt_right (hf.intervalIntegrable c x)
    (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt
  exact (ha.continuousAt.div (continuousAt_id.sub continuousAt_const)
    (sub_ne_zero.mpr he)).continuousWithinAt

theorem forward_deriv (cw : Continuous w) (hm : m ≤ c) {x : ℝ} (hx : c < x) :
    HasDerivAt (forward w s c m) (s - w x - forward w s c m x/(x-m)) x := by
  have hf : Continuous (fun y => (y-m)*(s-w y)) := by fun_prop
  have ha := integral_hasDerivAt_right (hf.intervalIntegrable c x)
    (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt
  have hpos : 0 < x-m := sub_pos.mpr (hm.trans_lt hx)
  unfold forward
  convert ha.fun_div ((hasDerivAt_id' x).sub_const m) hpos.ne' using 1
  field_simp

theorem forward_end (cw : Continuous w) (hm : m < 1) (ej : (J+c/4)*m = c^2/8)
    (h0 : J+c/4+(∫ x in c..1, w x)+T = 1)
    (h1 : c^2/8+(∫ x in c..1, x*w x)+T = 1/2)
    (hs : s*(1-c)^2 = 1) :
    forward w s c m 1 = T + s*(1-c)-1 := by
  unfold forward
  rw [div_eq_iff (by linarith : 1-m ≠ 0)]
  simp_rw [show ∀ y, (y-m)*(s-w y) = -m*s + s*y - (y*w y - m*w y) from fun y => by ring]
  rw [← subint (by fun_prop) (by fun_prop), aff_int, ← subint (by fun_prop) (by fun_prop),
    integral_const_mul]
  linear_combination m*h0 - h1 - ej - hs/2

theorem forward_step (U : Upper g v) (hc : c ∈ Ico (0 : ℝ) 1) (hs : s*(1-c)^2 = 1)
    (cw : Continuous w) (hw : ∀ x ∈ Icc c 1, w x ∈ Icc 0 s)
    (cap : ∀ x ∈ Ioo c 1, s*(x-c)*(1-(x-c)/2) ≤ (h-x)*(w x - s*reserve x))
    (hj : 0 < J)
    (h0 : J+c/4+(∫ x in c..1, w x)+T = 1)
    (h1 : c^2/8+(∫ x in c..1, x*w x)+T = 1/2) :
    s*(∫ x in c..1, up g v x) ≤ J*g 0 + 1/4*(∫ x in (0:ℝ)..c, g x) +
      (∫ x in c..1, w x*g x) + (T+s*(1-c)-1)*v 1 := by
  let m := c^2/8/(J+c/4)
  let G := (J*g 0+1/4*(∫ x in (0:ℝ)..c, g x))/(J+c/4)
  have hp : 0 < J+c/4 := by linarith [hc.1]
  have hm : m ∈ Icc 0 c := by
    refine ⟨div_nonneg (by positivity) hp.le,(div_le_iff₀ hp).mpr ?_⟩
    nlinarith [hc.1]
  have ej : (J+c/4)*m = c^2/8 := mul_div_cancel₀ _ hp.ne'
  have eg : (J+c/4)*G = J*g 0+1/4*(∫ x in (0:ℝ)..c, g x) := mul_div_cancel₀ _ hp.ne'
  have ht : Above g (-0.5) c m G := by
    intro A B hl
    have a := aff_mono hc.1 U.cg (fun y hy => hl y ⟨by linarith [hy.1],hy.2⟩)
    have b := mul_le_mul_of_nonneg_left (hl 0 ⟨by norm_num,hc.1⟩) hj.le
    apply le_of_mul_le_mul_left _ hp
    linarith only [a,b,eg,congrArg (· * B) ej]
  have cs : 0 ≤ s := (hw c ⟨le_rfl,hc.2.le⟩).1.trans (hw c ⟨le_rfl,hc.2.le⟩).2
  have a := ascend (s := fun _ => s) U hc.1 hc.2.le (by norm_num) ht hm.2 cw continuous_const
    (forward_cont ⟨hc.1,hc.2.le⟩ hm cs cw hw) (by
      intro x hx
      obtain ⟨hn,hu⟩ := forward_bound ⟨hc.1,hc.2.le⟩ hm cs cw hw (Ioo_subset_Icc_self hx)
      exact ⟨hn,hu.trans (cap x hx),forward_deriv cw hm.2 hx.1⟩)
  rw [forward_end cw (hm.2.trans_lt hc.2) ej h0 h1 hs,
    show forward w s c m c = 0 by simp [forward], integral_const_mul,
    ← subint continuous_const cw, integral_const, smul_eq_mul] at a
  linarith only [a,eg,congrArg (· * G) h0]

end OneRound.Transport
