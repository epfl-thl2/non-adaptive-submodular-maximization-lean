import OneRound.Transport.Tail

/-! # A family of downward transports with a single change of sign -/

noncomputable section
open Set intervalIntegral Filter
open MeasureTheory (volume)
open scoped Topology

namespace OneRound.Transport

theorem twice {a b : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x :=
  integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem splitI (a b c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in a..b, f x) + (∫ x in b..c, f x) = ∫ x in a..c, f x :=
  integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

theorem int0 {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ x ∈ Ioo a b, 0 ≤ f x) : 0 ≤ ∫ x in a..b, f x := by
  simpa only [integral_zero] using integral_mono_on_of_le_Ioo hab
    (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    (μ := volume) h

theorem int_aff {a b m : ℝ} {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ y in a..b, (m-y)*(1-w y)) =
    m*(b-a) - (b^2-a^2)/2 - m*(∫ y in a..b, w y) + ∫ y in a..b, y*w y := by
  simp_rw [show ∀ y, (m-y)*(1-w y) = m - y - m * w y + y*w y from fun y => by ring]
  rw [twice (by fun_prop) (by fun_prop), ← subint (by fun_prop) (by fun_prop),
      ← subint (by fun_prop) (by fun_prop), integral_const_mul, integral_const, integral_id,
      smul_eq_mul]
  ring

/-- One slab of the return flow. An incoming amount q at b has moment q(m-b). -/
def back (w : ℝ → ℝ) (b m q x : ℝ) :=
  (q*(m-b) + ∫ y in x..b, (m-y)*(1-w y))/(m-x)

variable {g d w : ℝ → ℝ} {a b c m G q : ℝ}

theorem back_bound (hc : Continuous w) (hm : b ≤ m)
    (hq : q ∈ Icc 0 (3/8*(m-b))) (hw : ∀ y ∈ Ioo a b, w y ∈ Icc (1/4:ℝ) 1)
    {x : ℝ} (hx : x ∈ Icc a b) : back w b m q x ∈ Icc 0 (3/8*(m-x)) := by
  have hxb := hx.2
  have hx' : x ≤ m := hxb.trans hm
  unfold back
  by_cases he : x = m
  · subst x; simp
  have hpos := sub_pos.mpr (hx'.lt_of_ne he)
  have h1 : 0 ≤ ∫ y in x..b, (m-y)*(1-w y) := by
    apply int0 hxb (by fun_prop)
    intro y hy
    exact mul_nonneg (sub_nonneg.mpr (hy.2.le.trans hm))
      (sub_nonneg.mpr (hw y ⟨hx.1.trans_lt hy.1,hy.2⟩).2)
  have h2 : (∫ y in x..b, (m-y)*(1-w y)) ≤ ∫ y in x..b, 3/4*m + (-3/4)*y := by
    apply integral_mono_on_of_le_Ioo hxb (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro y hy
    have hl := (hw y ⟨hx.1.trans_lt hy.1,hy.2⟩).1
    nlinarith [mul_nonneg (sub_nonneg.mpr (hy.2.le.trans hm)) (sub_nonneg.mpr hl)]
  rw [aff_int] at h2
  exact ⟨div_nonneg (add_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hm)) h1) hpos.le,
    (div_le_iff₀ hpos).mpr (by nlinarith [mul_le_mul_of_nonneg_right hq.2 (sub_nonneg.mpr hm)])⟩

theorem back_cont (hc : Continuous w) (hm : b ≤ m)
    (hq : q ∈ Icc 0 (3/8*(m-b))) (hw : ∀ y ∈ Ioo a b, w y ∈ Icc (1/4:ℝ) 1) :
    ContinuousOn (back w b m q) (Icc a b) := by
  intro x hx
  by_cases he : x = m
  · subst x
    unfold ContinuousWithinAt
    rw [show back w b m q m = 0 from by simp [back]]
    have h : Tendsto (fun x : ℝ => 3/8*(m-x)) (𝓝[Icc a b] m) (𝓝 0) := by
      simpa using (show Continuous (fun x : ℝ => 3/8*(m-x)) by fun_prop).continuousWithinAt
        (s := Icc a b) (x := m) |>.tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (eventually_mem_nhdsWithin.mono fun _ hy => (back_bound hc hm hq hw hy).1)
      (eventually_mem_nhdsWithin.mono fun _ hy => (back_bound hc hm hq hw hy).2)
  have hf : Continuous (fun y => (m-y)*(1-w y)) := by fun_prop
  have ha := integral_hasDerivAt_left (hf.intervalIntegrable x b)
    (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt
  exact ((continuousAt_const.add ha.continuousAt).div
    (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr (Ne.symm he))).continuousWithinAt

theorem back_deriv (hc : Continuous w) (hm : b ≤ m) {x : ℝ} (hx : x < b) :
    HasDerivAt (back w b m q) (w x - 1 + back w b m q x/(m-x)) x := by
  have hf : Continuous (fun y => (m-y)*(1-w y)) := by fun_prop
  have ha := integral_hasDerivAt_left (hf.intervalIntegrable x b)
    (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt
  have hpos : 0 < m-x := sub_pos.mpr (hx.trans_le hm)
  unfold back
  convert (ha.const_add (q*(m-b))).fun_div ((hasDerivAt_id' x).const_sub m) hpos.ne' using 1
  field_simp
  ring

theorem back_step (D : Lower g d) (hc : Continuous w)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (ht : Below g b 1 m G)
    (hm : m ∈ Icc b 1) (hq : q ∈ Icc 0 (3/8*(m-b))) (hw : ∀ y ∈ Ioo a b, w y ∈ Icc (1/4:ℝ) 1) :
    (∫ x in a..b, w x * g x) - (∫ x in a..b, down g d x) -
      ((∫ x in a..b, w x) - (b-a))*G ≤ q*(d b-G) - back w b m q a*(d a-G) := by
  have h := descend (s := fun _ => 1) (r := fun x => reserve (1-x))
    D (by linarith : -0.5 ≤ a) hab hb ht hm.1 hc continuous_const
    (reserve_cont.comp (continuous_const.sub continuous_id')) (back_cont hc hm.1 hq hw) (by
      intro x hx
      obtain ⟨hn,hu⟩ := back_bound hc hm.1 hq hw (Ioo_subset_Icc_self hx)
      refine ⟨hn, ?_, back_deriv hc hm.1 hx.2⟩
      have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hx.1.le,hx.2.le.trans hb⟩
      have hmx := hm.2
      have h1 := capacity hx'
      have h2 := mul_le_mul_of_nonneg_left (hw x hx).1 (by linarith [k_lo,hx'.1] : 0 ≤ k+x)
      linarith)
  have hj : back w b m q b = q := by
    by_cases hh : m = b
    · have h0 : q = 0 := by linarith [hq.1,hq.2]
      simp [back,h0]
    simp [back, sub_ne_zero.mpr hh]
  simp only [hj, one_mul, ← subint hc continuous_const, integral_const, smul_eq_mul, mul_one] at h
  exact h

end OneRound.Transport
