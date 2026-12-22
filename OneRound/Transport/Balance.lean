import OneRound.Constants
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# An elementary balance inequality

Instead of stopped paths we use two piecewise differentiable envelopes. The grid recursion
will supply them. Multiplication by an active mass and ordinary one-dimensional calculus
turn their local inequalities into comparisons of integrals.
-/

noncomputable section
open Set intervalIntegral
open MeasureTheory (volume)
open scoped Classical
namespace OneRound.Transport

/-- The reserve is included only in the charge, not in the differential inequality. -/
def up (g v : ℝ → ℝ) (x : ℝ) := v x + reserve x * (g x - v x)
def down (g d : ℝ → ℝ) (x : ℝ) := d x + reserve (1-x) * (g x - d x)

structure Upper (g v : ℝ → ℝ) : Prop where
  cg : Continuous g
  cv : Continuous v
  le : ∀ x ∈ Icc (0:ℝ) 2, v x ≤ g x
  slope : ∃ s : Finset ℝ, ∀ x ∈ Ioo (0:ℝ) 2, x ∉ s →
    ∃ p, HasDerivAt v p x ∧ ∀ y ∈ Icc (-0.5 : ℝ) x,
      v x - g y ≤ (x-y)*(p + (g x - v x)/(h-x))

structure Lower (g d : ℝ → ℝ) : Prop where
  cg : Continuous g
  cd : Continuous d
  le : ∀ x ∈ Icc (-0.5:ℝ) 1, g x ≤ d x
  slope : ∃ s : Finset ℝ, ∀ x ∈ Ioo (-0.5:ℝ) 1, x ∉ s →
    ∃ p, HasDerivAt d p x ∧ ∀ y ∈ Icc x 1,
      g y - d x ≤ (y-x)*(p + (d x - g x)/(k+x))

variable {g v d : ℝ → ℝ}

theorem Upper.cu (U : Upper g v) : Continuous (up g v) :=
  U.cv.add (reserve_cont.mul (U.cg.sub U.cv))

theorem Lower.cl (D : Lower g d) : Continuous (down g d) := by
  have := D.cd
  have := D.cg
  unfold down
  have := reserve_cont
  fun_prop

theorem Lower.g_le (D : Lower g d) {x : ℝ} (hx : x ∈ Icc (-0.5:ℝ) 1) :
    g x ≤ down g d x := by
  unfold down
  nlinarith [D.le x hx, reserve_le (1-x)]

theorem Upper.reflect (U : Upper (fun x => -g (1-x)) v) :
    Lower g (fun x => -v (1-x)) where
  cg := by
    have hc := U.cg
    have ha : Continuous (fun x => -(-g (1-(1-x)))) := hc.comp (continuous_const.sub continuous_id') |>.neg
    simpa using ha
  cd := by have := U.cv; fun_prop
  le x hx := by
    have a := U.le (1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [sub_sub_cancel] at a
    linarith
  slope := by
    obtain ⟨s,hs⟩ := U.slope
    refine ⟨s.image (fun y => 1-y), ?_⟩
    intro x hx hxs
    have hxs' : 1-x ∉ s := fun e => hxs (Finset.mem_image.mpr ⟨1-x, e, by ring⟩)
    obtain ⟨p, hp, hi⟩ := hs (1-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ hxs'
    refine ⟨p, ?_, ?_⟩
    · simpa [Function.comp_def] using (hp.comp x ((hasDerivAt_id' x).const_sub 1)).neg
    intro y hy
    have a := hi (1-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simp only [sub_sub_cancel, show 1-x-(1-y) = y-x from by ring,
      show h-(1-x) = k+x from by unfold h; ring] at a
    convert a using 1 <;> ring

theorem pw_mono {a b : ℝ} {F : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (s : Finset ℝ)
    (hs : ∀ x ∈ Ioo a b, x ∉ s → ∃ p, HasDerivAt F p x ∧ 0 ≤ p) : F a ≤ F b := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    have hd : ∀ x ∈ interior (Icc a b), ∃ p, HasDerivAt F p x ∧ 0 ≤ p :=
      fun x hx => hs x (by simpa using hx) (by simp)
    have hmon := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
      (fun x hx => (hd x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).choose_spec.1.deriv.symm ▸ (hd x hx).choose_spec.2)
    exact hmon ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  | @insert z s _ ih =>
    by_cases hz : z ∈ Ioo a b
    · exact (ih hz.1.le (hc.mono (Icc_subset_Icc le_rfl hz.2.le))
        (fun x hx hxs => hs x ⟨hx.1,hx.2.trans hz.2⟩ (by simp [hx.2.ne,hxs]))).trans
        (ih hz.2.le (hc.mono (Icc_subset_Icc hz.1.le le_rfl))
          (fun x hx hxs => hs x ⟨hz.1.trans hx.1,hx.2⟩ (by simp [hx.1.ne',hxs])))
    exact ih hab hc fun x hx hxs => hs x hx (by
      have : x ≠ z := by rintro rfl; exact hz hx
      simp [this,hxs])

theorem integrate {a b : ℝ} {F f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Icc a b)) (hf : Continuous f) (s : Finset ℝ)
    (hs : ∀ x ∈ Ioo a b, x ∉ s → ∃ p, HasDerivAt F p x ∧ f x ≤ p) :
    (∫ x in a..b, f x) ≤ F b - F a := by
  have ha (x : ℝ) := integral_hasDerivAt_right (hf.intervalIntegrable a x)
    (hf.stronglyMeasurableAtFilter volume _) hf.continuousAt
  have hi := pw_mono (F := fun x => F x - ∫ t in a..x, f t) hab
    (hc.sub (fun x _ => (ha x).continuousAt.continuousWithinAt)) s (by
      intro x hx hxs
      obtain ⟨p, hp, hle⟩ := hs x hx hxs
      exact ⟨_, hp.sub (ha x), sub_nonneg.mpr hle⟩)
  simp only [integral_same, sub_zero] at hi
  linarith

/-- Jump targets enter the proof only through their barycenter and the average test.
    This dual definition lets us concatenate mixtures without measure-theoretic machinery. -/
def Above (g : ℝ → ℝ) (a b m G : ℝ) : Prop :=
  ∀ A B : ℝ, (∀ y ∈ Icc a b, A + B*y ≤ g y) → A + B*m ≤ G

def Below (g : ℝ → ℝ) (a b m G : ℝ) : Prop :=
  ∀ A B : ℝ, (∀ y ∈ Icc a b, g y ≤ A + B*y) → G ≤ A + B*m

theorem subint {a b : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, f x) - (∫ x in a..b, g x) = ∫ x in a..b, f x - g x :=
  (integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm

/-- Integrate over one interval with source density s, output density w, flow H.
    The jump law is below a with barycenter m and average G. -/
theorem ascend (U : Upper g v) {a b m G : ℝ} {H w s : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (ht : Above g (-0.5) a m G) (hm : m ≤ a)
    (cw : Continuous w) (cs : Continuous s) (ch : ContinuousOn H (Icc a b))
    (flow : ∀ x ∈ Ioo a b, 0 ≤ H x ∧ H x ≤ (h-x)*(w x - s x * reserve x) ∧
      HasDerivAt H (s x - w x - H x/(x-m)) x) :
    (∫ x in a..b, s x * up g v x) - (∫ x in a..b, w x * g x) -
      (∫ x in a..b, s x - w x)*G ≤ H b * (v b-G) - H a * (v a-G) := by
  obtain ⟨bad,hbad⟩ := U.slope
  have cu := U.cu
  have cg := U.cg
  rw [subint (by fun_prop) (by fun_prop), ← integral_mul_const, subint (by fun_prop) (by fun_prop)]
  refine integrate (F := fun x => H x * (v x - G)) hab
    (ch.mul (U.cv.sub continuous_const).continuousOn)
    (((cs.mul U.cu).sub (cw.mul U.cg)).sub ((cs.sub cw).mul continuous_const)) bad ?_
  intro x hx hxs
  have hxx : x ∈ Ioo (0:ℝ) 2 := ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩
  obtain ⟨p,hp,hs⟩ := hbad x hxx hxs
  obtain ⟨hn,hcap,hd⟩ := flow x hx
  have hx1 : 0 < x-m := sub_pos.mpr (hm.trans_lt hx.1)
  have hx2 : 0 < h-x := by linarith [h_lo,hxx.2]
  let P := p + (g x - v x)/(h-x)
  have ht' := ht (v x - x*P) P (fun y hy => by
    have e : v x - g y ≤ (x-y)*P := hs y ⟨hy.1,hy.2.trans hx.1.le⟩
    linarith)
  have h1 : (v x - G)/(x-m) ≤ P := (div_le_iff₀ hx1).mpr (by linarith)
  have h2 : H x * ((g x - v x)/(h-x)) ≤ (w x - s x * reserve x)*(g x - v x) := by
    rw [← mul_div_assoc, div_le_iff₀ hx2]
    nlinarith [mul_le_mul_of_nonneg_right hcap (sub_nonneg.mpr (U.le x (Ioo_subset_Icc_self hxx)))]
  have h3 := mul_le_mul_of_nonneg_left h1 hn
  rw [← mul_div_assoc, mul_comm (H x), mul_div_assoc] at h3
  refine ⟨_, hd.mul (hp.sub_const G), ?_⟩
  unfold P at h3
  unfold up
  linarith only [h2,h3]

/-- The reflected balance. `r` is the fraction of the source that must stop immediately. -/
theorem descend (D : Lower g d) {a b m G : ℝ} {H w s r : ℝ → ℝ}
    (ha : -0.5 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (ht : Below g b 1 m G) (hm : b ≤ m)
    (cw : Continuous w) (cs : Continuous s) (cr : Continuous r) (ch : ContinuousOn H (Icc a b))
    (flow : ∀ x ∈ Ioo a b, 0 ≤ H x ∧ H x ≤ (k+x)*(w x - s x * r x) ∧
      HasDerivAt H (w x - s x + H x/(m-x)) x) :
    (∫ x in a..b, w x * g x) - (∫ x in a..b, s x * (d x + r x*(g x - d x))) -
      (∫ x in a..b, w x - s x)*G ≤ H b * (d b-G) - H a * (d a-G) := by
  obtain ⟨bad,hbad⟩ := D.slope
  have cd : Continuous (fun x => d x + r x*(g x-d x)) := D.cd.add (cr.mul (D.cg.sub D.cd))
  have cg := D.cg
  rw [subint (by fun_prop) (by fun_prop), ← integral_mul_const, subint (by fun_prop) (by fun_prop)]
  refine integrate (F := fun x => H x * (d x - G)) hab
    (ch.mul (D.cd.sub continuous_const).continuousOn)
    (((cw.mul D.cg).sub (cs.mul cd)).sub ((cw.sub cs).mul continuous_const)) bad ?_
  intro x hx hxs
  have hxx : x ∈ Ioo (-0.5:ℝ) 1 := ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩
  obtain ⟨p,hp,hs⟩ := hbad x hxx hxs
  obtain ⟨hn,hcap,hd⟩ := flow x hx
  have hx1 : 0 < m-x := sub_pos.mpr (hx.2.trans_le hm)
  have hx2 : 0 < k+x := by linarith [k_lo,hxx.1]
  let P := p + (d x - g x)/(k+x)
  have ht' := ht (d x - x*P) P (fun y hy => by
    have e : g y - d x ≤ (y-x)*P := hs y ⟨hx.2.le.trans hy.1,hy.2⟩
    linarith)
  have h1 : (G - d x)/(m-x) ≤ P := (div_le_iff₀ hx1).mpr (by linarith)
  have h2 : H x * ((d x - g x)/(k+x)) ≤ (w x - s x * r x)*(d x - g x) := by
    rw [← mul_div_assoc, div_le_iff₀ hx2]
    nlinarith [mul_le_mul_of_nonneg_right hcap (sub_nonneg.mpr (D.le x (Ioo_subset_Icc_self hxx)))]
  have h3 := mul_le_mul_of_nonneg_left h1 hn
  rw [← mul_div_assoc, mul_comm (H x), mul_div_assoc] at h3
  refine ⟨_, hd.mul (hp.sub_const G), ?_⟩
  unfold P at h3
  dsimp
  linarith only [h2,h3]

end OneRound.Transport
