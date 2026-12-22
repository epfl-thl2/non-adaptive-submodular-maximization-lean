import OneRound.Transport.Return

/-! # Matching the portion of the charge that lies in the pivot interval -/

noncomputable section
open Set intervalIntegral
open MeasureTheory (volume)
namespace OneRound.Transport

variable {g d w : ℝ → ℝ} {a b c m G P J T : ℝ}

/-- The part of the demand above 1 in density, together with the atom T at 1. -/
def excess (w : ℝ → ℝ) (b T : ℝ) (g : ℝ → ℝ) :=
  T*g 1 + ∫ x in b..(1:ℝ), (w x - 1)*g x

theorem excess_mono {f : ℝ → ℝ} (hb : b ≤ 1) (cw : Continuous w)
    (hw : ∀ x ∈ Ioo b 1, 1 ≤ w x) (ht : 0 ≤ T)
    (cf : Continuous f) (cg : Continuous g) (hle : ∀ x ∈ Icc b 1, f x ≤ g x) :
    excess w b T f ≤ excess w b T g := by
  apply add_le_add (mul_le_mul_of_nonneg_left (hle 1 ⟨hb,le_rfl⟩) ht)
  exact integral_mono_on_of_le_Ioo hb (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x hx =>
      mul_le_mul_of_nonneg_left (hle x (Ioo_subset_Icc_self hx)) (sub_nonneg.mpr (hw x hx)))

theorem excess_aff (cw : Continuous w) (A B : ℝ) :
    excess w b T (fun y => A+B*y) =
    A * excess w b T (fun _ => 1) + B * excess w b T id := by
  unfold excess
  simp_rw [show ∀ y, (w y - 1)*(A+B*y) = A*((w y - 1)*1) + B*((w y - 1)*id y)
    from fun y => by dsimp; ring]
  rw [twice (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul]
  dsimp; ring

theorem target (hb : b ∈ Icc (0 : ℝ) 1) (cw : Continuous w)
    (hw : ∀ x ∈ Ioo b 1, 1 ≤ w x) (ht : 0 < T) (cg : Continuous g) :
    ∃ P m G, 0 < P ∧ 0 < m ∧ m ∈ Icc b 1 ∧ Below g b 1 m G ∧
      P = T + (∫ x in b..1, w x) - (1-b) ∧
      P*m = T + (∫ x in b..1, x*w x) - (1-b^2)/2 ∧ P*G = excess w b T g := by
  let P := excess w b T (fun _ => 1)
  let m := excess w b T id / P
  let G := excess w b T g / P
  have p : 0 < P := by
    have h := int0 (f := fun x => (w x-1)*1) hb.2 (by fun_prop)
      (fun x hx => mul_nonneg (sub_nonneg.mpr (hw x hx)) zero_le_one)
    unfold P excess
    linarith
  have em : P*m = excess w b T id := mul_div_cancel₀ _ p.ne'
  have eg : P*G = excess w b T g := mul_div_cancel₀ _ p.ne'
  have ep : P = T + (∫ x in b..1, w x) - (1-b) := by
    unfold P excess
    simp only [mul_one, ← subint cw continuous_const, integral_const, smul_eq_mul]
    ring
  have mm : 0 < m := by
    have h := int0 (f := fun x => (w x-1)*id x) hb.2 (by fun_prop)
      (fun x hx => mul_nonneg (sub_nonneg.mpr (hw x hx)) (hb.1.trans hx.1.le))
    apply pos_of_mul_pos_right _ p.le
    rw [em]
    exact add_pos_of_pos_of_nonneg (by simpa) h
  have hmb : b ≤ m := by
    have h := excess_mono hb.2 cw hw ht.le (f := fun _ => b) (g := id)
      continuous_const continuous_id (fun _ hx => hx.1)
    have he : excess w b T (fun _ => b) = b*P := by
      simpa [P] using excess_aff (b := b) (T := T) cw b 0
    rw [← em, he, mul_comm b] at h
    exact le_of_mul_le_mul_left h p
  have hm1 : m ≤ 1 := by
    have h := excess_mono hb.2 cw hw ht.le (f := id) (g := fun _ => 1)
      continuous_id continuous_const (fun _ hx => hx.2)
    change _ ≤ P at h
    exact le_of_mul_le_mul_left (by rw [em,mul_one]; exact h) p
  refine ⟨P,m,G,p,mm,⟨hmb,hm1⟩,?_,ep,?_,eg⟩
  · intro A B hl
    have h := excess_mono hb.2 cw hw ht.le cg (g := fun y => A+B*y) (by fun_prop) hl
    rw [excess_aff cw, ← em, ← eg] at h
    change P*G ≤ A*P + B*(P*m) at h
    exact le_of_mul_le_mul_left (by linarith) p
  rw [em]
  unfold excess
  simp only [id_eq, sub_mul, one_mul]
  rw [← subint (by fun_prop) (by fun_prop), integral_id]
  simp_rw [show ∀ x, w x * x = x * w x from fun x => mul_comm _ _]
  ring

theorem back_origin (cw : Continuous w) (mm : 0 < m)
    (h0 : J+c/4+(∫ x in c..1, w x)+T = 1)
    (h1 : c^2/8+(∫ x in c..1, x*w x)+T = 1/2)
    (ep : P = T + (∫ x in b..1, w x) - (1-b))
    (em : P*m = T + (∫ x in b..1, x*w x) - (1-b^2)/2) (hcb : c ≤ b) (hm : b ≤ m) :
    back (fun _ => 1/4) c m (back w b m 0 c) 0 = J := by
  have hb : back w b m 0 c * (m-c) = ∫ y in c..b, (m-y)*(1-w y) := by
    by_cases h : c = m
    · have : b = c := by linarith
      subst b
      simp [back]
    simp [back, sub_ne_zero.mpr (Ne.symm h)]
  unfold back at *
  rw [hb, int_aff cw, int_aff continuous_const, integral_const, smul_eq_mul,
    integral_mul_const, integral_id]
  rw [div_eq_iff (by linarith : m-0 ≠ 0)]
  have e0 := splitI c b 1 cw
  have e1 := splitI c b 1 (f := fun x => x*w x) (by fun_prop)
  linear_combination h1 - m * h0 - m * ep + em - m * e0 + e1

theorem middle (D : Lower g d) (cw : Continuous w) (hc : c ∈ Icc (0:ℝ) 1)
    (hj : 0 ≤ J) (ht : 0 < T)
    (h0 : J+c/4+(∫ x in c..1, w x)+T = 1)
    (h1 : c^2/8+(∫ x in c..1, x*w x)+T = 1/2)
    (hb : b ∈ Icc c 1) (hl : ∀ x ∈ Ioo c b, w x ∈ Icc (1/4:ℝ) 1)
    (hr : ∀ x ∈ Ioo b 1, 1 ≤ w x) :
    J*g 0 + (1/4)*(∫ x in (0:ℝ)..c, g x) + (∫ x in c..1, w x*g x) + T*g 1 ≤
      ∫ x in (0:ℝ)..1, down g d x := by
  obtain ⟨P,m,G,_,mm,hm,hg,ep,em,eg⟩ := target ⟨hc.1.trans hb.1,hb.2⟩ cw hr ht D.cg
  have hq : (0:ℝ) ∈ Icc 0 (3/8*(m-b)) := ⟨le_rfl, by linarith [hm.1]⟩
  have h2 := back_step D cw hc.1 hb.1 hb.2 hg hm hq hl
  have hg' : Below g c 1 m G := fun A B h => hg A B fun y hy => h y ⟨hb.1.trans hy.1, hy.2⟩
  have h3 := back_step (w := fun _ => 1/4) D continuous_const le_rfl hc.1 hc.2 hg'
    ⟨hb.1.trans hm.1,hm.2⟩ (back_bound cw hm.1 hq hl ⟨le_rfl,hb.1⟩)
    (fun _ _ => ⟨le_rfl,by norm_num⟩)
  rw [back_origin cw mm h0 h1 ep em hb.1 hm.1, integral_const_mul, integral_const,
    smul_eq_mul] at h3
  have e0 := splitI c b 1 cw
  have e1 := splitI c b 1 (f := fun x => w x*g x) (cw.mul D.cg)
  have e2 := splitI 0 c b D.cl
  have e3 := splitI 0 b 1 D.cl
  have e4 : (∫ x in b..1, g x) ≤ ∫ x in b..1, down g d x :=
    integral_mono_on hb.2 (D.cg.intervalIntegrable _ _) (D.cl.intervalIntegrable _ _)
      (fun x hx => D.g_le ⟨by linarith [hx.1,hb.1,hc.1],hx.2⟩)
  have e5 := mul_le_mul_of_nonneg_left (D.le 0 ⟨by norm_num,by norm_num⟩) hj
  unfold excess at eg
  simp only [sub_mul,one_mul, ← subint (show Continuous (fun x => w x*g x) from cw.mul D.cg) D.cg] at eg
  have p0 : J+c/4+(∫ x in c..b, w x)-b = -P := by linarith
  linarith only [e1,e2,e3,e4,e5,h2,h3,eg,congrArg (· * G) p0]

end OneRound.Transport
