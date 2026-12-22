import OneRound.Transport.Middle
import OneRound.Transport.Forward

/-!
# The affine density and the scalar transport inequality

No logarithm estimates or numerical certificates are needed. The mass put on [c,1] is
1/4 plus the immediate-stop reserve and a ramp. The two endpoint masses are determined
by the zeroth and first moments.
-/

noncomputable section
open Set intervalIntegral
namespace OneRound.Transport

def rho (c : ℝ) := if c ≤ 0.8 then (0.021:ℝ) else 0
def slope (c : ℝ) := max (1/2 : ℝ) (0.325*(1+c))
def density (c s x : ℝ) := 1/4 + s * rho c + s * slope c * (x-c)
def leftMass (c : ℝ) := 3/8 - rho c/2 - slope c*(1-c)/6
def rightMass (c s : ℝ) := 3/8 - rho c * s * (1-c^2)/2 - slope c * (2+c)/6

variable {s c x : ℝ}

theorem rho_range (c : ℝ) : rho c ∈ Icc (0:ℝ) 0.021 := by
  unfold rho
  split <;> constructor <;> norm_num

theorem slope_range (hc : c ≤ 1) : slope c ∈ Icc (1/2:ℝ) 0.65 :=
  ⟨le_max_left _ _,max_le (by norm_num) (by linarith)⟩

theorem left_pos (hc : c ∈ Icc (0:ℝ) 1) : 0 < leftMass c := by
  unfold leftMass
  nlinarith [(rho_range c).2,(slope_range hc.2).1,(slope_range hc.2).2,hc.1]

theorem right_pos (hc : c ∈ Ico (0:ℝ) 1) (hs : s*(1-c)^2 = 1) : 0 < rightMass c s := by
  have hf : rho c * s * (1-c^2)/2 = rho c * (1+c)/(2*(1-c)) := by
    rw [eq_div_iff (by linarith [hc.2] : (2:ℝ)*(1-c) ≠ 0)]
    linear_combination rho c * (1+c) * hs
  unfold rightMass
  rw [hf]
  by_cases ht : c ≤ 0.8
  · have h1 : rho c * (1+c)/(2*(1-c)) ≤ 0.0945 := by
      rw [div_le_iff₀ (by linarith [hc.2] : 0 < (2:ℝ)*(1-c)),rho,if_pos ht]
      linarith
    have h2 : slope c ≤ 0.585 := max_le (by norm_num) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith [hc.1] : 0 ≤ 2+c)]
  rw [rho,if_neg ht,zero_mul,zero_div]
  nlinarith [hc.2,mul_le_mul_of_nonneg_right (slope_range hc.2.le).2 (by linarith [hc.1] : 0 ≤ 2+c)]

theorem density_cont (c s : ℝ) : Continuous (density c s) := by unfold density; fun_prop

theorem density_bounds (hc : c ∈ Ico (0:ℝ) 1) (hs : 1 ≤ s) (hx : x ∈ Icc c 1) :
    density c s x ∈ Icc (1/4:ℝ) s := by
  unfold density
  have hp : 0 ≤ s := by linarith
  have h0 := (slope_range hc.2.le).1
  have h1 := mul_nonneg hp (rho_range c).1
  have h2 : 0 ≤ s*slope c := mul_nonneg hp (by linarith)
  have h3 := mul_le_mul_of_nonneg_left (rho_range c).2 hp
  have h4 := mul_le_mul_of_nonneg_left (slope_range hc.2.le).2 hp
  constructor
  · linarith [mul_nonneg h2 (sub_nonneg.mpr hx.1)]
  linarith [mul_le_mul_of_nonneg_left (show x-c ≤ 1 by linarith [hx.2,hc.1]) h2]

theorem ramp (hc : c ∈ Ico (0:ℝ) 1) (hx : x ∈ Icc c 1) :
    1-(x-c)/2 ≤ (h-x)*slope c := by
  have hh := h_lo
  have hm := (slope_range hc.2.le).1
  have hb : 0.325*(1+c) ≤ slope c := le_max_right _ _
  have h0 : 0 < 1+c := by linarith [hc.1]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hm),
    mul_nonneg (sub_nonneg.mpr hh.le) (show 0 ≤ slope c by linarith)]

theorem density_cap (hc : c ∈ Ico (0:ℝ) 1) (hs : 0 ≤ s) (hx : x ∈ Ioo c 1) :
    s*(x-c)*(1-(x-c)/2) ≤ (h-x)*(density c s x - s*reserve x) := by
  have hr : reserve x ≤ rho c := by
    unfold rho
    split
    · exact reserve_le x
    · rename_i h
      exact le_of_eq (reserve_zero (by linarith [hx.1]))
  have h1 := mul_le_mul_of_nonneg_left (ramp hc (Ioo_subset_Icc_self hx))
    (mul_nonneg hs (sub_nonneg.mpr hx.1.le))
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hs)
    (by linarith [hx.2,h_lo] : 0 ≤ h-x)
  unfold density
  linarith [hx.2,h_lo]

theorem density_crossing (hc : c ∈ Ico (0:ℝ) 1) (hs : 1 ≤ s) :
    ∃ b ∈ Icc c 1, (∀ x ∈ Ioo c b, density c s x ∈ Icc (1/4:ℝ) 1) ∧
      (∀ x ∈ Ioo b 1, 1 ≤ density c s x) := by
  have hm : Monotone (density c s) := by
    intro x y h
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl)
      (mul_nonneg (by linarith) (by linarith [(slope_range hc.2.le).1])))
  by_cases hl : 1 ≤ density c s c
  · exact ⟨c,⟨le_rfl,hc.2.le⟩,fun x hx => False.elim (lt_asymm hx.1 hx.2),
      fun x hx => hl.trans (hm hx.1.le)⟩
  by_cases hr : density c s 1 ≤ 1
  · exact ⟨1,⟨hc.2.le,le_rfl⟩,
      fun x hx => ⟨(density_bounds hc hs (Ioo_subset_Icc_self hx)).1,(hm hx.2.le).trans hr⟩,
      fun x hx => False.elim (lt_asymm hx.1 hx.2)⟩
  obtain ⟨b,hb,e⟩ := intermediate_value_Icc hc.2.le (density_cont c s).continuousOn
    (show (1:ℝ) ∈ Icc (density c s c) (density c s 1) from ⟨le_of_not_ge hl, le_of_not_ge hr⟩)
  exact ⟨b,hb,fun x hx => ⟨(density_bounds hc hs ⟨hx.1.le,hx.2.le.trans hb.2⟩).1,
    (hm hx.2.le).trans_eq e⟩,fun x hx => e.symm.trans_le (hm hx.1.le)⟩

theorem mass (hs : s*(1-c)^2 = 1) :
    leftMass c+c/4+(∫ x in c..1, density c s x)+rightMass c s = 1 := by
  have e : density c s = fun x => 1/4+s*rho c-s*slope c*c + s*slope c*x := by
    ext; unfold density; ring
  rw [e, aff_int]
  unfold leftMass rightMass
  linear_combination (rho c/2+slope c/2)*hs

theorem moment (hs : s*(1-c)^2 = 1) :
    c^2/8 + (∫ x in c..1, x*density c s x)+rightMass c s = 1/2 := by
  simp_rw [show ∀ x, x*density c s x = (1/4+s*rho c-s*slope c*c)*x + s*slope c*x^2
    from fun x => by unfold density; ring]
  rw [twice (by fun_prop) (by fun_prop),integral_const_mul,integral_const_mul,integral_id,integral_pow]
  unfold rightMass
  linear_combination (slope c*(2+c)/6)*hs

/-- Scalar identity in the only form needed for the two-column game. -/
theorem transport {g v d : ℝ → ℝ} (U : Upper g v) (D : Lower g d)
    (hc : c ∈ Icc (0:ℝ) 1) :
    (1+c)*(∫ z in c..1, up g v z) ≤
      (1-c)*((∫ z in (0:ℝ)..1, down g d z) + ∫ z in (1:ℝ)..1+c, g z) := by
  rcases hc.2.eq_or_lt with h|h
  · simp [h]
  have hcc : c ∈ Ico (0:ℝ) 1 := ⟨hc.1,h⟩
  have hc0 := sub_pos.mpr h
  let s := 1/(1-c)^2
  have hs : s*(1-c)^2 = 1 := div_mul_cancel₀ _ (by positivity)
  have hs' : 1 ≤ s := (le_div_iff₀ (by positivity : 0 < (1-c)^2)).mpr (by nlinarith [hc.1])
  have hs0 : 0 ≤ s := zero_le_one.trans hs'
  obtain ⟨b,hb,hl,hr⟩ := density_crossing hcc hs'
  have e0 := mass hs
  have e1 := moment hs
  have cw := density_cont c s
  have a := forward_step U hcc hs cw (fun _ hx =>
    ⟨le_trans (by norm_num) (density_bounds hcc hs' hx).1,(density_bounds hcc hs' hx).2⟩)
    (fun _ hx => density_cap hcc hs0 hx) (left_pos hc) e0 e1
  have b' := middle D cw hc (left_pos hc).le (right_pos hcc hs) e0 e1 hb hl hr
  have t := tail U D hc
  have e := mul_le_mul_of_nonneg_right (U.le 1 ⟨by norm_num,by norm_num⟩) (right_pos hcc hs).le
  have h1 : s*(∫ z in c..1, up g v z) ≤ (∫ z in (0:ℝ)..1, down g d z) + (s*(1-c)-1)*v 1 :=
    by linarith only [a,b',e]
  have h2 := mul_le_mul_of_nonneg_left h1 (by nlinarith [hc.1] : 0 ≤ 1-c^2)
  have e2 : (1-c^2)*(s*(1-c)-1) = c+c^2 := by linear_combination (1+c)*hs
  have e3 : (1-c)*((1-c^2)*s) = 1+c := by linear_combination (1+c)*hs
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hc.2)
  conv_lhs => rw [← e3]
  linarith only [h3,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr hc.2),
    congrArg (· * ((1-c)*v 1)) e2]

end OneRound.Transport
