import OneRound.Probability

/-! # The sharp constant and the normalized coordinate -/

noncomputable section
namespace OneRound

def L : ℝ := Real.sqrt 39 - 6
def k : ℝ := (1-L)/(2*L)
def h : ℝ := k+1
def pivot (z : ℝ) : ℝ := (1-L)/2 + L*z

theorem L_eq : L^2 + 12*L - 3 = 0 := by
  unfold L
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 39 by norm_num)]

theorem L_lo : 0.24499 < L := by
  unfold L
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 39 by norm_num), Real.sqrt_nonneg 39]

theorem L_hi : L < 0.245 := by
  unfold L
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 39 by norm_num)]

theorem L_pos : 0 < L := by linarith [L_lo]
theorem k_lo : 1.54 < k := by
  unfold k
  rw [lt_div_iff₀ (by linarith [L_pos] : 0 < 2*L)]
  linarith [L_hi]

theorem h_lo : 2.54 < h := by unfold h; linarith [k_lo]
theorem pivot_flip (z : ℝ) : pivot (1-z) = 1 - pivot z := by unfold pivot; ring
theorem pivot_top (z : ℝ) : 1 - pivot z = (h-z)*L := by
  unfold pivot h k
  have := L_pos
  field_simp
  ring

/-- A continuous reserve, full up to 0.79 and zero from 0.8 onwards. -/
def reserve (x : ℝ) := max 0 (min 0.021 (2.1 * (0.8-x)))

theorem reserve_cont : Continuous reserve := by unfold reserve; fun_prop
theorem reserve_nonneg (x : ℝ) : 0 ≤ reserve x := le_max_left _ _
theorem reserve_le (x : ℝ) : reserve x ≤ 0.021 :=
  max_le (by norm_num) (min_le_left _ _)
theorem reserve_zero {x : ℝ} (hx : 0.8 ≤ x) : reserve x = 0 := by
  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
theorem reserve_full {x : ℝ} (hx : x ≤ 0.79) : reserve x = 0.021 := by
  unfold reserve
  rw [min_eq_left (by linarith : (0.021 : ℝ) ≤ 2.1 * (0.8-x)), max_eq_right (by norm_num)]

end OneRound
