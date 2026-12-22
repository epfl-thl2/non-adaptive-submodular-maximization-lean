import OneRound.Hardness.Mask

/-! # The interface between a finite family of paired positions and the oracle -/

noncomputable section
namespace OneRound.Hardness

def respects {ι κ : Type} (c : ι → κ) (x : ι → ℝ) := ∀ i j, c i = c j → x i = x j
def bit (b : Bool) : ℝ := if b then 1 else -1
def visibleValue := 1 + L^2/3
def hiddenValue := 2 + L/3

theorem sharp : ratio * hiddenValue = visibleValue := by
  rw [show ratio = 2*L by rfl,hiddenValue,visibleValue]
  linear_combination L_eq/3

structure Instance (ι : Type) [Fintype ι] [Nonempty ι] (δ : ℝ) where
  p : ι → ι
  inv : Function.Involutive p
  b : ι → ℝ
  small : cube b
  flag : ι → Bool
  feasible : ∀ x, cube x → respects (fun i => (b i,flag i)) x → -δ ≤ raw p b x
  visible : ∀ x, cube x → respects b x → raw p b x ≤ visibleValue
  hidden : hiddenValue - δ ≤ raw p b (fun i => bit (flag i))

end OneRound.Hardness
