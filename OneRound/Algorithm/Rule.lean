import OneRound.Algorithm.Game
import Mathlib.Data.Fintype.Prod

/-! # Choosing a deterministic threshold from estimated margins -/

noncomputable section
open Finset
open scoped Classical
namespace OneRound.Grid

abbrev Rule (n : ℕ) := Bool × Fin (n+1)

variable {n j : ℕ}

def swap (b : Rule n) : Rule n := (!b.1,b.2)
def raiseAt (b : Rule n) (j : ℕ) : Prop := b.1 = true ∧ j < b.2.val

@[simp] theorem swap_swap (b : Rule n) : swap (swap b) = b := by simp [swap]

theorem disjoint (b : Rule n) (j k : ℕ) : ¬(raiseAt b j ∧ raiseAt (swap b) k) := by
  rintro ⟨⟨h,_⟩,⟨h',_⟩⟩
  simp [swap,h] at h'

def debit (g : ℕ → ℝ) (b : Rule n) (j : ℕ) : ℝ :=
  (if raiseAt b j then 0 else U n g j) +
    (if raiseAt (swap b) (rev n j) then extra g j else 0)

def bill (g : ℕ → ℝ) (b : Rule n) := step n * ∑ j ∈ range n, debit g b j

theorem bill_pos (g : ℕ → ℝ) (m : Fin (n+1)) :
    bill g (true,m) = main n g m.val := by
  unfold bill main
  simp only [debit,raiseAt,swap,Bool.not_true,Bool.false_eq_true,false_and,true_and,
    if_false,add_zero]
  rw [← sum_range_add_sum_Ico _ (show m.val ≤ n by omega)]
  rw [sum_eq_zero (fun j hj => if_pos (mem_range.mp hj)),zero_add]
  exact congrArg (step n * ·) (sum_congr rfl fun j hj =>
    if_neg (not_lt.mpr (mem_Ico.mp hj).1))

theorem bill_neg (g : ℕ → ℝ) (m : Fin (n+1)) :
    bill g (false,m) = other n g m.val := by
  unfold bill other main
  simp only [debit,raiseAt,swap,Bool.not_false,Bool.false_eq_true,false_and,true_and,
    if_false, Nat.Ico_zero_eq_range,sum_add_distrib,mul_add]
  congr 2
  rw [← sum_range_reflect (fun j => if rev n j < m.val then extra g j else 0) n]
  rw [← sum_range_add_sum_Ico _ (show m.val ≤ n by omega)]
  have hh : (∑ j ∈ Finset.Ico m.val n, if rev n (n-1-j) < m.val then extra g (n-1-j) else 0) = 0 :=
    sum_eq_zero fun j hj => if_neg (by have := mem_Ico.mp hj; unfold rev; omega)
  rw [hh,add_zero]
  exact sum_congr rfl fun j hj =>
    if_pos (by have := mem_range.mp hj; unfold rev; omega)

theorem exists_rule {M K : ℝ} {f : ℝ → ℝ} (hf : Curve M K f) (hn : 0 < n) :
    ∃ b : Rule n, bill (samples (2*n) f) b ≤ tol n M K ∧
      bill (samples (2*n) (mirror f)) (swap b) ≤ tol n M K := by
  rcases le_total (main n (samples (2*n) (mirror f)) 0) (main n (samples (2*n) f) 0) with h|h
  · obtain ⟨m,hm,h1,h2⟩ := hf.crossing hn h
    refine ⟨(true,⟨m,by omega⟩), ?_, ?_⟩
    · rwa [bill_pos]
    · simpa only [swap,Bool.not_true,bill_neg] using h2
  · have h' := hf.mirror.crossing hn
    rw [mirror_mirror] at h'
    obtain ⟨m,hm,h1,h2⟩ := h' h
    refine ⟨(false,⟨m,by omega⟩), ?_, ?_⟩
    · rwa [bill_neg]
    · simpa only [swap,Bool.not_false,bill_pos] using h1

theorem debit_lip (hn : 0 < n) {g G : ℕ → ℝ} {e : ℝ} (he : ∀ i, i ≤ 3*(2*n) → |g i-G i| ≤ e)
    (b : Rule n) (hj : j < n) : |debit g b j - debit G b j| ≤ 2*e := by
  have hu : |U n g j-U n G j| ≤ e := avg_lip (reserve_unit _)
    (he (2*n+(2*j+1)) (by omega)) (val_lip (even hn) (by omega) he)
  have hx : |extra g j - extra G j| ≤ e := he (2*j+1) (by omega)
  have he' := (abs_nonneg _).trans hx
  unfold debit
  rw [add_sub_add_comm,two_mul]
  apply le_trans (abs_add_le _ _)
  apply add_le_add
  · split
    · simpa
    · exact hu
  · split
    · exact hx
    · simpa

theorem average_const (hn : 0 < n) (r : ℝ) :
    step n * (∑ _j ∈ range n, r) = r := by
  simp [step,show (n:ℝ) ≠ 0 from by positivity]

theorem bill_lip (hn : 0 < n) {g G : ℕ → ℝ} {e : ℝ} (he : ∀ i, i ≤ 3*(2*n) → |g i-G i| ≤ e)
    (b : Rule n) : |bill g b - bill G b| ≤ 2*e := by
  unfold bill
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (pos hn)]
  apply le_trans _ (average_const hn (2*e)).le
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j hj => debit_lip hn he b (mem_range.mp hj))) (pos hn).le

/-- Compare entries in a fixed list in order, keeping the earlier minimizer on ties. -/
def best {α : Type} (f : α → ℝ) (a : α) : List α → α
  | [] => a
  | x::xs => best f (if f x < f a then x else a) xs

theorem best_le {α : Type} (f : α → ℝ) (a : α) (l : List α) (b : α)
    (hb : b = a ∨ b ∈ l) : f (best f a l) ≤ f b := by
  induction l generalizing a b with
  | nil => simp at hb; simp [best,hb]
  | cons x xs ih =>
    rw [best]
    rw [List.mem_cons] at hb
    rcases hb with ha|hx|hm
    · subst b
      exact (ih _ _ (.inl rfl)).trans (by split <;> linarith)
    · subst b
      exact (ih _ _ (.inl rfl)).trans (by split <;> linarith)
    · exact ih _ _ (.inr hm)

def worst (g G : ℕ → ℝ) (b : Rule n) := max (bill g b) (bill G (swap b))

def chooseRule (n : ℕ) (g G : ℕ → ℝ) : Rule n :=
  best (worst g G) (true,0) (univ : Finset (Rule n)).toList

theorem choose_spec {M K : ℝ} {f : ℝ → ℝ} (hf : Curve M K f) (hn : 0 < n)
    {g G : ℕ → ℝ} {e : ℝ}
    (hg : ∀ i, i ≤ 3*(2*n) → |g i - samples (2*n) f i| ≤ e)
    (hG : ∀ i, i ≤ 3*(2*n) → |G i - samples (2*n) (mirror f) i| ≤ e) :
    let b := chooseRule n g G
    bill (samples (2*n) f) b ≤ tol n M K + 4*e ∧
    bill (samples (2*n) (mirror f)) (swap b) ≤ tol n M K + 4*e := by
  intro b
  obtain ⟨a,h1,h2⟩ := exists_rule hf hn
  have hx : worst g G b ≤ worst g G a := best_le (worst g G) (true,0)
    (univ : Finset (Rule n)).toList a (.inr (by simp))
  have ha : worst g G a ≤ tol n M K + 2*e := max_le
    (by linarith [(abs_le.mp (bill_lip hn hg a)).2])
    (by linarith [(abs_le.mp (bill_lip hn hG (swap a))).2])
  obtain ⟨h3,h4⟩ := max_le_iff.mp (hx.trans ha)
  exact ⟨by linarith [(abs_le.mp (bill_lip hn hg b)).1],
    by linarith [(abs_le.mp (bill_lip hn hG (swap b))).1]⟩

end OneRound.Grid
