import OneRound.Algorithm.Circuits
import OneRound.Algorithm.Rule

/-! # Computing an observable of the first minimizing rule

The tie order is the same as in the algorithm. No optimization oracle is
needed. Each test can recompute the minimum score of the preceding prefix.
-/

noncomputable section
namespace OneRound.Circuit
open Grid
variable {Q α : Type} {R : Registers Q} {f : (Q → ℝ) → α → ℝ} {g : α → ℝ} {k t : ℕ}

theorem best_append (F : α → ℝ) (a : α) (xs : List α) (b : α) :
    best F a (xs ++ [b]) =
      if F b < F (best F a xs) then b else best F a xs := by
  induction xs generalizing a with
  | nil => simp [best]
  | cons x xs ih => simp only [List.cons_append,best,ih]

theorem minCost (hf : ∀ i, Circuit R (fun u => f u i) k)
    (a : α) (xs : List α) :
    Circuit R (fun u => f u (best (f u) a xs)) (k + xs.length*(k+1)) := by
  induction xs using List.reverseRecOn with
  | nil => simpa [best] using hf a
  | append_singleton xs i ih =>
    have e (u : Q → ℝ) : f u (best (f u) a (xs ++ [i])) =
        Min.min (f u i) (f u (best (f u) a xs)) := by
      rw [best_append,min_def]
      split_ifs <;> first | rfl | linarith
    simp only [e,List.length_append,List.length_singleton,add_mul,one_mul]
    exact ((hf i).min ih).pad (by omega)

theorem winnerCost (hf : ∀ i, Circuit R (fun u => f u i) k)
    (hg : ∀ i, Circuit R (fun _ => g i) t)
    (a : α) (xs : List α) :
    Circuit R (fun u => g (best (f u) a xs)) ((xs.length+1)^2*(k+t+2)) := by
  induction xs using List.reverseRecOn with
  | nil => simp only [best,List.length_nil]; exact (hg a).pad (by simp; omega)
  | append_singleton xs i ih =>
    have e (u : Q → ℝ) : g (best (f u) a (xs ++ [i])) =
        if f u i < f u (best (f u) a xs) then g i else g (best (f u) a xs) := by
      rw [best_append]; split <;> rfl
    simp only [e,List.length_append,List.length_singleton]
    apply ((hf i).select (minCost hf a xs) (hg i) ih).pad
    ring_nf
    omega

end OneRound.Circuit
