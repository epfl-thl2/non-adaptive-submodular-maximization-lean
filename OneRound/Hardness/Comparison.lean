import OneRound.Hardness.Concentration
import Mathlib.Data.Fintype.Sets

/-!
# Comparing two transcripts

The simulated replies may depend on the outer seed. Every fixed output must
have small expected value over the inner seed. We compare entire answer vectors
before applying a decoder, which is unrestricted and need not be continuous.
-/

noncomputable section
namespace OneRound.Hardness
variable {α β γ Q : Type} [Fintype β] [Fintype γ] [Fintype Q]

def score (t : Plan α Q) (f : Set α → ℝ) := (t.decode (fun q => f (t.ask q))).E f

theorem comparison (p : Law β) (q : Law γ) (f : β → γ → Set α → ℝ) (g : β → Set α → ℝ)
    {a b : ℝ} (hn : ∀ i j S, 0 ≤ f i j S) (hu : ∀ i j S, f i j S ≤ 8)
    (hq : ∀ j S, p.E (fun i => miss (f i j S = g i S)) ≤ a)
    (ho : ∀ i S, q.E (fun j => f i j S) ≤ b)
    (t : Plan α Q) :
    p.E (fun i => q.E (fun j => score t (f i j))) ≤ b + 8 * (dim Q * a) := by
  let D (i : β) := t.decode fun k => g i (t.ask k)
  let bad (i : β) (j : γ) := miss (∀ k, f i j (t.ask k) = g i (t.ask k))
  have h1 (i : β) (j : γ) : score t (f i j) ≤ (D i).E (f i j) + 8 * bad i j := by
    by_cases h : ∀ k, f i j (t.ask k) = g i (t.ask k)
    · unfold score
      rw [funext h]
      simp [bad,miss,h,D]
    · have h' := (D i).nonneg (hn i j)
      have e : bad i j = 1 := if_neg h
      rw [e]
      exact le_trans (Law.le _ (hu i j)) (by linarith)
  have h2 (i : β) : q.E (fun j => (D i).E (f i j)) ≤ b := by
    rw [Law.commute q (D i) (f i)]
    exact (D i).le (ho i)
  have h3 : p.E (fun i => q.E (bad i)) ≤ dim Q * a := by
    rw [p.commute q bad]
    exact q.le fun j => union_bound p (fun k i => f i j (t.ask k) = g i (t.ask k))
      (fun k => hq j (t.ask k))
  apply (p.mono fun i => q.mono (h1 i)).trans
  simp only [q.add,q.scale,p.add,p.scale]
  exact add_le_add (p.le h2) (mul_le_mul_of_nonneg_left h3 (by norm_num))

omit [Fintype Q] in
theorem against_mixture (p : Law β) (q : Law γ) (f : β → γ → Set α → ℝ) {b : ℝ}
    (h : ∀ t : Plan α Q, p.E (fun i => q.E (fun j => score t (f i j))) ≤ b)
    (A : Algorithm α Q) : p.E (fun i => q.E (fun j => value A (f i j))) ≤ b := by
  have e (i : β) : q.E (fun j => value A (f i j)) =
      A.E (fun t => q.E (fun j => score t (f i j))) :=
    q.commute A (fun j t => score t (f i j))
  simp only [e]
  rw [p.commute A (fun i t => q.E (fun j => score t (f i j)))]
  exact A.le h

end OneRound.Hardness
