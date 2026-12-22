import OneRound.Probability

/-! # Independent Bernoulli sampling -/

noncomputable section
open scoped Classical
namespace OneRound
variable {α : Type} [Fintype α]

abbrev UnitI (t : ℝ) := t ∈ Set.Icc (0 : ℝ) 1
def Box (x : α → ℝ) : Prop := ∀ i, UnitI (x i)

def coin (t : ℝ) : Law Bool :=
  if h : UnitI t then Law.mix t h (Law.pure true) (Law.pure false) else Law.pure false

theorem coin_E {t : ℝ} (ht : UnitI t) (g : Bool → ℝ) :
    (coin t).E g = t * g true + (1-t) * g false := by
  rw [coin, dif_pos ht]
  rfl

def pick (b : α → Bool) : Set α := {i | b i = true}
def roundSet (x : α → ℝ) : Law (Set α) := (Law.iid fun i => coin (x i)).map pick
end OneRound
