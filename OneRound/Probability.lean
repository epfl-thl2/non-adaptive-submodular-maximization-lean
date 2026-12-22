import OneRound.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Finite probability, including independent samples and their moments -/

noncomputable section
open Finset
namespace OneRound.Law

variable {α β γ ι : Type}

def pure (x : α) : Law α where
  E f := f x
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono h := h x

def bind (p : Law α) (q : α → Law β) : Law β where
  E f := p.E fun x => (q x).E f
  const r := by simp only [Law.const]
  add f g := by simp only [Law.add]
  scale r f := by simp only [Law.scale]
  mono h := p.mono fun x => (q x).mono h

def map (p : Law α) (g : α → β) := p.bind fun x => pure (g x)

@[simp] theorem pure_E (x : α) (f : α → ℝ) : (pure x).E f = f x := rfl
@[simp] theorem bind_E (p : Law α) (q : α → Law β) (f : β → ℝ) :
    (p.bind q).E f = p.E (fun x => (q x).E f) := rfl
@[simp] theorem map_E (p : Law α) (g : α → β) (f : β → ℝ) :
    (p.map g).E f = p.E (fun x => f (g x)) := rfl

variable (p : Law α)

theorem congr {f g : α → ℝ} (h : ∀ x, f x = g x) : p.E f = p.E g :=
  congrArg _ (funext h)

theorem le {f : α → ℝ} {r : ℝ} (h : ∀ x, f x ≤ r) : p.E f ≤ r :=
  (p.mono h).trans_eq (p.const r)

theorem ge {f : α → ℝ} {r : ℝ} (h : ∀ x, r ≤ f x) : r ≤ p.E f :=
  (p.const r).symm.trans_le (p.mono h)

theorem nonneg {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.E f := p.ge h

theorem mul (f : α → ℝ) (r : ℝ) : p.E (fun x => f x * r) = p.E f * r := by
  simp only [mul_comm _ r, scale]

theorem neg (f : α → ℝ) : p.E (fun x => -f x) = -p.E f := by
  simpa using p.scale (-1) f

theorem sub (f g : α → ℝ) : p.E (fun x => f x - g x) = p.E f - p.E g := by
  simp only [sub_eq_add_neg, add, neg]

theorem div (f : α → ℝ) (r : ℝ) : p.E (fun x => f x / r) = p.E f / r := by
  simp only [div_eq_mul_inv, mul]

theorem sum (s : Finset ι) (f : α → ι → ℝ) :
    p.E (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, p.E (fun x => f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [const]
  | @insert i s hi ih => simp only [sum_insert hi, add, ih]

theorem abs_le {f : α → ℝ} {r : ℝ} (h : ∀ x, |f x| ≤ r) : |p.E f| ≤ r :=
  _root_.abs_le.mpr ⟨p.ge fun x => (_root_.abs_le.mp (h x)).1,
    p.le fun x => (_root_.abs_le.mp (h x)).2⟩

theorem abs_E_le (f : α → ℝ) : |p.E f| ≤ p.E (fun x => |f x|) := by
  rw [abs_le']
  exact ⟨p.mono fun x => le_abs_self _, (p.neg f) ▸ p.mono fun x => neg_le_abs _⟩

theorem sq_E_le (f : α → ℝ) : p.E f ^ 2 ≤ p.E (fun x => f x ^ 2) := by
  have h := p.mono (f := fun x => 2 * p.E f * f x - p.E f ^ 2)
    (g := fun x => f x ^ 2) fun x => by nlinarith [sq_nonneg (f x - p.E f)]
  rw [p.sub, p.scale, p.const] at h
  linarith

/-- A probability mass. -/
def mass [DecidableEq α] (x : α) := p.E fun y => if y = x then 1 else 0

theorem mass_nonneg [DecidableEq α] (x : α) : 0 ≤ p.mass x :=
  p.nonneg fun y => by split <;> norm_num

theorem expand [Fintype α] [DecidableEq α] (f : α → ℝ) :
    p.E f = ∑ x, p.mass x * f x := by
  simp only [mass, ← p.mul, ← p.sum]
  simp

theorem commute [Fintype α] (q : Law β) (f : α → β → ℝ) :
    p.E (fun x => q.E (f x)) = q.E (fun y => p.E fun x => f x y) := by
  classical
  simp only [p.expand, q.sum, q.scale]

theorem sum_mass [Fintype α] [DecidableEq α] : ∑ x, p.mass x = 1 := by
  simpa [p.const] using (p.expand (fun _ => 1)).symm

def weighted [Fintype α] (w : α → ℝ) (hn : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) :
    Law α where
  E f := ∑ x, w x * f x
  const r := by rw [← sum_mul, hs, one_mul]
  add f g := by simp [mul_add, sum_add_distrib]
  scale r f := by rw [mul_sum]; simp only [mul_left_comm r]
  mono h := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hn x)

def uniform (α : Type) [Fintype α] [Nonempty α] : Law α where
  E f := (∑ x, f x) / Fintype.card α
  const r := by
    have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [mul_div_cancel_left₀ _ h]
  add f g := by simp [sum_add_distrib, add_div]
  scale r f := by simp [← mul_sum, mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem uniform_E [Fintype α] [Nonempty α] (f : α → ℝ) :
    (uniform α).E f = (∑ x, f x) / Fintype.card α := rfl

def mix (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (a b : Law α) : Law α where
  E f := t * a.E f + (1-t) * b.E f
  const r := by rw [a.const, b.const]; ring
  add f g := by rw [a.add, b.add]; ring
  scale r f := by rw [a.scale, b.scale]; ring
  mono h := add_le_add (mul_le_mul_of_nonneg_left (a.mono h) ht.1)
    (mul_le_mul_of_nonneg_left (b.mono h) (sub_nonneg.mpr ht.2))

theorem mix_E (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (a b : Law α) (f : α → ℝ) :
    (mix t ht a b).E f = t * a.E f + (1-t) * b.E f := rfl

section Independent
variable [Fintype ι] [Fintype α]

open scoped Classical in
/-- Independent draws, one per index. -/
def iid (q : ι → Law α) : Law (ι → α) :=
  weighted (fun x => ∏ i, (q i).mass (x i))
    (fun x => prod_nonneg fun i _ => mass_nonneg _ _) (by
      rw [← Fintype.prod_sum]
      simp only [sum_mass, prod_const_one])

theorem iid_prod (q : ι → Law α) (f : ι → α → ℝ) :
    (iid q).E (fun x => ∏ i, f i (x i)) = ∏ i, (q i).E (f i) := by
  classical
  unfold iid weighted
  dsimp
  simp only [← prod_mul_distrib]
  conv_rhs => arg 2; ext i; rw [(q i).expand]
  rw [Fintype.prod_sum]

theorem iid_single (q : ι → Law α) (i : ι) (f : α → ℝ) :
    (iid q).E (fun x => f (x i)) = (q i).E f := by
  classical
  have b (j : ι) : (q j).E (fun a => if j = i then f a else 1) =
      if j = i then (q j).E f else 1 := by by_cases h : j = i <;> simp [h, const]
  simpa [b] using
    iid_prod q (fun j a => if j = i then f a else 1)

theorem iid_pair (q : ι → Law α) {i j : ι} (h : i ≠ j) (f g : α → ℝ) :
    (iid q).E (fun x => f (x i) * g (x j)) = (q i).E f * (q j).E g := by
  classical
  have a := iid_prod q (fun k x => (if k = i then f x else 1) * (if k = j then g x else 1))
  have b (k : ι) :
      (q k).E (fun x => (if k = i then f x else 1) * (if k = j then g x else 1)) =
      (if k = i then (q k).E f else 1) * (if k = j then (q k).E g else 1) := by
    by_cases hi : k = i
    · subst k; simp [h]
    by_cases hj : k = j
    · subst k; simp [Ne.symm h]
    simp [hi, hj, const]
  simp only [b, prod_mul_distrib] at a
  simpa using a

/-- The product tests determine the entire distribution. -/
theorem iid_unique (q : ι → Law α) (P : Law (ι → α))
    (h : ∀ f : ι → α → ℝ, P.E (fun x => ∏ i, f i (x i)) = ∏ i, (q i).E (f i))
    (g : (ι → α) → ℝ) : P.E g = (iid q).E g := by
  classical
  rw [P.expand, (iid q).expand]
  refine sum_congr rfl fun x _ => congrArg (· * g x) ?_
  have a (y : ι → α) :
      (∏ i, if y i = x i then (1 : ℝ) else 0) = if y = x then 1 else 0 := by
    split
    · subst y; simp
    · rename_i ne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  unfold mass
  simpa only [a] using (h (fun i z => if z = x i then 1 else 0)).trans
    (iid_prod q (fun i z => if z = x i then 1 else 0)).symm

end Independent
end OneRound.Law
