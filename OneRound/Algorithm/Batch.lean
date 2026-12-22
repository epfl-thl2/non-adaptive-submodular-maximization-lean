import OneRound.Algorithm.Average
import OneRound.Algorithm.Sampling
import Mathlib.Data.Fintype.Sets

/-!
# The one-batch algorithm

The seed specifies all sets used for sampling. For each set and element we query both
values of the bit and also query their complements, reusing the same randomness in the
two directions. Averages, tables and threshold choices are computed after all replies.
-/

noncomputable section
open Finset
open scoped Classical
namespace OneRound.Batch
open Grid

abbrev Level (n : ℕ) := Fin (3*(2*n)+1)
abbrev Trial (n : ℕ) := Fin ((n^2)^2)
abbrev Query (α : Type) (n : ℕ) := Trial n × Level n × α × Bool × Bool
abbrev Sample (α : Type) (n : ℕ) := Level n → Set α
abbrev Seed (α : Type) (n : ℕ) := Trial n → Sample α n

variable {α : Type} [Fintype α] {f : Set α → ℝ} {M : ℝ} {n : ℕ}

def row (α : Type) [Fintype α] (n : ℕ) : Law (Sample α n) :=
  Law.iid fun k => roundSet (diag (pivot (pt (2*n) k.val)))

def seeds (α : Type) [Fintype α] (n : ℕ) : Law (Seed α n) :=
  Law.iid fun _ => row α n

def ask (x : Seed α n) (q : Query α n) : Set α :=
  let S := x q.1 q.2.1
  let i := q.2.2.1
  let T := if q.2.2.2.2 then insert i S else S \ {i}
  if q.2.2.2.1 then Tᶜ else T

def lookup (a : Query α n → ℝ) (c : Bool) (i : α) (k : ℕ) : ℝ :=
  if h : k < 3*(2*n)+1 then
    Law.mean ((n^2)^2) fun r =>
      a (r,⟨k,h⟩,i,c,true) - a (r,⟨k,h⟩,i,c,false)
  else 0

def plan (hn : 0 < n) (x : Seed α n) : Plan α (Query α n) where
  ask := ask x
  decode a := output hn (rules n (lookup a false) (lookup a true))

def algorithm (α : Type) [Fintype α] (hn : 0 < n) : Algorithm α (Query α n) :=
  (seeds α n).map (plan hn)

def tableOf (f : Set α → ℝ) (x : Seed α n) (i : α) (k : ℕ) :=
  if h : k < 3*(2*n)+1 then
    Law.mean ((n^2)^2) fun r => diff f i (x r ⟨k,h⟩)
  else 0

theorem run (hn : 0 < n) (f : Set α → ℝ) :
    value (algorithm α hn) f = (seeds α n).E (fun x =>
      (output hn (rules n (tableOf f x) (tableOf (dual f) x))).E f) := by
  have e (x : Seed α n) :
      lookup (fun q => f (ask x q)) false = tableOf f x ∧
      lookup (fun q => f (ask x q)) true = tableOf (dual f) x := by
    constructor <;> funext i k <;> unfold lookup tableOf <;> split <;> rfl
  unfold value algorithm
  rw [Law.map_E]
  apply Law.congr
  intro x
  simp only [plan, (e x).1, (e x).2]

def deviation (f : Set α → ℝ) (x : Seed α n) (i : α) :=
  ∑ k : Level n, |tableOf f x i k.val - samples (2*n) (curve f i) k.val|

theorem deviation_le (f : Set α → ℝ) (x : Seed α n) (i : α) {k : ℕ} (hk : k ≤ 3*(2*n)) :
    |tableOf f x i k - samples (2*n) (curve f i) k| ≤ deviation f x i :=
  single_le_sum (f := fun k : Level n =>
    |tableOf f x i k.val - samples (2*n) (curve f i) k.val|)
    (fun _ _ => abs_nonneg _) (mem_univ ⟨k,Nat.lt_succ_of_le hk⟩)

theorem deviation_nonneg (f : Set α → ℝ) (x : Seed α n) (i : α) : 0 ≤ deviation f x i :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem bias (hf : Valid f) (hM : ∀ A, f A ≤ M) (hn : 0 < n) (i : α) (k : Level n) :
    (seeds α n).E (fun x => |tableOf f x i k.val - samples (2*n) (curve f i) k.val|) ≤
      M/(n:ℝ)^2 := by
  have hm : 0 ≤ M := (hf.nonneg ∅).trans (hM _)
  let Y (x : Sample α n) := diff f i (x k)
  have e : (row α n).E Y = samples (2*n) (curve f i) k.val := by
    rw [samples, curve_at (pt_bounds (even hn) (Nat.le_of_lt_succ k.isLt))]
    exact Law.iid_single _ k (diff f i)
  have h := Law.mean_error (row α n) Y hm (fun x => hf.diff_bound hM i (x k)) (pow_pos hn 2)
  rw [e,Nat.cast_pow] at h
  simp only [tableOf,dif_pos k.isLt]
  exact h

theorem deviation_bound (hf : Valid f) (hM : ∀ A, f A ≤ M) (hn : 0 < n) (i : α) :
    (seeds α n).E (fun x => deviation f x i) ≤ 7*M/n := by
  unfold deviation
  rw [Law.sum]
  apply (sum_le_sum fun k _ => bias hf hM hn i k).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  have hm : 0 ≤ M := (hf.nonneg ∅).trans (hM _)
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  field_simp
  nlinarith

theorem guarantee (hf : Valid f) (O : Set α) (hM : ∀ A, f A ≤ M) (hn : 0 < n) :
    ratio*f O ≤ value (algorithm α hn) f +
      L * ((Fintype.card α : ℝ)*(tol n M (lipConst α M)+56*M/n)) := by
  rw [run]
  let e (x : Seed α n) (i : α) := deviation f x i + deviation (dual f) x i
  have h (x : Seed α n) := hf.estimated O hM hn (tableOf f x) (tableOf (dual f) x) (e x)
    (fun i _ hk => (deviation_le f x i hk).trans (le_add_of_nonneg_right (deviation_nonneg _ _ _)))
    (fun i _ hk => (deviation_le (dual f) x i hk).trans (le_add_of_nonneg_left (deviation_nonneg _ _ _)))
  have he := (seeds α n).ge h
  rw [Law.add,Law.scale,Law.sum] at he
  apply he.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ L_pos.le
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro i _
  unfold e
  rw [Law.add,Law.const,Law.scale,Law.add]
  have ha := deviation_bound hf hM hn i
  have hb := deviation_bound (f := dual f) hf.compl (fun _ => hM _) hn i
  rw [show 56*M/n = 4*(7*M/n+7*M/n) by ring]
  linarith

end OneRound.Batch
