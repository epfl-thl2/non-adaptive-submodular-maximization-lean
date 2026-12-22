import OneRound.Algorithm.Guarantee
import OneRound.Algorithm.TableCost
import OneRound.Algorithm.Tournament

/-! # Implementing the batch using only arithmetic, comparisons and independent coins -/

noncomputable section
open Finset
open scoped Classical
namespace OneRound.Batch
open Grid Circuit

variable {d n : ℕ}

def lookupSize (n : ℕ) := (n^2)^2*2+1
def decodeSize (n : ℕ) := (2*(n+1)+1)^2*(scoreCost n (lookupSize n)+8+2)

theorem lookup_cost (c : Bool) (i : Fin d) :
    DataCost (fun a : Query (Fin d) n → ℝ => lookup a c i) (lookupSize n) := by
  intro R k
  by_cases h : k < 3*(2*n)+1
  · simp only [lookup,dif_pos h]
    have ha := Circuit.sum (univ : Finset (Trial n))
      (fun r (a : Query (Fin d) n → ℝ) => a (r,⟨k,h⟩,i,c,true) - a (r,⟨k,h⟩,i,c,false))
      (fun r => (Circuit.input R _).sub (Circuit.input R _))
    rw [card_univ,Fintype.card_fin] at ha
    exact ha.div (Circuit.nat R _)
  · simp only [lookup,dif_neg h]
    exact (Circuit.zero R).pad (Nat.zero_le _)

/-- For a fixed pivot and rule, the rounding probability is independent of the oracle replies.
The circuit bound in `prob_cost` applies to all three actions. -/
def probability (j : ℕ) (b : Rule n) :=
  if raiseAt b j then pivot (mid n j)+L
  else 1 - (if raiseAt (swap b) (rev n j) then pivot (mid n (rev n j))+L
            else pivot (mid n (rev n j)))

theorem prob_cost {Q : Type} (R : Registers Q) (j : ℕ) (b : Rule n) :
    Circuit R (fun _ => probability j b) 8 := by
  have h (l : ℕ) := pivotCost (atCost R (2*n) (2*l+1))
  unfold probability
  by_cases a : raiseAt b j
  · simp only [if_pos a]
    exact ((h j).add (Circuit.ell R)).pad (by decide)
  simp only [if_neg a]
  by_cases a' : raiseAt (swap b) (rev n j)
  · simp only [if_pos a']
    exact (Circuit.one R).sub ((h (rev n j)).add (Circuit.ell R))
  simp only [if_neg a']
  exact ((Circuit.one R).sub (h (rev n j))).pad (by decide)

def implementation (d : ℕ) (hn : 0 < n) : Program d (Query (Fin d) n) where
  trials := (n^2)^2
  levels := 3*(2*n)+1
  pivots := n
  pos := hn
  prob k := pivot (pt (2*n) k.val)
  prob_unit k := pivot_box (pt_bounds (even hn) (Nat.le_of_lt_succ k.isLt))
  ask := ask
  wiring := by
    rintro ⟨r,k,l,c,b⟩ i
    refine ⟨r,k,?_⟩
    intro s t h
    cases c <;> cases b <;> simp [ask,h]
  out j i u := vector (rules n (lookup u false) (lookup u true)) j.val i
  out_unit j i u := vector_box _ hn j.isLt i

theorem implements (d : ℕ) (hn : 0 < n) :
    (implementation d hn).run = algorithm (Fin d) hn := rfl

theorem decoder_cost (hn : 0 < n) (j : Fin n) (i : Fin d) :
    Circuit ∅ ((implementation d hn).out j i) (decodeSize n) := by
  have h := winnerCost (R := (∅ : Registers (Query (Fin d) n)))
    (f := fun u => worst (lookup u false i) (lookup u true i))
    (g := probability j.val)
    (fun b => worstCost (lookup_cost false i) (lookup_cost true i) n b _)
    (fun b => prob_cost _ j.val b) (true,0) (univ : Finset (Rule n)).toList
  rw [length_toList,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  exact h

def work (d n : ℕ) :=
  (n^2)^2*(3*(2*n)+1)*d*8 + (4*d*n^4*(6*n+1))*(d+1) + n + d*(decodeSize n+1)

theorem implementation_cost (d : ℕ) (hn : 0 < n) :
    (implementation d hn).Bounded (work d n) := by
  refine ⟨7,decodeSize n,fun k => pivotCost (ptCost _ (2*n) k.val),decoder_cost hn,?_⟩
  rw [query_count]
  exact le_rfl

end OneRound.Batch
