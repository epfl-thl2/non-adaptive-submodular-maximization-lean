import OneRound.CostModel
import OneRound.Algorithm.Recursion

/-! # Real arithmetic for finite reductions and grid coefficients -/

noncomputable section
open Finset
namespace OneRound.Circuit
open Grid
variable {Q α : Type} {R : Registers Q} {x y z : Wire Q} {a b c : ℕ}

theorem zero (S : Registers Q) : Circuit S (fun _ => 0) 0 := by simpa using nat S 0
theorem one (S : Registers Q) : Circuit S (fun _ => 1) 0 := by simpa using nat S 1
theorem two (S : Registers Q) : Circuit S (fun _ => 2) 0 := by simpa using nat S 2

theorem sum (s : Finset α) (f : α → Wire Q) (hf : ∀ i, Circuit R (f i) a) :
    Circuit R (fun u => ∑ i ∈ s, f i u) (s.card*(a+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero R
  | @insert i s hi ih =>
    simp only [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul]
    exact ((hf i).add ih).pad (by omega)

theorem least (s : Finset α) (hs : s.Nonempty) (f : α → Wire Q)
    (hf : ∀ i, Circuit R (f i) a) :
    Circuit R (fun u => s.inf' hs (fun i => f i u)) (s.card*(a+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    by_cases h : s.Nonempty
    · simp only [inf'_insert h,card_insert_of_notMem hi,add_mul,one_mul]
      exact ((hf i).min (ih h)).pad (by omega)
    · have e : s = ∅ := not_nonempty_iff_eq_empty.mp h
      subst s
      simpa using (hf i).pad (Nat.le_succ a)

theorem average (hx : Circuit R x a) (hy : Circuit R y b) (hz : Circuit R z c) :
    Circuit R (fun u => avg (x u) (y u) (z u)) (2*a+b+c+4) :=
  ((hx.mul hy).add (((one R).sub hx).mul hz)).pad (by omega)

theorem stepCost (S : Registers Q) (N : ℕ) : Circuit S (fun _ => step N) 1 :=
  (one S).div (nat S N)

theorem atCost (S : Registers Q) (N j : ℕ) : Circuit S (fun _ => atX N j) 2 :=
  (nat S j).mul (stepCost S N)

theorem ptCost (S : Registers Q) (N j : ℕ) : Circuit S (fun _ => pt N j) 3 :=
  (atCost S N j).sub (one S)

theorem pivotCost (hx : Circuit R x a) :
    Circuit R (fun u => pivot (x u)) (a+4) :=
  ((((one R).sub (ell R)).div (two R)).add ((ell R).mul hx)).pad (by omega)

theorem hitCost (S : Registers Q) (N j i : ℕ) :
    Circuit S (fun _ => hit N j i) 8 :=
  (stepCost S N).div ((atCost S N (j+1)).sub (ptCost S N i))

theorem recordCost (S : Registers Q) (N j : ℕ) :
    Circuit S (fun _ => record N j) 9 := by
  have h' : Circuit S (fun _ => h) 4 :=
    (((one S).sub (ell S)).div ((two S).mul (ell S))).add (one S)
  exact (stepCost S N).div (h'.sub (atCost S N j))

theorem reserveCost (S : Registers Q) (N j : ℕ) :
    Circuit S (fun _ => reserve (atX N j)) 9 := by
  have a : Circuit S (fun _ => 0.021) 1 := by
    simpa only [show (0.021:ℝ) = (↑(21:ℕ):ℝ)/↑(1000:ℕ) by norm_num] using
      (nat S 21).div (nat S 1000)
  have b : Circuit S (fun _ => 2.1) 1 := by
    simpa only [show (2.1:ℝ) = (↑(21:ℕ):ℝ)/↑(10:ℕ) by norm_num] using
      (nat S 21).div (nat S 10)
  have c : Circuit S (fun _ => 0.8) 1 := by
    simpa only [show (0.8:ℝ) = (↑(4:ℕ):ℝ)/↑(5:ℕ) by norm_num] using
      (nat S 4).div (nat S 5)
  exact (zero S).max (a.min (b.mul (c.sub (atCost S N j))))

end OneRound.Circuit
