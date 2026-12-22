import OneRound.Algorithm.Circuits
import OneRound.Algorithm.Rule

/-! # A polynomial-size arithmetic circuit for a score

The continuation value in the Bellman recurrence is evaluated once per
stage. Every candidate threshold at this stage reads the same register.
-/

noncomputable section
open Finset
namespace OneRound.Circuit
open Grid
variable {Q : Type} {g G : (Q → ℝ) → ℕ → ℝ} {k : ℕ}

def DataCost (g : (Q → ℝ) → ℕ → ℝ) (k : ℕ) :=
  ∀ (R : Registers Q) (i : ℕ), Circuit R (fun u => g u i) k

def stage (N k : ℕ) := (3*N+1)*(2*k+43)
def continuation (N k : ℕ) := k + (2*N)*stage N k
def perPivot (n k : ℕ) := continuation (2*n) k + 2*k + 24
def scoreCost (n k : ℕ) := 2*(n*perPivot n k + 2) + 1

theorem bellmanCost (hg : DataCost g k) (N j : ℕ) (hj : j ≤ 2*N)
    (R : Registers Q) (x : Wire Q) :
    Circuit (insert x R) (fun u => bellman N j (g u) (x u)) (stage N k) := by
  let S := insert x R
  have hv : Circuit S x 0 := read (Set.mem_insert _ _)
  have hn := average (recordCost S N j) (hg S (N+j)) hv
  have hc (i : ℕ) : Circuit S (fun u => cost N j (g u) (x u) i) (2*k+42) :=
    (average (hitCost S N j i) (hg S i) hn).pad (by omega)
  apply (least (range (N+j+1)) nonempty_range_add_one _ hc).pad
  rw [card_range,stage]
  exact Nat.mul_le_mul_right _ (by omega)

theorem tableCost (hg : DataCost g k) (N a : ℕ) (R : Registers Q) :
    Circuit R (fun u => table N (g u) a) (k + a*stage N k) := by
  induction a with
  | zero => simpa [table] using hg R (3*N)
  | succ a ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    simp only [table]
    exact ih.share (bellmanCost hg N (2*N-(a+1)) (Nat.sub_le _ _) R
      (fun u => table N (g u) a))

theorem valueCost (hg : DataCost g k) (N j : ℕ) (R : Registers Q) :
    Circuit R (fun u => val N (g u) j) (continuation N k) :=
  (tableCost hg N (2*N-j) R).pad
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)

theorem debitCost (hg : DataCost g k) (n : ℕ) (b : Rule n) (j : ℕ) (R : Registers Q) :
    Circuit R (fun u => debit (g u) b j) (perPivot n k - 1) := by
  classical
  have h1 := average (reserveCost R (2*n) (2*j+1)) (hg R (2*n+(2*j+1)))
    (valueCost hg (2*n) (2*j+1) R)
  have h2 := hg R (2*j+1)
  unfold debit perPivot
  by_cases hu : raiseAt b j <;> by_cases hl : raiseAt (swap b) (rev n j) <;>
    simp only [hu,hl,if_true,if_false]
  · exact ((zero R).add h2).pad (by omega)
  · exact ((zero R).add (zero R)).pad (by omega)
  · exact (h1.add h2).pad (by omega)
  · exact (h1.add (zero R)).pad (by omega)

theorem billCost (hg : DataCost g k) (n : ℕ) (b : Rule n) (R : Registers Q) :
    Circuit R (fun u => bill (g u) b) (n*perPivot n k + 2) := by
  have h := sum (range n) (fun j u => debit (g u) b j) (fun j => debitCost hg n b j R)
  rw [card_range,Nat.sub_add_cancel (show 1 ≤ perPivot n k by unfold perPivot; omega)] at h
  exact ((stepCost R n).mul h).pad (by omega)

theorem worstCost (hg : DataCost g k) (hG : DataCost G k)
    (n : ℕ) (b : Rule n) (R : Registers Q) :
    Circuit R (fun u => worst (g u) (G u) b) (scoreCost n k) := by
  unfold scoreCost
  exact ((billCost hg n b R).max (billCost hG n (swap b) R)).pad (by omega)

end OneRound.Circuit
