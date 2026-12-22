import OneRound.Rounding
import OneRound.Constants

/-!
# A real-arithmetic cost model for one non-adaptive batch

Inputs to a circuit are the oracle replies. A wire denotes its value for every
possible input. The register set only grows by storing the result of a previously
charged computation. This lets us reuse intermediate values without expanding
a dynamic program into a formula.
-/

noncomputable section
namespace OneRound

abbrev Wire (Q : Type) := (Q → ℝ) → ℝ
abbrev Registers (Q : Type) := Set (Wire Q)

variable {Q : Type} {R : Registers Q} {x y z w : Wire Q} {a b c d : ℕ}

/-- A straight-line calculation of one output using at most the indicated cost.
Natural literals and the fixed constant √39 − 6 are available. The conditional
pays for both operands, both results, a comparison and a selection. -/
inductive Circuit {Q : Type} : Registers Q → Wire Q → ℕ → Prop
  | input (R : Registers Q) (q : Q) : Circuit R (fun u => u q) 0
  | nat (R : Registers Q) (m : ℕ) : Circuit R (fun _ => (m:ℝ)) 0
  | ell (R : Registers Q) : Circuit R (fun _ => L) 0
  | read {R : Registers Q} {x : Wire Q} : x ∈ R → Circuit R x 0
  | add {R : Registers Q} {x y : Wire Q} {a b : ℕ} :
      Circuit R x a → Circuit R y b → Circuit R (fun u => x u + y u) (a+b+1)
  | sub {R : Registers Q} {x y : Wire Q} {a b : ℕ} :
      Circuit R x a → Circuit R y b → Circuit R (fun u => x u - y u) (a+b+1)
  | mul {R : Registers Q} {x y : Wire Q} {a b : ℕ} :
      Circuit R x a → Circuit R y b → Circuit R (fun u => x u * y u) (a+b+1)
  | div {R : Registers Q} {x y : Wire Q} {a b : ℕ} :
      Circuit R x a → Circuit R y b → Circuit R (fun u => x u / y u) (a+b+1)
  | min {R : Registers Q} {x y : Wire Q} {a b : ℕ} :
      Circuit R x a → Circuit R y b → Circuit R (fun u => Min.min (x u) (y u)) (a+b+1)
  | max {R : Registers Q} {x y : Wire Q} {a b : ℕ} :
      Circuit R x a → Circuit R y b → Circuit R (fun u => Max.max (x u) (y u)) (a+b+1)
  | select {R : Registers Q} {x y z w : Wire Q} {a b c d : ℕ} :
      Circuit R x a → Circuit R y b → Circuit R z c → Circuit R w d →
      Circuit R (fun u => if x u < y u then z u else w u) (a+b+c+d+2)
  | share {R : Registers Q} {x y : Wire Q} {a b : ℕ} :
      Circuit R x a → Circuit (insert x R) y b → Circuit R y (a+b)
  | pad {R : Registers Q} {x : Wire Q} {a b : ℕ} :
      Circuit R x a → a ≤ b → Circuit R x b

/-- An implementation. Each query bit is wired to at most one sampled bit.
After the batch, one common uniform index selects the inclusion-probability
circuits. The final independent coins use their outputs. -/
structure Program (n : ℕ) (Q : Type) where
  trials : ℕ
  levels : ℕ
  pivots : ℕ
  pos : 0 < pivots
  prob : Fin levels → ℝ
  prob_unit : ∀ k, UnitI (prob k)
  ask : (Fin trials → Fin levels → Set (Fin n)) → Q → Set (Fin n)
  wiring : ∀ q i, ∃ j k, ∀ s t, (i ∈ s j k ↔ i ∈ t j k) → (i ∈ ask s q ↔ i ∈ ask t q)
  out : Fin pivots → Fin n → Wire Q
  out_unit : ∀ j i u, UnitI (out j i u)

variable {n : ℕ}

def Program.run (B : Program n Q) : Algorithm (Fin n) Q :=
  haveI : NeZero B.pivots := ⟨B.pos.ne'⟩
  let row : Law (Fin B.levels → Set (Fin n)) :=
    Law.iid fun k => roundSet (fun _ => B.prob k)
  let seeds : Law (Fin B.trials → Fin B.levels → Set (Fin n)) := Law.iid fun _ => row
  seeds.map fun s => ⟨B.ask s,fun u => (Law.uniform (Fin B.pivots)).bind fun j =>
    roundSet (fun i => B.out j i u)⟩

/-- Charge all seed probabilities and coins, all queries and their individual
bits, one uniform pivot and all inclusion circuits and output coins. -/
def Program.Bounded [Fintype Q] (B : Program n Q) (K : ℕ) : Prop :=
  ∃ a b : ℕ, (∀ k, Circuit (Q := Empty) ∅ (fun _ => B.prob k) a) ∧
    (∀ j i, Circuit ∅ (B.out j i) b) ∧
    B.trials*B.levels*n*(a+1) + Fintype.card Q*(n+1) + B.pivots + n*(b+1) ≤ K

def Efficient (r : ℝ) : Prop :=
  ∃ d : ℕ, ∀ n m : ℕ, 0 < m →
    ∃ (Q : Type) (_ : Fintype Q) (B : Program n Q),
      B.Bounded ((n+m+2)^d) ∧ Guarantees B.run (r-1/(m:ℝ))

end OneRound
