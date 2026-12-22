import OneRound.Hardness.Instance
import Mathlib.Data.Fintype.Prod

/-! # Discrete endpoint labels and the two cuts -/

noncomputable section
open Finset
namespace OneRound.Hardness

theorem av_prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (g : α × β → ℝ) : av g = av fun a => av fun b => g (a,b) := by
  simp only [av,Law.uniform_E,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,div_eq_mul_inv,← sum_mul]
  ring

namespace Labels
abbrev T (n : ℕ) := Fin n × Fin n × Fin n
variable {n : ℕ}
def t (i : Fin n) : ℝ := (2*i.val+1:ℝ)/n-1
def mate (i : T n) : T n := (i.1,i.2.2,i.2.1)
def flip (i : T n) : T n := (i.2.1,i.1,i.2.2)
def flag (i : T n) := decide (i.2.2 < i.2.1)
def label (i : T n) := t i.1 + t i.2.1
def bias (i : T n) := L * label i
def fine (i : T n) := (bias i,flag i)
theorem inv : Function.Involutive (@mate n) := fun _ => rfl
theorem inv' : Function.Involutive (@flip n) := fun _ => rfl

variable [NeZero n]

theorem npos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

theorem t_bounds (i : Fin n) : -1 ≤ t i ∧ t i ≤ 1 := by
  have hn : 0 < (n:ℝ) := npos
  have h : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  unfold t
  constructor <;> field_simp [(@npos n _).ne'] <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

omit [NeZero n] in
theorem t_le {i j : Fin n} (h : i ≤ j) : t i ≤ t j := by
  unfold t
  have : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
  gcongr

theorem small : cube (@bias n) := by
  intro i
  have a := t_bounds i.1
  have b := t_bounds i.2.1
  unfold bias label
  rw [abs_mul,abs_of_pos L_pos]
  have c : |t i.1+t i.2.1| ≤ 2 := abs_le.mpr ⟨by linarith [a.1,b.1],by linarith [a.2,b.2]⟩
  linarith [mul_le_mul_of_nonneg_left c L_pos.le,L_hi]

def grid (n j : ℕ) := (2*j+1:ℝ)/n-1

omit [NeZero n] in
theorem first (k : ℕ) : (∑ j ∈ range k, grid n j) = (k:ℝ)^2/n-k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih,grid]; push_cast; ring

theorem mean_t : av (@t n) = 0 := by
  change (∑ i : Fin n, grid n i.val)/↑(Fintype.card (Fin n)) = _
  rw [Fin.sum_univ_eq_sum_range,first,Fintype.card_fin]
  field_simp [(@npos n _).ne']; ring

theorem second (k : ℕ) :
    (∑ j ∈ range k, (grid n j)^2) =
      (4*(k:ℝ)^3-k)/(3*n^2) - 2*(k:ℝ)^2/n+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,grid]
    push_cast
    field_simp [(@npos n _).ne']
    ring

theorem variance : av (fun i : Fin n => t i ^ 2) = 1/3-1/(3*(n:ℝ)^2) := by
  change (∑ i : Fin n, grid n i.val ^ 2)/↑(Fintype.card (Fin n)) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => grid n i ^ 2),second,Fintype.card_fin]
  field_simp [(@npos n _).ne']; ring

theorem triple (x : T n → ℝ) :
    av x = av fun r => av fun u => av fun v => x (r,u,v) := by
  rw [av_prod]
  exact Law.congr _ fun r => av_prod _

theorem visible (x : T n → ℝ) (hx : respects bias x) : raw mate bias x ≤ visibleValue := by
  let y (r u : Fin n) := x (r,u,u)
  let z (i : T n) := t i.1 * x i
  have e (r u v : Fin n) : x (r,u,v) = y r u := hx _ _ rfl
  have hflip (i : T n) : x (flip i) = x i := hx _ _ (by simp [bias,label,flip,add_comm])
  have a : pair id bias x = 2*L*av z := by
    have eq : (fun i => bias (id i) * x i) = (fun i => L*(z i + z (flip i))) := by
      ext i; unfold z; rw [hflip]; simp only [bias,label,flip,id_eq]; ring
    unfold pair
    rw [eq]
    have h := perm_inv inv' z
    unfold av at *
    rw [Law.scale,Law.add,h]; ring
  let m := fun r => av (y r)
  have b : av z = av (fun r => t r * m r) := by
    rw [triple]
    refine Law.congr _ fun r => ?_
    simp only [z,e,av,Law.const,Law.scale,m]
  have c : pair mate x x = av (fun r => m r ^ 2) := by
    unfold pair
    rw [triple]
    refine Law.congr _ fun r => ?_
    simp only [mate,e,av,Law.mul,Law.scale,m,sq]
  have hle := (Law.uniform (Fin n)).mono (f := fun r => 2*L*(t r*m r)-m r^2)
    (g := fun r => L^2*t r^2) (fun r => by nlinarith [sq_nonneg (L*t r-m r)])
  rw [Law.sub,Law.scale,Law.scale] at hle
  unfold raw visibleValue
  rw [a,b,c]
  have hv := @variance n _
  unfold av at *
  rw [hv] at hle
  linarith [mul_nonneg (sq_nonneg L) (by positivity : (0:ℝ) ≤ 1/(3*(n:ℝ)^2))]

theorem split_row (u : Fin n) (a b : ℕ → ℝ) :
    av (fun v : Fin n => if v < u then a v.val else b v.val) =
      ((∑ j ∈ range u.val, a j) + (∑ j ∈ Finset.Ico u.val n, b j))/n := by
  rw [av,Law.uniform_E,Fintype.card_fin]
  change (∑ v : Fin n, (fun j => if j < u.val then a j else b j) v.val)/↑n = _
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < u.val then a j else b j),
    ← sum_range_add_sum_Ico _ u.isLt.le]
  congr 2
  · exact sum_congr rfl fun j hj => if_pos (mem_range.mp hj)
  · exact sum_congr rfl fun j hj => if_neg (not_lt.mpr (mem_Ico.mp hj).1)

theorem spin_row (r u : Fin n) :
    av (fun v => bit (flag (r,u,v))) = t u - 1/(n:ℝ) := by
  simp only [bit,flag,decide_eq_true_eq]
  rw [split_row u (fun _ => 1) (fun _ => -1)]
  simp only [sum_const,card_range,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub u.isLt.le,t]
  field_simp [(@npos n _).ne']
  ring

theorem tie_row (u : Fin n) : av (fun v => if v = u then (1:ℝ) else 0) = 1/(n:ℝ) := by
  simp [av,Law.uniform_E]

theorem hidden :
    hiddenValue - 3/(n:ℝ) ≤ raw mate (@bias n) (fun i => bit (flag i)) := by
  let x := fun i : T n => bit (flag i)
  have a : pair mate x x = -1+2/(n:ℝ) := by
    unfold pair
    rw [triple]
    apply Eq.trans _ ((Law.uniform (Fin n)).const _)
    apply Law.congr
    intro r
    apply Eq.trans _ ((Law.uniform (Fin n)).const _)
    apply Law.congr
    intro u
    have e : (fun v => x (mate (r,u,v))*x (r,u,v)) =
        (fun v => -1 + 2*(if v = u then (1:ℝ) else 0)) := by
      ext v
      rcases lt_trichotomy u v with h|h|h
      · simp [x,flag,bit,mate,h,h.not_gt,h.ne']
      · subst v; norm_num [x,flag,bit,mate]
      · simp [x,flag,bit,mate,h,h.not_gt,h.ne]
    have he := tie_row u
    unfold av at he
    rw [e,av,Law.add,Law.const,Law.scale,he]; ring
  have b : pair id bias x = L*(1/3-1/(3*(n:ℝ)^2)) := by
    unfold pair
    rw [triple]
    have e (r u : Fin n) : av (fun v => bias (id (r,u,v))*x (r,u,v)) =
        L*(t r*t u - t r/n + t u^2 - t u/n) := by
      have h := spin_row r u
      unfold av at *
      rw [show (fun v => bias (id (r,u,v))*x (r,u,v)) =
        (fun v => (L*(t r+t u))*bit (flag (r,u,v))) from rfl,Law.scale,h]
      ring
    simp_rw [e]
    have m := @mean_t n _
    have v := @variance n _
    unfold av at *
    simp only [Law.scale,Law.sub,Law.add,Law.const,Law.div,m,v,mul_zero,zero_div]
    ring
  change _ ≤ raw mate bias x
  unfold raw hiddenValue
  rw [a,b]
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  field_simp [(@npos n _).ne']
  nlinarith [L_hi]

end Labels
end OneRound.Hardness
