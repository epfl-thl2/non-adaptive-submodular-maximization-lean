import OneRound.Hardness.Cutoff
import Mathlib.Data.Fintype.Perm

/-! # Centered quadratic forms for a uniform collection of paired positions -/

noncomputable section
open Finset
namespace OneRound.Hardness

variable {ι : Type} [Fintype ι] [Nonempty ι]

abbrev av (x : ι → ℝ) := (Law.uniform ι).E x
abbrev dim (ι : Type) [Fintype ι] := (Fintype.card ι : ℝ)
theorem dim_pos (ι : Type) [Fintype ι] [Nonempty ι] : 0 < dim ι := by
  unfold dim; positivity

theorem perm_avg (e : Equiv.Perm ι) (x : ι → ℝ) : av (fun i => x (e i)) = av x := by
  unfold av
  rw [Law.uniform_E,Law.uniform_E,Equiv.sum_comp e x]

theorem perm_inv {p : ι → ι} (hp : Function.Involutive p) (x : ι → ℝ) :
    av (fun i => x (p i)) = av x := perm_avg ⟨p,p,hp,hp⟩ x

def pair (p : ι → ι) (x y : ι → ℝ) := av fun i => x (p i) * y i
def cov (p : ι → ι) (x y : ι → ℝ) := pair p x y - av x * av y
def spread (x : ι → ℝ) := cov id x x
def cube (x : ι → ℝ) := ∀ i, |x i| ≤ 1

variable {p : ι → ι} {u v : ι → ℝ}

theorem pair_symm (hp : Function.Involutive p) (x y : ι → ℝ) :
    pair p x y = pair p y x := by
  unfold pair
  rw [← perm_inv hp (fun i => x (p i)*y i)]
  exact Law.congr _ fun i => by rw [hp i,mul_comm]

theorem cov_symm (hp : Function.Involutive p) (x y : ι → ℝ) :
    cov p x y = cov p y x := by rw [cov,cov,pair_symm hp,mul_comm (av x)]

theorem cov_eq (p : ι → ι) (x y : ι → ℝ) :
    cov p x y = av fun i => (x (p i) - av x)*y i := by
  simp only [cov,pair,av,sub_mul,Law.sub,Law.scale]

theorem centered (hp : Function.Involutive p) (x : ι → ℝ) :
    cov p x x = av fun i => (x (p i) - av x)*(x i - av x) := by
  have e := perm_inv hp x
  unfold av at *
  simp only [cov,pair,av,sub_mul,mul_sub,Law.sub,Law.mul,Law.scale,Law.const,e]
  ring

theorem spread_eq (x : ι → ℝ) : spread x = av (fun i => (x i-av x)^2) := by
  simp only [spread,centered (p := id) (fun _ => rfl),sq,id_eq]

theorem spread_nonneg (x : ι → ℝ) : 0 ≤ spread x := by
  rw [spread_eq]; exact Law.nonneg _ fun i => sq_nonneg (x i-av x)

theorem cov_diag (hp : Function.Involutive p) (x : ι → ℝ) : |cov p x x| ≤ spread x := by
  rw [centered hp,spread_eq]
  have e := perm_inv hp (fun i => (x i - av x)^2)
  apply (Law.abs_E_le _ _).trans
  apply le_trans _ (le_of_eq (show
    av (fun i => ((x (p i)-av x)^2+(x i-av x)^2)/2) = _ by
      unfold av at *
      rw [Law.div,Law.add,e]; ring))
  apply Law.mono
  intro i
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ((x (p i)-av x)+(x i-av x)),
    sq_nonneg ((x (p i)-av x)-(x i-av x))]

theorem coord_le (hu : ∀ i, 0 ≤ u i) (i : ι) : u i ≤ dim ι * av u := by
  unfold av dim
  rw [Law.uniform_E,mul_div_cancel₀ _ (dim_pos ι).ne']
  exact single_le_sum (fun j _ => hu j) (mem_univ i)

theorem av_nonneg (hu : ∀ i, 0 ≤ u i) : 0 ≤ av u := Law.nonneg _ hu

theorem pair_nn (p : ι → ι) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ pair p u v := Law.nonneg _ fun i => mul_nonneg (hu (p i)) (hv i)

theorem cov_bound (p : ι → ι) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    |cov p u v| ≤ dim ι * (av u * av v) := by
  have h1 : pair p u v ≤ (dim ι * av u) * av v := by
    unfold av
    rw [← Law.scale]
    exact Law.mono _ fun i => mul_le_mul_of_nonneg_right (coord_le hu _) (hv _)
  have hd : 1 ≤ dim ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  have hn := mul_nonneg (av_nonneg hu) (av_nonneg hv)
  unfold cov
  rw [abs_le]
  constructor <;> linarith [pair_nn p hu hv,mul_le_mul_of_nonneg_right hd hn]

theorem cov_one (p : ι → ι) (x : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    |cov p x u| ≤ Real.sqrt (dim ι*spread x)*av u := by
  rw [cov_eq]
  apply (Law.abs_E_le _ _).trans
  conv_rhs => unfold av; rw [← Law.scale]
  apply Law.mono
  intro i
  rw [abs_mul,abs_of_nonneg (hu i)]
  apply mul_le_mul_of_nonneg_right _ (hu i)
  have he := coord_le (u := fun j => (x j-av x)^2) (fun j => sq_nonneg _) (p i)
  rw [← spread_eq] at he
  exact (Real.abs_le_sqrt he)

theorem cov_prod (p q : ι → ι) (x : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    |cov p x u * cov q x v| ≤ spread x * (dim ι * (av u * av v)) := by
  rw [abs_mul]
  apply (mul_le_mul (cov_one p x hu) (cov_one q x hv) (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (av_nonneg hu))).trans
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (mul_nonneg (dim_pos ι).le (spread_nonneg x))]
  exact le_of_eq (by ring)

end OneRound.Hardness
