import OneRound.Algorithm.Envelope
import OneRound.Transport.Density
import Mathlib.Algebra.BigOperators.Intervals

/-! # Replacing pivot integrals by midpoint sums -/

noncomputable section
open Finset intervalIntegral
open MeasureTheory (volume)
namespace OneRound.Grid

def mirror (f : ℝ → ℝ) (x : ℝ) := -f (1-x)

theorem mirror_mirror (f : ℝ → ℝ) : mirror (mirror f) = f := by ext; simp [mirror]

theorem rev_mem {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 2) : 1-x ∈ Set.Icc (-1:ℝ) 2 :=
  ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem Curve.mirror {M K : ℝ} {f : ℝ → ℝ} (hf : Curve M K f) : Curve M K (mirror f) where
  nonneg := hf.nonneg
  lip_nonneg := hf.lip_nonneg
  cont := by unfold Grid.mirror; have := hf.cont; fun_prop
  bound x hx := by simpa [Grid.mirror] using hf.bound _ (rev_mem hx)
  anti _ hx _ hy h := neg_le_neg (hf.anti (rev_mem hy) (rev_mem hx) (sub_le_sub_left h _))
  lip x hx y hy := by
    have a := hf.lip _ (rev_mem hy) _ (rev_mem hx)
    rw [show 1-y-(1-x) = x-y by ring] at a
    unfold Grid.mirror; rw [show -f (1-x) - -f (1-y) = f (1-y)-f (1-x) by ring]; exact a

def charge (N : ℕ) (g : ℕ → ℝ) (j : ℕ) :=
  avg (reserve (atX N j)) (g (N+j)) (val N g j)
def mid (n j : ℕ) := atX (2*n) (2*j+1)
def rev (n j : ℕ) := n-1-j
def U (n : ℕ) (g : ℕ → ℝ) (j : ℕ) := charge (2*n) g (2*j+1)
def extra (g : ℕ → ℝ) (j : ℕ) := g (2*j+1)
def error (n : ℕ) (M K : ℝ) := (2*K+40*M)*step (2*n)

variable {n j : ℕ} {M K : ℝ} {f : ℝ → ℝ}

theorem even (hn : 0 < n) : 0 < 2*n := by omega
theorem rev_lt (hj : j < n) : rev n j < n := by unfold rev; omega
theorem rev_rev (hj : j < n) : rev n (rev n j) = j := by unfold rev; omega
theorem mid_rev (hn : 0 < n) (hj : j < n) : mid n (rev n j) = 1-mid n j := by
  unfold mid
  have h := atX_add (2*n) (2*(rev n j)+1) (2*j+1)
  rw [show 2*rev n j+1+(2*j+1) = 2*n by unfold rev; omega,atX_N (even hn)] at h
  linarith

theorem atX_double (n j : ℕ) : atX n j = atX (2*n) (2*j) := by
  unfold atX step
  push_cast
  by_cases h : (n:ℝ) = 0
  · simp [h]
  field_simp

theorem mid_left (n j : ℕ) : mid n j = atX n j + step (2*n) := by
  rw [mid,atX_succ,← atX_double]
theorem mid_right (n j : ℕ) : atX n (j+1) = mid n j + step (2*n) := by
  rw [atX_double,show 2*(j+1) = 2*j+1+1 by omega, atX_succ,mid]
theorem mid_unit (hn : 0 < n) (hj : j < n) : mid n j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨atX_nonneg _ _,(atX_mono (2*n) (show 2*j+1 ≤ 2*n by omega)).trans_eq (atX_N (even hn))⟩

theorem reserve_unit (x : ℝ) : reserve x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨reserve_nonneg _,by linarith [reserve_le x]⟩

theorem reserve_lip {x y t : ℝ} (h : |x-y| ≤ t) : |reserve x-reserve y| ≤ 3*t := by
  have ht := (abs_nonneg _).trans h
  rw [abs_le] at h ⊢
  unfold reserve
  constructor <;> simp only [max_def,min_def] <;> split_ifs <;> linarith [h.1,h.2]

theorem Curve.interp_mid (hf : Curve M K f) (hn : 0 < n) (hj : j < n) {x : ℝ}
    (hx : x ∈ Set.Icc (atX n j) (atX n (j+1))) :
    |V (2*n) f (2*j+1) - interp (2*n) (V (2*n) f) x| ≤ 6*M*step (2*n) := by
  rw [abs_le]
  by_cases h : x ≤ mid n j
  · have hc := hf.cell_bound (even hn) (show 2*j < 2*(2*n) by omega)
      ⟨(atX_double n j).symm.trans_le hx.1,h⟩
    have hd := hf.V_drop (even hn) (show 2*j < 2*(2*n) by omega)
    constructor <;> linarith [hc.1,hc.2,hd.1,hd.2]
  · have hc := hf.cell_bound (even hn) (show 2*j+1 < 2*(2*n) by omega)
      ⟨(le_of_not_ge h : mid n j ≤ x), hx.2.trans_eq
        (by rw [mid_right,atX_succ,mid] : atX n (j+1) = atX (2*n) (2*j+1+1))⟩
    have hd := hf.V_drop (even hn) (show 2*j+1 < 2*(2*n) by omega)
    constructor <;> linarith [hc.1,hc.2,hd.1,hd.2]

theorem near_mid {x : ℝ} (hx : x ∈ Set.Icc (atX n j) (atX n (j+1))) :
    |mid n j - x| ≤ step (2*n) := by
  rw [abs_le]; constructor <;> linarith [hx.1,hx.2,mid_left n j,mid_right n j]

theorem cell_unit (hn : 0 < n) (hj : j < n) {x : ℝ}
    (hx : x ∈ Set.Icc (atX n j) (atX n (j+1))) : x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(atX_nonneg n j).trans hx.1,hx.2.trans ((atX_mono n (show j+1 ≤ n from hj)).trans_eq (atX_N hn))⟩

theorem Curve.U_near (hf : Curve M K f) (hn : 0 < n) (hj : j < n) {x : ℝ}
    (hx : x ∈ Set.Icc (atX n j) (atX n (j+1))) :
    U n (samples (2*n) f) j ≤
      Transport.up f (envelope (2*n) M K f) x + error n M K := by
  let a := V (2*n) f (2*j+1)
  let b := f (mid n j)
  have hu := mid_unit hn hj
  have ht := cell_unit hn hj hx
  have ha : |a| ≤ M := hf.V_bound (even hn) (by omega)
  have hy : mid n j ∈ Set.Icc (-1:ℝ) 2 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hb : |b| ≤ M := hf.bound _ hy
  have hdiff : |b-a| ≤ 2*M := (abs_sub _ _).trans (by linarith)
  have hr := reserve_lip (near_mid hx)
  have hmul : (reserve (mid n j)-reserve x)*(b-a) ≤ 3*step (2*n)*(2*M) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hr hdiff (abs_nonneg _) (by linarith [pos (even hn)]))
  have hx' : x ∈ Set.Icc (-1:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hv : b - f x ≤ K*step (2*n) :=
    (abs_le.mp (hf.lip _ hy _ hx')).2.trans (mul_le_mul_of_nonneg_left (near_mid hx) hf.lip_nonneg)
  have hd : a - envelope (2*n) M K f x ≤ 6*M*step (2*n) + loss (2*n) M K :=
    by unfold envelope a; linarith [(abs_le.mp (hf.interp_mid hn hj hx)).2]
  have hs := pos (even hn)
  have hm := mul_nonneg hf.nonneg hs.le
  have hk := mul_nonneg hf.lip_nonneg hs.le
  have hq := reserve_unit x
  have h1 := mul_le_mul_of_nonneg_left hv hq.1
  have h2 := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hq.2)
  have h4 := mul_nonneg hq.1 (by unfold loss; linarith : 0 ≤ 6*M*step (2*n)+loss (2*n) M K)
  have he : U n (samples (2*n) f) j = avg (reserve (mid n j)) b a := by
    simp only [U,charge,samples,pt_eq (even hn)]; rfl
  rw [he]
  unfold avg Transport.up error
  unfold loss at h2 h4
  linarith only [hm,hmul,h1,h2,h4,mul_le_mul_of_nonneg_right hq.2 hk]

/-- A one-sided cellwise comparison suffices even when the error is nonzero. -/
theorem quadrature {l r : ℕ} (hn : 0 < n) (hl : l ≤ r) (hr : r ≤ n)
    {g : ℕ → ℝ} {F : ℝ → ℝ} (cf : Continuous F)
    {e : ℝ} (he : 0 ≤ e)
    (hc : ∀ j, j < n → ∀ x ∈ Set.Icc (atX n j) (atX n (j+1)), g j ≤ F x + e) :
    step n * (∑ j ∈ Finset.Ico l r, g j) ≤ (∫ x in atX n l..atX n r, F x) + e := by
  have h : step n * (∑ j ∈ Finset.Ico l r, g j) ≤
      ∫ x in atX n l..atX n r, F x + e := by
    induction r,hl using Nat.le_induction with
    | base => simp
    | succ r hr' ih =>
      have hrn : r < n := hr
      have hj := integral_mono_on (atX_mono n (Nat.le_succ r))
        (f := fun _ => g r) (g := fun x => F x + e) (μ := volume)
        (continuous_const.intervalIntegrable _ _) ((cf.add continuous_const).intervalIntegrable _ _)
        (hc r hrn)
      rw [integral_const,smul_eq_mul,atX_succ,add_sub_cancel_left] at hj
      rw [sum_Ico_succ_top hr',mul_add, ← Transport.splitI _ (atX n r) _ (by fun_prop)]
      rw [atX_succ]
      exact add_le_add (ih hrn.le) hj
  rw [Transport.twice cf continuous_const,integral_const,smul_eq_mul] at h
  have hu := (atX_mono n hr).trans_eq (atX_N hn)
  linarith [mul_le_mul_of_nonneg_right (by linarith [atX_nonneg n l] : atX n r-atX n l ≤ 1) he]

end OneRound.Grid
