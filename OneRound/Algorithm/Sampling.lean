import OneRound.Probability

/-! # Expected absolute error of independent bounded samples -/

noncomputable section
open Finset
namespace OneRound.Law
variable {α : Type} [Fintype α] {s : ℕ}

def mean (s : ℕ) (f : Fin s → ℝ) := (∑ i, f i) / s

theorem mean_center (hs : 0 < s) (f : Fin s → ℝ) (μ : ℝ) :
    mean s f - μ = (∑ i, (f i - μ))/s := by
  unfold mean
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ (show (s:ℝ) ≠ 0 by positivity)]

omit [Fintype α] in
theorem variance (p : Law α) (f : α → ℝ) {M : ℝ} (hb : ∀ a, |f a| ≤ M) :
    p.E (fun x => (f x-p.E f)^2) ≤ M^2 := by
  have hh : p.E (fun x => f x ^ 2) ≤ M^2 := p.le fun x => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _
  simp_rw [sub_sq]
  rw [add,sub,mul,scale,const]
  nlinarith [sq_nonneg (p.E f)]

theorem iid_sq (p : Law α) (f : α → ℝ) {M : ℝ} (hb : ∀ a, |f a| ≤ M) :
    (iid fun _ : Fin s => p).E (fun x => (∑ i, (f (x i)-p.E f))^2) ≤ s*M^2 := by
  let F := fun a => f a - p.E f
  let q := iid fun _ : Fin s => p
  have ez : p.E F = 0 := by unfold F; rw [sub,const,sub_self]
  have cross (i j : Fin s) :
      q.E (fun x => F (x i)*F (x j)) ≤ if j = i then M^2 else 0 := by
    by_cases h : j = i
    · subst j
      rw [if_pos rfl, iid_single (fun _ : Fin s => p) i (fun a => F a * F a)]
      simpa only [F, sq] using variance p f hb
    rw [if_neg h,iid_pair (fun _ : Fin s => p) (Ne.symm h) F F,ez,zero_mul]
  change q.E (fun x => (∑ i, F (x i))^2) ≤ _
  simp_rw [sq, sum_mul, mul_sum]
  rw [q.sum]
  have h : (∑ _i : Fin s, M*M) = (s:ℝ)*(M*M) := by simp
  apply le_trans _ h.le
  apply sum_le_sum
  intro i _
  rw [q.sum]
  have a := sum_le_sum (s := univ) (fun j _ => cross i j)
  simpa [sq] using a

theorem mean_error (p : Law α) (f : α → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ a, |f a| ≤ M) (hs : 0 < s) :
    (iid fun _ : Fin (s^2) => p).E (fun x => |mean (s^2) (fun i => f (x i)) - p.E f|) ≤ M/s := by
  let q := iid fun _ : Fin (s^2) => p
  let D (x : Fin (s^2) → α) := mean (s^2) (fun i => f (x i)) - p.E f
  change q.E (fun x => |D x|) ≤ _
  have h := q.sq_E_le (fun x => |D x|)
  simp only [sq_abs] at h
  have hh : q.E (fun x => D x ^ 2) ≤ (M/s)^2 := by
    unfold D
    simp_rw [mean_center (pow_pos hs 2),div_pow]
    rw [q.div]
    have hq := iid_sq (s := s^2) p f hb
    change q.E _ ≤ _ at hq
    push_cast at hq ⊢
    field_simp
    linarith
  exact le_of_sq_le_sq (h.trans hh) (div_nonneg hm (by positivity))

end OneRound.Law
