import OneRound.Hardness.Labels

/-! # Bounding the cost of ties in the finite orientation -/

noncomputable section
open Finset
namespace OneRound.Hardness.Labels

variable {n : ℕ}

def high (r u v : Fin n) :=
  if r < v then t r + 3*t u - 4*t v - 2
  else if u < r then -t r + 4*t u - 3*t v - 2
  else 5*(t u - t v) - 2

def sigma (i : T n) :=
  if i.2.2 < i.2.1 then high i.1 i.2.1 i.2.2
  else if i.2.1 < i.2.2 then -high i.1 i.2.2 i.2.1 else 0

def lin (i : T n) := t i.1 + 3*t i.2.1 - 4*t i.2.2 + if i.2.2 < i.2.1 then -2 else 2

theorem sigma_flip (i : T n) : sigma (mate i) = -sigma i := by
  unfold sigma mate
  dsimp only
  split_ifs <;> first | rfl | omega | simp

variable [NeZero n]

theorem high_bound (r u v : Fin n) (h : v < u) : |high r u v| ≤ 8 := by
  obtain ⟨hr,hr'⟩ := t_bounds r
  obtain ⟨hu,hu'⟩ := t_bounds u
  obtain ⟨hv,hv'⟩ := t_bounds v
  have hvu := t_le h.le
  unfold high
  split
  · rename_i h1
    rw [abs_le]; constructor <;> linarith [t_le h1.le]
  split
  · rename_i h1
    rw [abs_le]; constructor <;> linarith [t_le h1.le]
  rw [abs_le]; constructor <;> linarith

theorem sigma_bound (i : T n) : |sigma i| ≤ 8 := by
  unfold sigma
  split_ifs with h h'
  · exact high_bound _ _ _ h
  · rw [abs_neg]; exact high_bound _ _ _ h'
  norm_num

theorem lin_bound (i : T n) : |lin i| ≤ 10 := by
  obtain ⟨hr,hr'⟩ := t_bounds i.1
  obtain ⟨hu,hu'⟩ := t_bounds i.2.1
  obtain ⟨hv,hv'⟩ := t_bounds i.2.2
  unfold lin
  rw [abs_le]
  split <;> constructor <;> linarith

theorem zero_row (r u : Fin n) (x : T n → ℝ) (hx : respects fine x) :
    av (fun v => (lin (r,u,v)-label (r,u,v)-2/(n:ℝ))*x (r,u,v)) = 0 := by
  let a := fun j => (2*t u - 4*grid n j - 2 - 2/n)*x (r,u,0)
  let b := fun j => (2*t u - 4*grid n j + 2 - 2/n)*x (r,u,u)
  have e (v : Fin n) : (lin (r,u,v)-label (r,u,v)-2/(n:ℝ))*x (r,u,v) =
      if v < u then a v.val else b v.val := by
    by_cases h : v < u
    · have h0 : (0 : Fin n) < u := lt_of_le_of_lt (Fin.zero_le _) h
      have he := hx (r,u,v) (r,u,0) (by simp [fine,flag,h,h0,bias,label])
      simp only [lin,label,if_pos h,he,a,t,grid]; ring
    · have he := hx (r,u,v) (r,u,u) (by simp [fine,flag,h,bias,label])
      simp only [lin,label,if_neg h,he,b,t,grid]; ring
  simp_rw [e]
  rw [split_row u a b]
  have h1 : ∑ j ∈ range u.val, a j = 0 := by
    unfold a
    rw [← sum_mul,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum _ (grid n) 4,first]
    simp only [sum_const,card_range,nsmul_eq_mul,t]
    field_simp [(@npos n _).ne']
    ring
  have h2 : ∑ j ∈ Finset.Ico u.val n, b j = 0 := by
    unfold b
    rw [← sum_mul,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum _ (grid n) 4,
      sum_Ico_eq_sub (grid n) u.isLt.le,first,first]
    simp only [sum_const,Nat.card_Ico,Nat.cast_sub u.isLt.le,nsmul_eq_mul,t]
    field_simp [(@npos n _).ne']
    ring
  rw [h1,h2,zero_add,zero_div]

def residual (x : T n → ℝ) (i : T n) := (lin i-sigma i)*x i

omit [NeZero n] in
set_option maxHeartbeats 1000000 in
theorem cancellation (x : T n → ℝ) (hx : respects fine x) (r u v : Fin n)
    (h1 : r ≠ u) (h2 : r ≠ v) (h3 : u ≠ v) :
    residual x (r,u,v) + residual x (u,r,v) = 0 := by
  have e (h : v < u ↔ v < r) : x (u,r,v) = x (r,u,v) :=
    hx _ _ (by simp [fine,bias,label,flag,add_comm,h])
  simp only [residual,lin,sigma,high]
  rcases lt_or_gt_of_ne h3 with h|h
  · by_cases a : r < v
    · have h' := e (by omega)
      rw [h']
      split_ifs <;> first | omega | ring1
    · split_ifs <;> first | omega | ring1
  · by_cases a : v < r
    · have h' := e (by omega)
      rw [h']
      split_ifs <;> first | omega | ring1
    · split_ifs <;> first | omega | ring1

def tie (i j : Fin n) : ℝ := if i = j then 1 else 0
def ties (i : T n) := tie i.1 i.2.1 + tie i.1 i.2.2 + tie i.2.1 i.2.2

theorem tie_mean : av (@ties n) = 3/(n:ℝ) := by
  have e (i : Fin n) : av (tie i) = 1/(n:ℝ) := by simp [tie,av,Law.uniform_E]
  rw [triple]
  have e' (r u : Fin n) : av (fun v => ties (r,u,v)) = tie r u + 1/n + 1/n := by
    have er := e r
    have eu := e u
    unfold av at *
    simp only [ties,Law.add,Law.const,er,eu]
  simp_rw [e']
  unfold av at *
  simp only [Law.add,Law.const,e]
  ring

theorem residual_lower (x : T n → ℝ) (hc : cube x) (hx : respects fine x) :
    -54/(n:ℝ) ≤ av (residual x) := by
  have h (i : T n) : |residual x i| ≤ 18 := by
    unfold residual
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hc i)).trans
      ((abs_sub _ _).trans (by linarith [lin_bound i,sigma_bound i]))
  have a (i : T n) : -36*ties i ≤ residual x i + residual x (flip i) := by
    rcases i with ⟨r,u,v⟩
    have h1 := (abs_le.mp (h (r,u,v))).1
    have h2 := (abs_le.mp (h (u,r,v))).1
    simp only [flip,ties,tie]
    by_cases a : r = u
    · split_ifs <;> linarith
    by_cases b : r = v
    · split_ifs <;> linarith
    by_cases c : u = v
    · split_ifs; linarith
    rw [if_neg a,if_neg b,if_neg c,cancellation x hx _ _ _ a b c]
    norm_num
  have h' := (Law.uniform (T n)).mono a
  have e := perm_inv inv' (residual x)
  have e' := @tie_mean n _
  unfold av at *
  rw [Law.add,Law.scale,e,e'] at h'
  simp only [div_eq_mul_inv] at h' ⊢
  linarith

end OneRound.Hardness.Labels
