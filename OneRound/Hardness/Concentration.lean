import OneRound.Hardness.Moments

/-! # An exponential bound for independent columns, using only finite sums -/

noncomputable section
open Finset Real
open scoped Classical
namespace OneRound.Hardness

def miss (P : Prop) : ℝ := if P then 0 else 1

theorem miss_nn (P : Prop) : 0 ≤ miss P := by unfold miss; split <;> norm_num

theorem miss_mono {P Q : Prop} (h : P → Q) : miss Q ≤ miss P := by
  unfold miss; split_ifs <;> norm_num
  tauto

variable {α β : Type}

theorem union_bound [Fintype β] (p : Law α) (E : β → α → Prop) {a : ℝ}
    (h : ∀ j, p.E (fun x => miss (E j x)) ≤ a) :
    p.E (fun x => miss (∀ j, E j x)) ≤ dim β * a := by
  have b (x : α) : miss (∀ j, E j x) ≤ ∑ j, miss (E j x) := by
    by_cases hx : ∀ j, E j x
    · rw [miss,if_pos hx]
      exact sum_nonneg fun i _ => miss_nn _
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact le_trans (by simp [miss,hi,show ¬∀ j, E j x from fun h => hi (h i)]) (single_le_sum (f := fun j => miss (E j x))
      (fun _ _ => miss_nn _) (mem_univ i))
  apply (p.mono b).trans
  rw [p.sum]
  simpa [dim] using sum_le_sum (s := univ) fun j _ => h j

theorem with_exception (p : Law α) {E : α → Prop} {a b K : ℝ}
    (h : p.E (fun x => miss (E x)) ≤ a) (hk : 0 ≤ K)
    (f : α → ℝ) (hf : ∀ x, E x → f x ≤ b) (ht : ∀ x, f x ≤ b+K) :
    p.E f ≤ b + K*a := by
  have hh (x : α) : f x ≤ b + K*miss (E x) := by
    by_cases hx : E x
    · simpa [miss,hx] using hf x hx
    simpa [miss,hx] using ht x
  apply (p.mono hh).trans
  rw [p.add,p.const,p.scale]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hk)

theorem mgf (p : Law α) (f : α → ℝ) (hf : cube f) {t : ℝ} (ht : |t| ≤ 1/2) :
    p.E (fun x => exp (t*(f x-p.E f))) ≤ exp (4*t^2) := by
  have h (x : α) : exp (t*(f x-p.E f)) ≤ 1 + t*(f x-p.E f) + 4*t^2 := by
    have he : |f x - p.E f| ≤ 2 := (abs_sub _ _).trans (by linarith [hf x,p.abs_le hf])
    have ha : |t*(f x - p.E f)| ≤ 1 := by
      rw [abs_mul]
      linarith [mul_le_mul ht he (abs_nonneg _) (by norm_num)]
    have hb := (abs_le.mp (abs_exp_sub_one_sub_id_le ha)).2
    have hc := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hc
    linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg t)]
  apply (p.mono h).trans
  rw [p.add,p.add,p.const,p.scale,p.sub,p.const,p.const]
  linarith [add_one_le_exp (4*t^2)]

def rate (d : ℝ) := d^2/16

variable {m : ℕ} [NeZero m] [Fintype α]

theorem upper_tail (p : Law α) (Y : Fin m → α → ℝ) (hy : ∀ j, cube (Y j))
    {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    (Law.iid (fun _ : Fin m => p)).E
      (fun x => miss (av (fun j => Y j (x j)) - av (fun j => p.E (Y j)) ≤ d))
      ≤ exp (-rate d * m) := by
  let t := d/8
  let w (j : Fin m) (a : α) := exp (t*(Y j a - p.E (Y j)))
  have ht : 0 < t := by unfold t; positivity
  have hw (j : Fin m) : p.E (w j) ≤ exp (4*t^2) :=
    mgf p _ (hy j) (by rw [abs_of_pos ht]; unfold t; linarith)
  have h (x : Fin m → α) :
      miss (av (fun j => Y j (x j)) - av (fun j => p.E (Y j)) ≤ d) ≤
        exp (-t*d*m) * ∏ j, w j (x j) := by
    unfold w miss
    rw [← Real.exp_sum,← Real.exp_add]
    split
    · exact (exp_pos _).le
    rename_i hh
    rw [← mul_sum, sum_sub_distrib]
    simp only [av,Law.uniform_E,Fintype.card_fin,← sub_div] at hh
    have hn : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    apply Real.one_le_exp_iff.mpr
    linarith [mul_le_mul_of_nonneg_left ((lt_div_iff₀ hn).mp (lt_of_not_ge hh)).le ht.le]
  apply (Law.mono _ h).trans
  rw [Law.scale,Law.iid_prod (fun _ => p) w]
  have hle := prod_le_prod (s := univ) (fun j _ => p.nonneg (fun a => (exp_pos _).le) :
    ∀ j ∈ (univ : Finset (Fin m)), 0 ≤ p.E (w j)) (fun j _ => hw j)
  apply (mul_le_mul_of_nonneg_left hle (exp_pos _).le).trans
  rw [← Real.exp_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Real.exp_add]
  exact le_of_eq (by unfold rate t; congr 1; ring)

theorem two_tail (p : Law α) (Y : Fin m → α → ℝ) (hy : ∀ j, cube (Y j))
    {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    (Law.iid (fun _ : Fin m => p)).E
      (fun x => miss (|av (fun j => Y j (x j)) - av (fun j => p.E (Y j))| ≤ d))
      ≤ 2*exp (-rate d * m) := by
  have a := upper_tail p Y hy hd hu
  have b := upper_tail p (fun j a => -Y j a) (fun j a => by rw [abs_neg]; exact hy j a) hd hu
  simp only [av,Law.neg] at a b ⊢
  rw [two_mul]
  apply le_trans _ (add_le_add a b)
  rw [← Law.add]
  apply Law.mono
  intro x
  rw [abs_le]
  unfold miss
  split_ifs <;> try norm_num
  rename_i h _ _
  exact False.elim (h ⟨by linarith, by assumption⟩)

theorem concentrated [Fintype β] (p : Law α) (Y : β → Fin m → α → ℝ)
    (hy : ∀ i j, cube (Y i j)) {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    (Law.iid (fun _ : Fin m => p)).E
      (fun x => miss (∀ i, |av (fun j => Y i j (x j)) - av (fun j => p.E (Y i j))| ≤ d))
      ≤ dim β * (2*exp (-rate d * m)) :=
  union_bound _ _ fun i => two_tail p (Y i) (hy i) hd hu

end OneRound.Hardness
