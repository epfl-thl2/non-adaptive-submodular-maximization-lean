import OneRound.Hardness.Orientation

noncomputable section
namespace OneRound.Hardness.Labels
variable {n : ℕ} [NeZero n]

theorem oriented (x : T n → ℝ) (hc : cube x) :
    0 ≤ 1 + L*av (fun i => sigma i*x i) - pair mate x x := by
  have h (i : T n) : 0 ≤ 1 + L/2*(sigma i*x i - sigma i*x (mate i)) - x (mate i)*x i := by
    have hσ : |L/2*sigma i| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (by linarith [L_pos] : 0 ≤ L/2)]
      linarith [mul_le_mul_of_nonneg_left (sigma_bound i) L_pos.le,L_hi]
    obtain ⟨a,b⟩ := abs_le.mp (hc i)
    obtain ⟨c,d⟩ := abs_le.mp (hc (mate i))
    have l := (abs_le.mp hσ).1
    have r := (abs_le.mp hσ).2
    have e1 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1+L/2*sigma i)
      (by linarith : 0 ≤ 1+x i)) (sub_nonneg.mpr d)
    have e2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr r)
      (sub_nonneg.mpr b)) (by linarith : 0 ≤ 1+x (mate i))
    linarith
  have a := (Law.uniform (T n)).nonneg h
  have e := perm_inv inv (fun i => sigma i * x i)
  unfold av at e
  simp only [sigma_flip,neg_mul,Law.neg] at e
  rw [Law.sub,Law.add,Law.const,Law.scale,Law.sub] at a
  unfold pair av
  linarith only [a,congrArg (L*·) e]

theorem feasible (x : T n → ℝ) (hc : cube x) (hx : respects fine x) :
    -56/(n:ℝ) ≤ raw mate bias x := by
  have a : av (fun i : T n => (lin i-label i-2/n)*x i) = 0 := by
    rw [triple]
    simp_rw [show ∀ r u, av (fun v => (lin (r,u,v)-label (r,u,v)-2/(n:ℝ))*x (r,u,v)) = 0
      from fun r u => zero_row r u x hx]
    simp only [av,Law.const]
  have b := residual_lower x hc hx
  have c := oriented x hc
  have d : av x ≤ 1 := (abs_le.mp (Law.abs_le (Law.uniform _) hc)).2
  have e : pair id bias x = L*av (fun i => label i * x i) := by
    simp only [pair,id_eq,bias,mul_assoc,av,Law.scale]
  unfold residual at b
  unfold av at a b
  simp only [sub_mul,Law.sub,Law.scale] at a b
  have z : -56/(n:ℝ) ≤ av (fun i => label i*x i) - av (fun i => sigma i*x i) := by
    unfold av at *
    have h := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 2/(n:ℝ))
    simp only [div_eq_mul_inv] at a b h ⊢
    linarith
  unfold raw
  rw [e]
  linarith only [c,mul_le_mul_of_nonneg_left z L_pos.le,
    mul_le_mul_of_nonpos_right (by linarith [L_hi] : L ≤ 1) (by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity) : -56/(n:ℝ) ≤ 0)]

theorem gadgets {δ : ℝ} (hd : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι), Nonempty (Instance ι δ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (56/δ)
  have hp : 0 < (n:ℝ) := lt_trans (by positivity) hn
  letI : NeZero n := ⟨(show 0 < n by exact_mod_cast hp).ne'⟩
  have h : 56/(n:ℝ) ≤ δ := (div_le_iff₀ hp).mpr (by linarith [(div_lt_iff₀ hd).mp hn])
  refine ⟨T n,inferInstance,inferInstance,⟨⟨mate,inv,bias,small,flag,?_,?_,?_⟩⟩⟩
  · exact fun x hc hx => le_trans (by rw [neg_div]; exact neg_le_neg h) (feasible x hc hx)
  · exact fun x _ hx => visible x hx
  · exact le_trans (sub_le_sub le_rfl ((div_le_div_of_nonneg_right (by norm_num : (3:ℝ) ≤ 56)
      hp.le).trans h)) hidden

end OneRound.Hardness.Labels
