import OneRound.Probability

/-! # The quantifiers in the sharp threshold statement -/

noncomputable section
namespace OneRound

theorem Guarantees.weaken {α Q : Type} {A : Algorithm α Q} {r s : ℝ}
    (h : Guarantees A r) (hle : s ≤ r) : Guarantees A s :=
  fun f hf S => (mul_le_mul_of_nonneg_right hle (hf.nonneg S)).trans (h f hf S)

theorem Achievable.approx {r : ℝ} (h : Achievable r) {s : ℝ} (hs : s < r) : Attainable s := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
  let m := k+1
  have hm : 0 < m := Nat.succ_pos _
  have h' : s ≤ r - 1/(m:ℝ) := by unfold m; push_cast; linarith
  obtain ⟨d,hd⟩ := h
  refine ⟨(m+1)*d,?_⟩
  intro n
  obtain ⟨Q,i,A,hq,ha⟩ := hd n m hm
  refine ⟨Q,i,A,hq.trans ?_,ha.weaken h'⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  calc
    n+m+2 ≤ (m+1)*(n+2) := by nlinarith
    _ ≤ (n+2)^m*(n+2) := Nat.mul_le_mul_right _ <| le_trans
      (show m+1 ≤ 2^m from Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) _)
    _ = (n+2)^(m+1) := (pow_succ _ _).symm

theorem dominates {c : ℝ} (hc : 0 < c) (N d : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ((n+2 : ℕ) : ℝ)^d ≤ Real.exp (c*n) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((2:ℝ)^d * (Nat.factorial (d+1) : ℝ) / c^(d+1))
  let n := max N (max 2 k)
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right 2 k) (le_max_right N _)
  have hn : (2:ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left 2 k) (le_max_right N _)
  have h := (div_le_iff₀ (by positivity : 0 < c^(d+1))).mp (hk.le.trans hk')
  refine ⟨n,le_max_left _ _,?_⟩
  push_cast
  calc
    ((n:ℝ)+2)^d ≤ (2*(n:ℝ))^d := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ (c*n)^(d+1) / (Nat.factorial (d+1) : ℝ) := by
      rw [le_div_iff₀ (by positivity),mul_pow,mul_pow,pow_succ (n:ℝ)]
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)^d by positivity)]
    _ ≤ Real.exp (c*n) := Real.pow_div_factorial_le_exp (c*n) (by positivity) _

theorem Hard.upper {r s : ℝ} (h : Hard r) (ha : Attainable s) : s ≤ r := by
  by_contra! hr
  obtain ⟨d,hd⟩ := ha
  obtain ⟨c,hc,N,hN⟩ := h (s-r) (by linarith)
  obtain ⟨n,hn,he⟩ := dominates hc N d
  obtain ⟨Q,i,A,hq,hg⟩ := hd n
  apply hN n hn Q A (le_trans (by exact_mod_cast hq) he)
  rwa [show r + (s-r) = s by ring]

theorem exact_threshold {r : ℝ} (h : Achievable r) (h' : Hard r) :
    IsLUB {s : ℝ | Attainable s} r := by
  refine ⟨fun _ ha => h'.upper ha,?_⟩
  intro b hb
  by_contra! hlt
  obtain ⟨s,hbs,hsr⟩ := exists_between hlt
  exact hbs.not_ge (hb (show s ∈ {s : ℝ | Attainable s} from h.approx hsr))

end OneRound
