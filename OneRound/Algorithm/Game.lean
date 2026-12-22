import OneRound.Algorithm.Quadrature

/-! # The two-column game

A pure threshold rule suffices at the accuracy of the grid. When we advance a
threshold by one cell only one pivot changes, in both columns. At the first crossing
the two charges are therefore already close.
-/

noncomputable section
open Finset intervalIntegral
namespace OneRound.Grid

/-- The two *charges* (negatives of scores) for a threshold in one direction.
    The argument g of other is the reflected, negated curve. -/
def main (n : ℕ) (g : ℕ → ℝ) (m : ℕ) :=
  step n * ∑ j ∈ Finset.Ico m n, U n g j

def other (n : ℕ) (g : ℕ → ℝ) (m : ℕ) :=
  main n g 0 + step n * ∑ j ∈ range m, extra g (rev n j)

variable {n m j : ℕ} {M K : ℝ} {f : ℝ → ℝ}

theorem Curve.err_nonneg (hf : Curve M K f) (n : ℕ) : 0 ≤ error n M K :=
  mul_nonneg (by linarith [hf.nonneg,hf.lip_nonneg]) (by unfold step; positivity)

theorem Curve.main_int (hf : Curve M K f) (hn : 0 < n) (hm : m ≤ n) :
    main n (samples (2*n) f) m ≤
      (∫ z in atX n m..1, Transport.up f (envelope (2*n) M K f) z) + error n M K := by
  have a := quadrature hn hm le_rfl (hf.upper (even hn)).cu (hf.err_nonneg n)
    (g := U n (samples (2*n) f)) (fun _ hj _ hx => hf.U_near hn hj hx)
  rwa [atX_N hn] at a

theorem Curve.extra_int (hf : Curve M K f) (hn : 0 < n) (hm : m ≤ n) :
    step n * (∑ j ∈ range m, extra (samples (2*n) (Grid.mirror f)) (rev n j)) ≤
      -(∫ z in (1:ℝ)..1+atX n m, f z) + error n M K := by
  have hc : Continuous (fun z => -f (z+1)) := by have := hf.cont; fun_prop
  have a := quadrature hn (Nat.zero_le m) hm hc (hf.err_nonneg n)
    (g := fun j => extra (samples (2*n) (Grid.mirror f)) (rev n j)) (by
      intro j hj x hx
      have h1 := mid_unit hn hj
      have h2 := cell_unit hn hj hx
      have b := hf.lip (x+1) ⟨by linarith [h2.1],by linarith [h2.2]⟩ (mid n j+1)
        ⟨by linarith [h1.1],by linarith [h1.2]⟩
      rw [add_sub_add_right_eq_sub,abs_sub_comm x (mid n j)] at b
      have e := (abs_le.mp b).2.trans (mul_le_mul_of_nonneg_left (near_mid hx) hf.lip_nonneg)
      have hp := pos (even hn)
      simp only [extra,samples,Grid.mirror,pt]
      rw [show atX (2*n) (2*rev n j+1) = 1-mid n j from mid_rev hn hj,
        show 1-(1-mid n j-1) = mid n j+1 by ring]
      unfold error
      linarith [mul_nonneg hf.lip_nonneg hp.le,mul_nonneg hf.nonneg hp.le])
  rw [Nat.Ico_zero_eq_range,atX_zero,integral_neg,integral_comp_add_right,
    zero_add,add_comm (atX n m) 1] at a
  exact a

theorem Curve.weighted (hf : Curve M K f) (hn : 0 < n) (hm : m ≤ n) :
    (1+atX n m)*main n (samples (2*n) f) m +
    (1-atX n m)*other n (samples (2*n) (Grid.mirror f)) m ≤ 4*error n M K := by
  have hu := hf.upper (even hn)
  have hv := hf.mirror.upper (even hn)
  have hd := Transport.Upper.reflect (g := f) hv
  have hc : atX n m ∈ Set.Icc (0:ℝ) 1 := ⟨atX_nonneg _ _,(atX_mono _ hm).trans_eq (atX_N hn)⟩
  have h := Transport.transport hu hd hc
  let v := envelope (2*n) M K (Grid.mirror f)
  have eq : Transport.down f (fun x => -v (1-x)) = (fun x => -Transport.up (Grid.mirror f) v (1-x)) := by
    ext x
    unfold Transport.down Transport.up Grid.mirror
    simp only [sub_sub_cancel]; ring
  rw [eq, integral_neg,integral_comp_sub_left,sub_self,sub_zero] at h
  have a := hf.main_int hn hm
  have b := hf.mirror.main_int hn (Nat.zero_le n)
  rw [atX_zero] at b
  have e := hf.extra_int hn hm
  have ha := mul_le_mul_of_nonneg_left a (by linarith [hc.1] : 0 ≤ 1+atX n m)
  have hb := mul_le_mul_of_nonneg_left (add_le_add b e) (sub_nonneg.mpr hc.2)
  unfold v at h
  unfold other
  linarith only [ha,hb,h,hf.err_nonneg n,mul_nonneg hc.1 (hf.err_nonneg n)]

theorem Curve.U_bound (hf : Curve M K f) (hn : 0 < n) (hj : j < n) :
    U n (samples (2*n) f) j ≤ M := by
  have a := (abs_le.mp (hf.V_bound (even hn) (show 2*j+1 ≤ 2*(2*n) by omega))).2
  have b := (abs_le.mp (hf.bound _ (pt_bounds (even hn)
    (show 2*n+(2*j+1) ≤ 3*(2*n) by omega)))).2
  exact (avg_mono (reserve_unit _) b a).trans_eq (avg_self _ _)

theorem main_drop (hj : j < n) (g : ℕ → ℝ) :
    main n g j = main n g (j+1) + step n * U n g j := by
  unfold main
  rw [sum_eq_sum_Ico_succ_bot hj,mul_add,add_comm]

theorem other_add (n j : ℕ) (g : ℕ → ℝ) :
    other n g (j+1) = other n g j + step n * extra g (rev n j) := by
  unfold other
  rw [sum_range_succ,mul_add,add_assoc]

def tol (n : ℕ) (M K : ℝ) := 2*error n M K + 2*step n*M

theorem Curve.crossing (hf : Curve M K f) (hn : 0 < n)
    (hst : main n (samples (2*n) (Grid.mirror f)) 0 ≤ main n (samples (2*n) f) 0) :
    ∃ m ≤ n, main n (samples (2*n) f) m ≤ tol n M K ∧
      other n (samples (2*n) (Grid.mirror f)) m ≤ tol n M K := by
  let X := samples (2*n) f
  let Y := samples (2*n) (Grid.mirror f)
  have ht := mul_nonneg (pos hn).le hf.nonneg
  have hp : 0 ≤ tol n M K := by unfold tol; linarith [hf.err_nonneg n]
  by_cases he : ∃ m, m ≤ n ∧ main n X m ≤ other n Y m
  · classical
    let m := Nat.find he
    have hm : m ≤ n := (Nat.find_spec he).1
    have hm' : main n X m ≤ other n Y m := (Nat.find_spec he).2
    have hd : other n Y m - main n X m ≤ 2 * step n * M := by
      obtain h|⟨j,h⟩ := show m = 0 ∨ ∃ j, m = j+1 from by cases m with | zero => exact .inl rfl | succ k => exact .inr ⟨k,rfl⟩
      · rw [h]
        simp only [other,sum_range_zero,mul_zero,add_zero]
        change main n Y 0 ≤ main n X 0 at hst
        linarith
      have hj : j < n := by omega
      have hb : other n Y j ≤ main n X j :=
        le_of_not_ge fun p => Nat.find_min he (show j < m by omega) ⟨hj.le,p⟩
      have hu : U n X j ≤ M := hf.U_bound hn hj
      have hv : extra Y (rev n j) ≤ M := (abs_le.mp (hf.mirror.bound _ (pt_bounds (even hn)
        (show 2*rev n j+1 ≤ 3*(2*n) by have := rev_lt hj; omega)))).2
      rw [h,other_add]
      linarith [main_drop hj X,mul_le_mul_of_nonneg_left (add_le_add hu hv) (pos hn).le]
    have hle : other n Y m ≤ tol n M K := by
      have hw : (1+atX n m)*main n X m + (1-atX n m)*other n Y m ≤ 4*error n M K :=
        hf.weighted hn hm
      have ha := mul_le_mul_of_nonneg_left hd (by linarith [atX_nonneg n m] : 0 ≤ 1+atX n m)
      have h1 := (atX_mono n hm).trans_eq (atX_N hn)
      unfold tol
      linarith [mul_le_mul_of_nonneg_right h1 ht]
    exact ⟨m,hm,hm'.trans hle,hle⟩
  · have hz : main n X n = 0 := by simp [main]
    have hl : other n Y n ≤ main n X n := le_of_not_ge fun p => he ⟨n,le_rfl,p⟩
    exact ⟨n,le_rfl,hz.trans_le hp,hl.trans (hz.trans_le hp)⟩

end OneRound.Grid
