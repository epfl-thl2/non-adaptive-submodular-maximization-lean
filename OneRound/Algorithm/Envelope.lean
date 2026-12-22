import OneRound.Algorithm.Recursion
import OneRound.Transport.Balance

/-! # From a finite recursion to a differential certificate

All approximation errors are explicit. The downward shift by (K + 20 M)/N is made
only in the analysis. It absorbs rounding of a lower threshold, record costs and
interpolation between adjacent steps.
-/

noncomputable section
open Set
open scoped Classical
namespace OneRound.Grid
variable {N i j : ℕ} {f : ℝ → ℝ} {M K : ℝ}

def loss (N : ℕ) (M K : ℝ) := (K+20*M)*step N
def envelope (N : ℕ) (M K : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  interp N (V N f) x - loss N M K

theorem chord_algebra {x y δ a b r t : ℝ} (hd : 0 < δ) (hy : y ≤ x) (hx : x < h)
    (hc : a ≤ avg (δ/(x+δ-y)) t (avg (δ/(h-x)) r b)) :
    a-t ≤ (x-y)*((b-a)/δ+(r-b)/(h-x)) := by
  have h0 : 0 < x+δ-y := by linarith
  have h1 : 0 < h-x := by linarith
  unfold avg at hc
  field_simp at hc ⊢
  linarith

theorem local_chord (hN : 0 < N) (hj : j < 2*N) (hi : i ≤ N+j) (f : ℝ → ℝ) :
    V N f j - f (pt N i) ≤ (atX N j-pt N i)*
      ((V N f (j+1)-V N f j)/step N + (f (atX N j)-V N f (j+1))/(h-atX N j)) := by
  apply chord_algebra (pos hN) (pt_le hN hi) (by linarith [grid_bound hN hj.le,h_lo])
  simpa only [V,cost,hit,next,record,samples,pt_eq hN,atX_succ] using val_le hj (samples N f) hi

theorem Curve.cell_bound (hf : Curve M K f) (hN : 0 < N) (hj : j < 2*N) {x : ℝ}
    (hx : x ∈ Icc (atX N j) (atX N (j+1))) :
    interp N (V N f) x ∈ Icc (V N f (j+1)) (V N f j) := by
  rw [cell hN _ hj hx]
  have ha := (hf.V_drop hN hj).1
  have hb : (V N f (j+1)-V N f j)/step N ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (pos hN).le
  have hc : x-atX N j ≤ step N := by linarith [hx.2,atX_succ N j]
  have hd := mul_le_mul_of_nonpos_right hc hb
  rw [mul_div_cancel₀ _ (pos hN).ne'] at hd
  exact ⟨by linarith, by linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) hb]⟩

theorem Curve.shift (hf : Curve M K f) (hN : 0 < N) (hj : j < 2*N) {x : ℝ}
    (hx : x ∈ Icc (atX N j) (atX N (j+1))) :
    envelope N M K f x ≤ V N f j - (K+20*M)*step N ∧
    f (atX N j)-V N f (j+1) ≤ f x - envelope N M K f x := by
  have a := (hf.cell_bound hN hj hx).2
  have b := (hf.V_drop hN hj).2
  have hxx : x ∈ Icc (-1:ℝ) 2 := ⟨(x_range hN hj.le).1.trans hx.1,
    hx.2.trans (grid_bound hN hj)⟩
  have e := (abs_le.mp (hf.lip _ (x_range hN hj.le) _ hxx)).2
  rw [abs_of_nonpos (sub_nonpos.mpr hx.1)] at e
  have hle := mul_le_mul_of_nonneg_left
    (show -(atX N j-x) ≤ step N by linarith [hx.2,atX_succ N j]) hf.lip_nonneg
  unfold envelope loss
  exact ⟨sub_le_sub a le_rfl, by linarith [mul_nonneg hf.nonneg (pos hN).le]⟩

theorem Curve.slopes (hf : Curve M K f) (hN : 0 < N) (hj : j < 2*N) {x : ℝ}
    (hx : x ∈ Icc (atX N j) (atX N (j+1))) :
    let p := (V N f (j+1)-V N f j)/step N
    let q := (f (atX N j)-V N f (j+1))/(h-atX N j)
    0 ≤ q ∧ |p+q| ≤ 6*M ∧ q ≤ (f x - envelope N M K f x)/(h-x) := by
  intro p q
  have hh : 0.5 ≤ h-atX N j := by linarith [h_lo,grid_bound hN hj.le]
  have hh' : 0 < h-x := by linarith [h_lo,hx.2,grid_bound hN hj]
  have he := sub_pos.mpr (show atX N j < h by linarith)
  have hd := (hf.V_drop hN hj)
  have hu := (abs_le.mp (hf.bound _ (x_range hN hj.le))).2
  have hb := (abs_le.mp (hf.V_bound hN hj)).1
  have hm := hf.nonneg
  have hle : 0 ≤ f (atX N j) - V N f (j+1) := by linarith [V_le hN hj.le f,hd.1]
  have hq : 0 ≤ q := div_nonneg hle he.le
  have hq' : q ≤ 4*M := (div_le_iff₀ he).mpr (by nlinarith)
  have hp : -6*M ≤ p := (le_div_iff₀ (pos hN)).mpr (by linarith [hd.2])
  have hp' : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hd.1]) (pos hN).le
  refine ⟨hq, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  exact (div_le_div_of_nonneg_left hle hh' (sub_le_sub_left hx.1 _)).trans
    (div_le_div_of_nonneg_right (hf.shift hN hj hx).2 hh'.le)

theorem Curve.at_cell (hf : Curve M K f) (hN : 0 < N) (hj : j < 2*N) {x : ℝ}
    (hx : x ∈ Icc (atX N j) (atX N (j+1))) (hopen : x < atX N (j+1)) {y : ℝ} (hy : y ∈ Icc (-0.5 : ℝ) x) :
    envelope N M K f x - f y ≤ (x-y)*((V N f (j+1)-V N f j)/step N +
      (f x-envelope N M K f x)/(h-x)) := by
  obtain ⟨i,hi,hi'⟩ := locate hN (show 0 ≤ y+1 by linarith [hy.1])
  have hi0 : pt N i ≤ y := by unfold pt; linarith
  have hi1 : y < pt N i + step N := by rw [atX_succ] at hi'; unfold pt; linarith
  have hi2 : i ≤ N+j := by
    by_contra! e
    have a := atX_mono N (show N+(j+1) ≤ i by omega)
    rw [atX_add, atX_N hN] at a
    linarith [hy.2]
  have hx' := grid_bound hN hj
  have hyy : y ∈ Icc (-1:ℝ) 2 := ⟨by linarith [hy.1],by linarith [hy.2,hx.2]⟩
  have hly := (abs_le.mp (hf.lip _ (pt_bounds hN (show i ≤ 3*N by omega)) _ hyy)).2
  rw [abs_of_nonpos (sub_nonpos.mpr hi0)] at hly
  have hly' := mul_le_mul_of_nonneg_left (show -(pt N i-y) ≤ step N by linarith) hf.lip_nonneg
  let p := (V N f (j+1)-V N f j)/step N
  let q := (f (atX N j)-V N f (j+1))/(h-atX N j)
  obtain ⟨_,hb,hq⟩ := hf.slopes hN hj hx
  have hb' : |(atX N j - pt N i) - (x-y)| ≤ step N := by
    rw [abs_le]; constructor <;> linarith [hx.1,hx.2,atX_succ N j]
  have hs : ((atX N j - pt N i) - (x-y))*(p+q) ≤ step N*(6*M) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hb' hb (abs_nonneg _) (pos hN).le)
  have he := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hy.2)
  have hd := (hf.shift hN hj hx).1
  unfold p q at hs
  linarith only [local_chord hN hj hi2 f,he,hs,hd,hly,hly',mul_nonneg hf.nonneg (pos hN).le]

theorem Curve.upper (hf : Curve M K f) (hN : 0 < N) :
    Transport.Upper f (envelope N M K f) where
  cg := hf.cont
  cv := (interp_cont _ _).sub continuous_const
  le x hx := by
    rcases hx.2.lt_or_eq with h|h
    · obtain ⟨j,hj,hj'⟩ := locate hN hx.1
      have h2 := (atX_strict hN).lt_iff_lt.mp (hj.trans_lt (h.trans_eq (atX_two hN).symm))
      have a := (hf.shift hN h2 ⟨hj,hj'.le⟩).2
      have b := V_le hN h2.le f
      linarith [(hf.V_drop hN h2).1]
    rw [h,← atX_two hN,envelope,node hN _ le_rfl]
    exact (sub_le_self _ (mul_nonneg (by linarith [hf.nonneg,hf.lip_nonneg] : 0 ≤ K+20*M)
      (pos hN).le)).trans (V_le hN le_rfl f)
  slope := by
    refine ⟨(Finset.range (2*N)).image (atX N), ?_⟩
    intro x hx hbad
    obtain ⟨j,hj,hj'⟩ := locate hN hx.1.le
    have h2 := (atX_strict hN).lt_iff_lt.mp (hj.trans_lt (hx.2.trans_eq (atX_two hN).symm))
    have h3 : atX N j < x := hj.lt_of_ne fun he =>
      hbad (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr h2,he⟩)
    exact ⟨_, (slope_cell hN (V N f) h2 ⟨h3,hj'⟩).sub_const _, fun _ hy =>
      hf.at_cell hN h2 ⟨hj,hj'.le⟩ hj' hy⟩

end OneRound.Grid
