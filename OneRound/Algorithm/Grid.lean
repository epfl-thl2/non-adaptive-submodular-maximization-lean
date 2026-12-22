import OneRound.Constants
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The uniform mesh and linear interpolation -/

noncomputable section
open Set Finset Filter
open scoped Topology
namespace OneRound

def avg (q a b : ℝ) := q*a + (1-q)*b

theorem avg_mono {q a b c d : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (h : a ≤ c) (h' : b ≤ d) :
    avg q a b ≤ avg q c d :=
  add_le_add (mul_le_mul_of_nonneg_left h hq.1)
    (mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hq.2))

theorem avg_self (q a : ℝ) : avg q a a = a := by unfold avg; ring

theorem avg_lip {q a b c d r : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (h : |a-c| ≤ r) (h' : |b-d| ≤ r) : |avg q a b - avg q c d| ≤ r := by
  rw [abs_sub_le_iff] at *
  constructor
  · have := avg_mono hq (show a ≤ c+r by linarith [h.1]) (show b ≤ d+r by linarith [h'.1])
    unfold avg at *; linarith
  · have := avg_mono hq (show c ≤ a+r by linarith [h.2]) (show d ≤ b+r by linarith [h'.2])
    unfold avg at *; linarith

namespace Grid
def step (N : ℕ) : ℝ := 1/(N:ℝ)
def atX (N j : ℕ) := (j:ℝ)*step N
def pt (N j : ℕ) := atX N j - 1

variable {N i j : ℕ}

theorem pos (hN : 0 < N) : 0 < step N := by unfold step; positivity

@[simp] theorem atX_zero (N : ℕ) : atX N 0 = 0 := by simp [atX]
theorem atX_add (N i j : ℕ) : atX N (i+j) = atX N i + atX N j := by
  simp [atX,add_mul]
theorem atX_succ (N j : ℕ) : atX N (j+1) = atX N j + step N := by
  simp [atX,add_mul]
theorem atX_N (hN : 0 < N) : atX N N = 1 := by
  have : (N : ℝ) ≠ 0 := by positivity
  simp [atX,step,this]
theorem atX_two (hN : 0 < N) : atX N (2*N) = 2 := by
  rw [two_mul,atX_add,atX_N hN]; norm_num

theorem atX_nonneg (N j : ℕ) : 0 ≤ atX N j := by unfold atX step; positivity
theorem atX_mono (N : ℕ) : Monotone (atX N) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij : (i:ℝ) ≤ j) (by unfold step; positivity)
theorem atX_strict (hN : 0 < N) : StrictMono (atX N) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hij : (i:ℝ) < j) (pos hN)

theorem pt_eq (hN : 0 < N) (j : ℕ) : pt N (N+j) = atX N j := by
  unfold pt; rw [atX_add, atX_N hN]; ring

theorem grid_bound (hN : 0 < N) (hj : j ≤ 2*N) : atX N j ≤ 2 :=
  (atX_mono N hj).trans_eq (atX_two hN)

theorem pt_bounds (hN : 0 < N) (hi : i ≤ 3*N) : pt N i ∈ Set.Icc (-1:ℝ) 2 := by
  have h := atX_mono N hi
  rw [show 3*N = N+2*N by omega, atX_add, atX_N hN,atX_two hN] at h
  unfold pt; constructor <;> linarith [atX_nonneg N i]

theorem locate (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) :
    ∃ j, atX N j ≤ x ∧ x < atX N (j+1) := by
  refine ⟨⌊x/step N⌋₊, ?_, ?_⟩
  · exact (le_div_iff₀ (pos hN)).mp (Nat.floor_le (div_nonneg hx (pos hN).le))
  · unfold atX
    rw [Nat.cast_add,Nat.cast_one]
    exact (div_lt_iff₀ (pos hN)).mp (Nat.lt_floor_add_one _)

def ramp (N j : ℕ) (x : ℝ) := max 0 (min 1 ((x-atX N j)/step N))

def interp (N : ℕ) (V : ℕ → ℝ) (x : ℝ) :=
  V 0 + ∑ i ∈ Finset.range (2*N), ramp N i x * (V (i+1) - V i)

theorem interp_cont (N : ℕ) (V : ℕ → ℝ) : Continuous (interp N V) := by
  unfold interp ramp
  fun_prop

theorem cell (hN : 0 < N) (V : ℕ → ℝ) (hj : j < 2*N) {x : ℝ}
    (hx : x ∈ Set.Icc (atX N j) (atX N (j+1))) :
    interp N V x = V j + (x-atX N j)*((V (j+1)-V j)/step N) := by
  let f (i : ℕ) := ramp N i x * (V (i+1) - V i)
  have h0 (i : ℕ) (hi : i ∈ Finset.range j) : f i = V (i+1) - V i := by
    have e := (atX_mono N (show i+1 ≤ j from mem_range.mp hi)).trans hx.1
    rw [atX_succ] at e
    have a : 1 ≤ (x-atX N i)/step N := (le_div_iff₀ (pos hN)).mpr (by linarith)
    simp [f,ramp,min_eq_left a]
  have h2 (i : ℕ) (hi : i ∈ Finset.Ico (j+1) (2*N)) : f i = 0 := by
    have e := hx.2.trans (atX_mono N (Finset.mem_Ico.mp hi).1)
    have a : (x-atX N i)/step N ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr e) (pos hN).le
    unfold f ramp
    rw [max_eq_left ((min_le_right _ _).trans a),zero_mul]
  have h1 : f j = (x-atX N j)/step N * (V (j+1)-V j) := by
    have a : (x-atX N j)/step N ≤ 1 := (div_le_iff₀ (pos hN)).mpr
      (by linarith [hx.2,atX_succ N j])
    simp only [f,ramp,min_eq_right a,
      max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) (pos hN).le)]
  change V 0 + ∑ i ∈ Finset.range (2*N), f i = _
  rw [← sum_range_add_sum_Ico f hj, sum_eq_zero h2, sum_range_succ,
    sum_congr rfl h0, sum_range_sub V, h1]
  ring

theorem node (hN : 0 < N) (V : ℕ → ℝ) (hj : j ≤ 2*N) :
    interp N V (atX N j) = V j := by
  rcases hj.lt_or_eq with h|h
  · rw [cell hN V h ⟨le_rfl,atX_mono N (Nat.le_succ _)⟩]; ring
  subst j
  unfold interp
  have a (i : ℕ) (hi : i ∈ Finset.range (2*N)) : ramp N i (atX N (2*N)) = 1 := by
    have e := atX_mono N (show i+1 ≤ 2*N from mem_range.mp hi)
    rw [atX_succ] at e
    have b : 1 ≤ (atX N (2*N)-atX N i)/step N := (le_div_iff₀ (pos hN)).mpr (by linarith)
    simp [ramp,min_eq_left b]
  rw [sum_congr rfl (g := fun i => V (i+1) - V i) (fun i hi => by rw [a i hi,one_mul]),
    sum_range_sub V]
  ring

theorem slope_cell (hN : 0 < N) (V : ℕ → ℝ) (hj : j < 2*N) {x : ℝ}
    (hx : x ∈ Set.Ioo (atX N j) (atX N (j+1))) :
    HasDerivAt (interp N V) ((V (j+1)-V j)/step N) x := by
  let p := (V (j+1)-V j)/step N
  have h : HasDerivAt (fun t => V j + (t-atX N j)*p) p x := by
    simpa using (((hasDerivAt_id' x).sub_const (atX N j)).mul_const p).const_add (V j)
  exact h.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hx).mono
    fun _ hy => cell hN V hj (Ioo_subset_Icc_self hy))

end Grid
end OneRound
