import OneRound.Algorithm.Grid

/-! # The finite Bellman recursion

At a record x choose a lower threshold y, then mix the cost at y and the continuation
at the next record in proportions that preserve the mean position. At a new record
the increment is charged at the old grid point. Only the scalar value at the next
record is needed.
-/

noncomputable section
open Finset
namespace OneRound.Grid

def hit (N j i : ℕ) := step N / (atX N (j+1) - pt N i)
def record (N j : ℕ) := step N / (h-atX N j)
def next (N j : ℕ) (g : ℕ → ℝ) (v : ℝ) := avg (record N j) (g (N+j)) v
def cost (N j : ℕ) (g : ℕ → ℝ) (v : ℝ) (i : ℕ) :=
  avg (hit N j i) (g i) (next N j g v)
def bellman (N j : ℕ) (g : ℕ → ℝ) (v : ℝ) :=
  (range (N+j+1)).inf' nonempty_range_add_one (cost N j g v)

/-- Fill a table in descending order. -/
def table (N : ℕ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g (3*N)
  | a+1 => bellman N (2*N-(a+1)) g (table N g a)

def val (N : ℕ) (g : ℕ → ℝ) (j : ℕ) := table N g (2*N-j)

variable {N j i : ℕ} {g G : ℕ → ℝ}

theorem val_top (N : ℕ) (g : ℕ → ℝ) : val N g (2*N) = g (3*N) := by
  simp [val,table]

theorem val_step (hj : j < 2*N) (g : ℕ → ℝ) :
    val N g j = bellman N j g (val N g (j+1)) := by
  unfold val
  rw [show 2*N-j = 2*N-(j+1)+1 by omega, table,show 2*N-(2*N-(j+1)+1) = j by omega]

theorem val_le (hj : j < 2*N) (g : ℕ → ℝ) (hi : i ≤ N+j) :
    val N g j ≤ cost N j g (val N g (j+1)) i := by
  rw [val_step hj]
  exact inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le hi))

theorem val_eq (hj : j < 2*N) (g : ℕ → ℝ) :
    ∃ i, i ≤ N+j ∧ val N g j = cost N j g (val N g (j+1)) i := by
  obtain ⟨i,hi,hc⟩ := exists_mem_eq_inf' (s := range (N+j+1)) nonempty_range_add_one
    (cost N j g (val N g (j+1)))
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),(val_step hj g).trans hc⟩

theorem pt_le (hN : 0 < N) (hi : i ≤ N+j) : pt N i ≤ atX N j := by
  rw [← pt_eq hN j]
  exact sub_le_sub (atX_mono N hi) le_rfl

theorem hit_range (hN : 0 < N) (hi : i ≤ N+j) : hit N j i ∈ Set.Icc (0:ℝ) 1 := by
  have ht := pt_le hN hi
  have hm := pos hN
  unfold hit
  rw [atX_succ]
  have hh : 0 < atX N j + step N - pt N i := by linarith
  exact ⟨div_nonneg hm.le hh.le,(div_le_iff₀ hh).mpr (by linarith)⟩

theorem record_range (hN : 0 < N) (hj : j < 2*N) :
    record N j ∈ Set.Icc (0:ℝ) 1 := by
  have ha := grid_bound hN (show j+1 ≤ 2*N from hj)
  rw [atX_succ] at ha
  have hh : 0 < h-atX N j := by linarith [h_lo,pos hN]
  exact ⟨div_nonneg (pos hN).le hh.le,(div_le_iff₀ hh).mpr (by linarith [h_lo])⟩

theorem immediate (hN : 0 < N) (hj : j ≤ 2*N) (g : ℕ → ℝ) : val N g j ≤ g (N+j) := by
  rcases hj.lt_or_eq with h|h
  · have a := val_le h g (le_refl (N+j))
    simpa [cost,avg,hit,pt_eq hN,atX_succ,(pos hN).ne'] using a
  subst j
  rw [val_top,show N+2*N = 3*N by omega]

theorem val_lip (hN : 0 < N) (hj : j ≤ 2*N) {e : ℝ}
    (he : ∀ i, i ≤ 3*N → |g i - G i| ≤ e) : |val N g j - val N G j| ≤ e := by
  induction hj using Nat.decreasingInduction with
  | self => rw [val_top,val_top]; exact he _ le_rfl
  | of_succ j hj ih =>
    have hu (i : ℕ) (hi : i ≤ N+j) :
        |cost N j g (val N g (j+1)) i - cost N j G (val N G (j+1)) i| ≤ e :=
      avg_lip (hit_range hN hi) (he _ (by omega)) (avg_lip (record_range hN hj) (he _ (by omega)) ih)
    obtain ⟨i,hi,hei⟩ := val_eq hj g
    obtain ⟨l,hl,hel⟩ := val_eq hj G
    rw [abs_sub_le_iff]
    exact ⟨by linarith [(abs_sub_le_iff.mp (hu l hl)).1, val_le hj g hl],
      by linarith [(abs_sub_le_iff.mp (hu i hi)).2, val_le hj G hi]⟩

def samples (N : ℕ) (f : ℝ → ℝ) := fun i => f (pt N i)
def V (N : ℕ) (f : ℝ → ℝ) := val N (samples N f)

/-- Only shape information on the part of the line covered by the grid is required. -/
structure Curve (M K : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ M
  lip_nonneg : 0 ≤ K
  cont : Continuous f
  bound : ∀ x ∈ Set.Icc (-1:ℝ) 2, |f x| ≤ M
  anti : AntitoneOn f (Set.Icc (-1:ℝ) 2)
  lip : ∀ x ∈ Set.Icc (-1:ℝ) 2, ∀ y ∈ Set.Icc (-1:ℝ) 2, |f x - f y| ≤ K * |x-y|

variable {M K : ℝ} {f : ℝ → ℝ}

theorem x_range (hN : 0 < N) (hj : j ≤ 2*N) : atX N j ∈ Set.Icc (-1:ℝ) 2 :=
  ⟨by linarith [atX_nonneg N j],grid_bound hN hj⟩

theorem V_le (hN : 0 < N) (hj : j ≤ 2*N) (f : ℝ → ℝ) : V N f j ≤ f (atX N j) := by
  simpa only [samples,pt_eq hN] using immediate hN hj (samples N f)

theorem Curve.V_bound (hf : Curve M K f) (hN : 0 < N) (hj : j ≤ 2*N) :
    |V N f j| ≤ M := by
  induction hj using Nat.decreasingInduction with
  | self =>
    unfold V
    rw [val_top]
    exact hf.bound _ (pt_bounds hN le_rfl)
  | of_succ j hj ih =>
    obtain ⟨i,hi,hei⟩ := val_eq hj (samples N f)
    have hu := hf.bound _ (pt_bounds hN (show i ≤ 3*N by omega))
    have hv := hf.bound _ (pt_bounds hN (show N+j ≤ 3*N by omega))
    have a := avg_lip (record_range hN hj) (c := 0) (d := 0)
      (by simpa using hv : |f (pt N (N+j))-0| ≤ M) (by simpa using ih : |V N f (j+1)-0| ≤ M)
    have b := avg_lip (hit_range hN hi) (c := 0) (by simpa using hu : |f (pt N i)-0| ≤ M) a
    rw [avg_self,avg_self,sub_zero] at b
    unfold V
    rw [hei]
    exact b

theorem Curve.V_drop (hf : Curve M K f) (hN : 0 < N) (hj : j < 2*N) :
    V N f j - V N f (j+1) ∈ Set.Icc 0 (6*M*step N) := by
  have hn := pos hN
  have hm := hf.nonneg
  have hj' : j+1 ≤ 2*N := hj
  have hrec := record_range hN hj
  have hle : V N f (j+1) ≤ f (atX N j) :=
    (V_le hN hj' _).trans (hf.anti (x_range hN hj.le) (x_range hN hj') (atX_mono N (Nat.le_succ _)))
  have hc : next N j (samples N f) (V N f (j+1)) =
      avg (record N j) (f (atX N j)) (V N f (j+1)) := by simp only [next,samples,pt_eq hN]
  have hb := (abs_le.mp (hf.V_bound hN hj')).1
  constructor
  · obtain ⟨i,hi,hei⟩ := val_eq hj (samples N f)
    have hmi : V N f (j+1) ≤ f (pt N i) := hle.trans
      (hf.anti (pt_bounds hN (by omega)) (x_range hN hj.le) (pt_le hN hi))
    have a := avg_mono hrec hle (le_refl (V N f (j+1)))
    rw [avg_self,← hc] at a
    have b := avg_mono (hit_range hN hi) hmi a
    rw [avg_self] at b
    exact sub_nonneg.mpr (b.trans_eq hei.symm)
  · have hu := (abs_le.mp (hf.bound _ (x_range hN hj.le))).2
    have ht : hit N j 0 ≤ step N := by
      have h : 1 ≤ atX N (j+1) - pt N 0 := by
        simp only [pt,atX_zero]; linarith [atX_nonneg N (j+1)]
      exact (div_le_iff₀ (by linarith : 0 < atX N (j+1) - pt N 0)).mpr (by nlinarith)
    have hr : record N j ≤ 2*step N := by
      have hh : 0.5 ≤ h-atX N j := by linarith [h_lo,grid_bound hN hj.le]
      exact (div_le_iff₀ (by linarith : 0 < h-atX N j)).mpr (by nlinarith)
    have hnext : next N j (samples N f) (V N f (j+1)) ≤ V N f (j+1) + 4*M*step N := by
      rw [hc]
      unfold avg
      linarith [mul_le_mul_of_nonneg_left (by linarith : f (atX N j) - V N f (j+1) ≤ 2*M) hrec.1,
        mul_le_mul_of_nonneg_right hr hm]
    have hhit := hit_range hN (Nat.zero_le (N+j))
    have h0 : samples N f 0 ≤ M := (abs_le.mp (hf.bound _ (pt_bounds hN (Nat.zero_le _)))).2
    have hbound := avg_mono hhit h0 hnext
    have hcost : V N f j ≤ avg (hit N j 0) (samples N f 0) (next N j (samples N f) (V N f (j+1))) :=
      val_le hj _ (Nat.zero_le _)
    have ht' := hcost.trans hbound
    unfold avg at ht'
    linarith only [ht',mul_le_mul_of_nonneg_left hb hhit.1, mul_le_mul_of_nonneg_right ht hm,
      mul_nonneg (mul_nonneg hhit.1 hm) hn.le]

end OneRound.Grid
