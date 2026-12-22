import OneRound.Algorithm.OneSide
import OneRound.Algorithm.Rule

/-! # The two directions, with a single shared pivot -/

noncomputable section
open Finset
open scoped Classical
namespace OneRound
open Grid

variable {α : Type} [Fintype α] {f : Set α → ℝ} {n j : ℕ}

theorem curve_dual (f : Set α → ℝ) (i : α) : curve (dual f) i = mirror (curve f i) := by
  ext z
  have h : max (-1) (min 2 (1-z)) = 1-max (-1) (min 2 z) := by
    simp only [max_def,min_def]; split_ifs <;> linarith
  have hz : max (-1) (min 2 z) ∈ Set.Icc (-1:ℝ) 2 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  unfold mirror curve marg
  rw [h,pivot_flip]
  exact grad_compl f (diag_box (pivot_box hz)) i

theorem extra_dual (f : Set α → ℝ) (i : α) (hn : 0 < n) (hj : j < n) :
    extra (samples (2*n) (curve (dual f) i)) (rev n j) =
      -marg f i (pivot (mid n j)+L) := by
  have a := mid_unit hn hj
  rw [curve_dual]
  change -curve f i (1 - (mid n (rev n j)-1)) = _
  rw [mid_rev hn hj,show 1-(1-mid n j-1) = mid n j+1 by ring,curve_at
    (show mid n j+1 ∈ Set.Icc (-1:ℝ) 2 from ⟨by linarith [a.1],by linarith [a.2]⟩),
    pivot_add,one_mul]

def flipRule (b : α → Rule n) := fun i => swap (b i)
def liftUp (b : α → Rule n) (j : ℕ) : α → ℝ :=
  fun i => if raiseAt (b i) j then pivot (mid n j)+L else pivot (mid n j)
def lower (b : α → Rule n) (j : ℕ) : α → ℝ :=
  fun i => 1-liftUp (flipRule b) (rev n j) i
def vector (b : α → Rule n) (j : ℕ) : α → ℝ :=
  fun i => if raiseAt (b i) j then pivot (mid n j)+L else lower b j i

omit [Fintype α] in
theorem lift_box (b : α → Rule n) (hn : 0 < n) (hj : j < n) :
    Box (liftUp b j) := by
  obtain ⟨_,_,_,ht,hu⟩ := ctr_limits (mid_unit hn hj)
  intro i; unfold liftUp; split <;> assumption

omit [Fintype α] in
theorem lower_box (b : α → Rule n) (hn : 0 < n) (hj : j < n) :
    Box (lower b j) := by
  intro i
  have a := lift_box (flipRule b) hn (rev_lt hj) i
  exact ⟨sub_nonneg.mpr a.2,sub_le_self _ a.1⟩

omit [Fintype α] in
theorem vector_box (b : α → Rule n) (hn : 0 < n) (hj : j < n) :
    Box (vector b j) := by
  intro i
  unfold vector
  split
  · exact (ctr_limits (mid_unit hn hj)).2.2.2.2
  · exact lower_box b hn hj i

theorem Valid.combine (hf : Valid f) (b : α → Rule n) (hn : 0 < n) (hj : j < n) :
    F f (liftUp b j) + F (dual f) (liftUp (flipRule b) (rev n j)) ≤
      F f (vector b j) + P f (pivot (mid n j)) := by
  have ht := (ctr_limits (mid_unit hn hj)).2.2.2.1
  have e (i : α) : lower b j i =
      if raiseAt (swap (b i)) (rev n j) then pivot (mid n j)-L else pivot (mid n j) := by
    unfold lower liftUp flipRule
    rw [mid_rev hn hj,pivot_flip]
    split <;> ring
  have a : lower b j ≤ vector b j := by
    intro i; unfold vector; rw [e]; split_ifs <;> linarith [L_pos]
  have c : lower b j ≤ diag (pivot (mid n j)) := by
    intro i; rw [e]; unfold diag; split <;> linarith [L_pos]
  have eq (i : α) : liftUp b j i = vector b j i + (diag (pivot (mid n j)) i - lower b j i) := by
    unfold liftUp vector diag
    by_cases h : raiseAt (b i) j
    · have h' := fun h' => disjoint (b i) j (rev n j) ⟨h,h'⟩
      rw [if_pos h,if_pos h,e,if_neg h']; ring
    rw [if_neg h,if_neg h]; ring
  have h := hf.cross (lower_box b hn hj) (vector_box b hn hj) (diag_box ht) (lift_box b hn hj) a c eq
  have h' : F (dual f) (liftUp (flipRule b) (rev n j)) = F f (lower b j) :=
    F_compl f (lift_box _ hn (rev_lt hj))
  rw [h']; unfold P
  linarith

def half (f : Set α → ℝ) (O : Set α) (b : α → Rule n) (j : ℕ) (i : α) :=
  if i ∈ O then (if raiseAt (b i) j then 0 else U n (samples (2*n) (curve f i)) j)
  else (if raiseAt (b i) j then -marg f i (pivot (mid n j)+L) else 0)

theorem Valid.half_bound (hf : Valid f) (O : Set α) (b : α → Rule n)
    (hn : 0 < n) (hj : j < n) {q : ℝ} (hT : TailAt f (mid n j) q) :
    let z := mid n j
    L*f O + base f z + weight z*q ≤ F f (liftUp b j) + L*∑ i, half f O b j i := by
  intro z
  let t := pivot z
  obtain ⟨_,_,_,ht,hu⟩ := ctr_limits (mid_unit hn hj)
  let B := univ.filter fun i => i ∈ O ∧ ¬raiseAt (b i) j
  let A := univ.filter fun i => i ∉ O ∧ raiseAt (b i) j
  have hb : ∀ i ∈ B, i ∈ O := fun _ hi => (mem_filter.mp hi).2.1
  have h1 := hf.reserve_move O (even hn) (show 2*j+1 ≤ 2*n by omega) B hb hT
  have h2 := hf.raise_gain (some_box O B ht hu) (lift_box b hn hj) hu
    (fun i => by unfold liftUp diag; split <;> linarith [L_pos]) L_pos.le A (by
      intro i
      by_cases hi : i ∈ O <;> by_cases hr : raiseAt (b i) j <;>
        simp [someUp,liftUp,A,B,hi,hr])
  have hsum : (∑ i, half f O b j i) =
      (∑ i ∈ B, charge (2*n) (samples (2*n) (curve f i)) (2*j+1)) -
        ∑ i ∈ A, marg f i (pivot (mid n j)+L) := by
    unfold A B
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ O <;> by_cases hr : raiseAt (b i) j <;> simp [half,U,hi,hr]
  rw [hsum]
  dsimp only [z,mid] at *
  linarith only [h1,h2]

def localBill (f : Set α → ℝ) (O : Set α) (b : α → Rule n) (j : ℕ) (i : α) :=
  if i ∈ O then debit (samples (2*n) (curve f i)) (b i) j
  else debit (samples (2*n) (curve (dual f) i)) (swap (b i)) (rev n j)

theorem half_pair (f : Set α → ℝ) (O : Set α) (b : α → Rule n) (i : α)
    (hn : 0 < n) (hj : j < n) :
    half f O b j i + half (dual f) Oᶜ (flipRule b) (rev n j) i = localBill f O b j i := by
  have a := extra_dual f i hn hj
  have a' := extra_dual (dual f) i hn (rev_lt hj)
  have h : dual (dual f) = f := by ext; simp [dual]
  rw [h,rev_rev hj] at a'
  unfold half localBill debit flipRule
  by_cases hi : i ∈ O <;> simp only [Set.mem_compl_iff, hi,not_true,not_false_eq_true,
    if_true,if_false,swap_swap,rev_rev hj,a,a']; ring

/-- Master comparison, before averaging. The comparison set is arbitrary. -/
theorem Valid.master (hf : Valid f) (O : Set α) (b : α → Rule n)
    (hn : 0 < n) (hj : j < n) {q r : ℝ}
    (hq : TailAt f (mid n j) q) (hr : TailAt (dual f) (mid n (rev n j)) r) :
    ratio*f O + (weight (mid n j)*q + weight (mid n (rev n j))*r) ≤
      F f (vector b j) + L*∑ i, localBill f O b j i := by
  have h1 := hf.half_bound O b hn hj hq
  have hd : Valid (dual f) := hf.compl
  have h2 := hd.half_bound Oᶜ (flipRule b) hn (rev_lt hj) hr
  have h3 := hf.combine b hn hj
  have h4 := base_pair (mid_unit hn hj) f
  rw [← mid_rev hn hj] at h4
  have he : dual f Oᶜ = f O := by simp [dual]
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => half_pair f O b i hn hj)
  rw [sum_add_distrib] at hs
  rw [← hs,show ratio = 2*L by rfl]
  dsimp only at h1 h2
  rw [he] at h2
  linarith

end OneRound
