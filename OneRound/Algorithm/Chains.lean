import OneRound.Algorithm.Multilinear
import OneRound.Constants

/-! # Chain interpolation and marginal bounds -/

noncomputable section
open Finset
open scoped Classical

namespace OneRound

theorem pivot_box {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 2) : UnitI (pivot z) := by
  unfold pivot
  constructor <;> nlinarith [L_pos,L_hi,hz.1,hz.2]

theorem pivot_strict : StrictMono pivot :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h L_pos) _

theorem pivot_ctr {z : ℝ} (hz : UnitI z) :
    1/3 ≤ pivot z ∧ pivot z ≤ 2/3 := by
  unfold pivot
  constructor <;> nlinarith [L_pos,L_hi,hz.1,hz.2]

theorem pivot_add (z u : ℝ) : pivot (z+u) = pivot z + u*L := by unfold pivot; ring

variable {α : Type} [Fintype α] {f : Set α → ℝ}

def diag (t : ℝ) : α → ℝ := fun _ => t
def P (f : Set α → ℝ) (t : ℝ) := F f (diag t)
def marg (f : Set α → ℝ) (i : α) (t : ℝ) := grad f (diag t) i

omit [Fintype α] in
theorem diag_box {t : ℝ} (ht : UnitI t) : Box (diag (α := α) t) := fun _ => ht

theorem Valid.raise_cost (hf : Valid f) {x y : α → ℝ} (hx : Box x) (hy : Box y)
    {t c : ℝ} (ht : UnitI t) (hxt : diag t ≤ x) (hc : 0 ≤ c) (B : Finset α)
    (hd : ∀ i, y i - x i = if i ∈ B then c else 0) :
    F f y - F f x ≤ c * ∑ i ∈ B, marg f i t := by
  have h : x ≤ y := fun i => sub_nonneg.mp (by rw [hd]; split <;> first | assumption | exact le_rfl)
  apply (hf.support hx hy (.inl h)).trans
  rw [mul_sum, ← univ_inter B, ← sum_ite_mem]
  apply sum_le_sum
  intro i _
  rw [hd]
  by_cases hi : i ∈ B
  · rw [if_pos hi,if_pos hi]
    exact mul_le_mul_of_nonneg_left (hf.grad_anti (diag_box ht) hx hxt i) hc
  · simp [hi]

theorem Valid.raise_gain (hf : Valid f) {x y : α → ℝ} (hx : Box x) (hy : Box y)
    {t c : ℝ} (ht : UnitI t) (hyt : y ≤ diag t) (hc : 0 ≤ c) (B : Finset α)
    (hd : ∀ i, y i - x i = if i ∈ B then c else 0) :
    c * ∑ i ∈ B, marg f i t ≤ F f y - F f x := by
  have h : x ≤ y := fun i => sub_nonneg.mp (by rw [hd]; split <;> first | assumption | exact le_rfl)
  have a := hf.support hy hx (.inr h)
  have b : (∑ i, (x i - y i)*grad f y i) ≤ -(c * ∑ i ∈ B, marg f i t) := by
    rw [mul_sum, ← univ_inter B, ← sum_ite_mem, ← sum_neg_distrib]
    apply sum_le_sum
    intro i _
    rw [← neg_sub,hd]
    by_cases hi : i ∈ B
    · rw [if_pos hi,if_pos hi,neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (hf.grad_anti hy (diag_box ht) hyt i) hc)
    · simp [hi]
  linarith

/-- Interpolate a probability vector that is affine and increasing on an interval. -/
theorem Valid.between (hf : Valid f) {x y z : α → ℝ} (hx : Box x) (hz : Box z) (h : x ≤ z)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c)
    (he : ∀ i, (c-a)*y i = (c-b)*x i + (b-a)*z i) :
    (c-b)*F f x + (b-a)*F f z ≤ (c-a)*F f y := by
  have hp := sub_pos.mpr hac
  have ht : UnitI ((b-a)/(c-a)) :=
    ⟨div_nonneg (sub_nonneg.mpr hab) hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩
  have h1 := hf.chord (u := y) hx hz h ht (by
    intro i
    field_simp
    linarith [he i])
  field_simp at h1
  linarith

def blocks (O : Set α) (x y : ℝ) : α → ℝ := fun i => if i ∈ O then x else y

omit [Fintype α] in
theorem blocks_box (O : Set α) {x y : ℝ} (hx : UnitI x) (hy : UnitI y) :
    Box (blocks O x y) := fun i => by unfold blocks; split <;> assumption

theorem Valid.complete (hf : Valid f) (O : Set α) {t : ℝ} (ht : UnitI t) :
    (1-t)*f O ≤ F f (blocks O 1 t) := by
  have a : UnitI 1 := ⟨zero_le_one,le_rfl⟩
  have b : UnitI 0 := ⟨le_rfl,zero_le_one⟩
  have h := hf.chord (u := blocks O 1 t) (blocks_box O a b) (blocks_box O a a)
    (fun i => by unfold blocks; split <;> norm_num) ht (by
      intro i; unfold blocks; split <;> ring)
  rw [show F f (blocks O 1 0) = f O from F_vertex f O] at h
  linarith [mul_nonneg ht.1 (F_nonneg hf (blocks O 1 1))]

theorem Valid.prefix (hf : Valid f) (O : Set α) {t : ℝ} (ht : UnitI t) :
    t*f O ≤ F f (blocks O t 0) := by
  have a : UnitI 1 := ⟨zero_le_one,le_rfl⟩
  have b : UnitI 0 := ⟨le_rfl,zero_le_one⟩
  have h := hf.chord (u := blocks O t 0) (blocks_box O b b) (blocks_box O a b)
    (fun i => by unfold blocks; split <;> norm_num) ht (by
      intro i; unfold blocks; split <;> ring)
  rw [show F f (blocks O 1 0) = f O from F_vertex f O] at h
  linarith [mul_nonneg (sub_nonneg.mpr ht.2) (F_nonneg hf (blocks O 0 0))]

/-- The state with pending set B at record t and the complementary coordinates at y. -/
def state (O : Set α) (B : Finset α) (t y : ℝ) : α → ℝ :=
  fun i => if i ∈ B then t else if i ∈ O then 1 else y

omit [Fintype α] in
theorem state_box (O : Set α) (B : Finset α) {t y : ℝ} (ht : UnitI t) (hy : UnitI y) :
    Box (state O B t y) := by
  intro i
  unfold state
  split_ifs <;> first | assumption | exact ⟨zero_le_one,le_rfl⟩

theorem Valid.state_interpolate (hf : Valid f) (O : Set α) (B : Finset α)
    {t a b c : ℝ} (ht : UnitI t) (ha : UnitI a) (hc : UnitI c)
    (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c) :
    (c-b)*F f (state O B t a) + (b-a)*F f (state O B t c) ≤ (c-a)*F f (state O B t b) := by
  exact hf.between (state_box O B ht ha) (state_box O B ht hc)
    (fun i => by unfold state; split_ifs <;> linarith) hab hbc hac
    (fun i => by unfold state; split_ifs <;> ring)

end OneRound
