import OneRound.Algorithm.Diagonal
import OneRound.Algorithm.Joint

/-! # Reserving immediate stops and bounding one direction of motion -/

noncomputable section
open Finset
open scoped Classical
namespace OneRound
open Grid
variable {α : Type} [Fintype α] {f : Set α → ℝ}

theorem Valid.improve (hf : Valid f) (O : Set α) {t s u : ℝ}
    (ht : UnitI t) (hu : UnitI u) (hp : 0 < s) (hs : s < 1) (hts : t ≤ s) (hsu : s ≤ u) :
    (u-t)*f O + t*(1-u)*Q f s ≤ F f (blocks O u t) := by
  have hs' : UnitI s := ⟨hp.le,hs.le⟩
  have h1 : UnitI 1 := ⟨zero_le_one,le_rfl⟩
  have h0 : UnitI 0 := ⟨le_rfl,zero_le_one⟩
  have a := hf.between (y := blocks O u s) (diag_box hs') (blocks_box O h1 hs')
    (fun i => by unfold blocks diag; split <;> linarith) hsu hu.2 hs
    (fun i => by unfold blocks diag; split <;> ring)
  have b := hf.between (y := blocks O u t) (blocks_box O hu h0) (blocks_box O hu hs')
    (fun i => by unfold blocks; split <;> linarith) ht.1 hts hp
    (fun i => by unfold blocks; split <;> ring)
  have c : (u-s)*f O + s*(1-u)*Q f s ≤ F f (blocks O u s) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hs)
    have e := q_eq hp hs f
    unfold P at e
    linarith only [a,congrArg ((1-u)*·) e,
      mul_le_mul_of_nonneg_left (hf.complete O hs') (sub_nonneg.mpr hsu)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [b,mul_le_mul_of_nonneg_left c ht.1,
    mul_le_mul_of_nonneg_left (hf.prefix O hu) (sub_nonneg.mpr hts)]

def someUp (O : Set α) (B : Finset α) (t : ℝ) : α → ℝ :=
  fun i => if i ∈ B then t else if i ∈ O then t+L else t

omit [Fintype α] in
theorem some_box (O : Set α) (B : Finset α) {t : ℝ} (ht : UnitI t) (hu : UnitI (t+L)) :
    Box (someUp O B t) := fun i => by unfold someUp; split_ifs <;> assumption

theorem ctr_limits {z : ℝ} (hz : UnitI z) :
    0 < pivot z ∧ pivot z < 1 ∧ pivot z+L < 1 ∧ UnitI (pivot z) ∧ UnitI (pivot z+L) := by
  have h := pivot_ctr hz
  unfold UnitI
  simp only [Set.mem_Icc]
  exact ⟨by linarith [h.1],by linarith [h.2],by linarith [h.2,L_hi],
    ⟨by linarith [h.1],by linarith [h.2]⟩,⟨by linarith [h.1,L_pos],by linarith [h.2,L_hi]⟩⟩

theorem Valid.long_move (hf : Valid f) (O : Set α)
    {N j : ℕ} (hN : 0 < N) (hj : j ≤ N)
    (B : Finset α) (hB : ∀ i ∈ B, i ∈ O) :
    let t := pivot (atX N j)
    L*f O + t*(1-t-L)*Q f t ≤ F f (someUp O B t) + L*∑ i ∈ B, V N (curve f i) j := by
  intro t
  have hz : UnitI (atX N j) := ⟨atX_nonneg _ _, (atX_mono _ hj).trans_eq (atX_N hN)⟩
  obtain ⟨ht0,ht1,_,ht,hu⟩ := ctr_limits hz
  have hj' : j ≤ 2*N := by omega
  have a := hf.joint O hN hj' B hB
  have b := hf.between (y := someUp O B t) (diag_box ht) (state_box O B ht ht)
    (fun i => by unfold state diag; split_ifs <;> linarith)
    (show t ≤ t+L by linarith [L_pos]) hu.2 ht1
    (fun i => by unfold diag state someUp t; split_ifs <;> ring)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht1)
  have e := q_eq ht0 ht1 f
  unfold P at e
  unfold t at *
  linarith only [b,mul_le_mul_of_nonneg_left a L_pos.le,
    congrArg ((1-pivot (atX N j)-L)*·) e]

theorem Valid.short_move (hf : Valid f) (O : Set α) {t s : ℝ} (ht : UnitI t) (hu : UnitI (t+L))
    (hp : 0 < s) (hs : s < 1) (hts : t ≤ s) (hsu : s ≤ t+L)
    (B : Finset α) (hB : ∀ i ∈ B, i ∈ O) :
    L*f O + t*(1-t-L)*Q f s ≤ F f (someUp O B t) + L*∑ i ∈ B, marg f i t := by
  have a := hf.improve O ht hu hp hs hts hsu
  have b := hf.raise_cost (some_box O B ht hu) (blocks_box O hu ht) ht
    (fun i => by unfold someUp diag; split_ifs <;> linarith [L_pos]) L_pos.le B (by
      intro i; by_cases hi : i ∈ B
      · simp [blocks,someUp,hi,hB _ hi]
      · simp [blocks,someUp,hi])
  linarith

theorem TailAt.correction {z q : ℝ} (hT : TailAt f z q) (hz : UnitI z) :
    let t := pivot z
    ∃ s, 0 < s ∧ s < 1 ∧ t ≤ s ∧ s ≤ t+L ∧
      base f z + weight z*q ≤ t*(1-t-L)*Q f t + reserve z*(t*(1-t-L))*(Q f s-Q f t) := by
  intro t
  obtain ⟨ht0,ht1,hu,_,_⟩ := ctr_limits hz
  unfold base t
  by_cases hw : 0 < W z
  · by_cases hq : Q f (pivot z) ≤ q
    · obtain ⟨s,h1,h2,h3,h4⟩ := hT.2 hw
      refine ⟨s, ht0.trans_le h1,h3,h1,h2,?_⟩
      have hwp : 0 ≤ weight z := by rw [weight,if_pos hw]; linarith
      linarith only [mul_le_mul_of_nonneg_right (reserve_cap hz hw)
        (sub_nonneg.mpr (hq.trans h4)), mul_le_mul_of_nonneg_left h4 hwp]
    · refine ⟨_,ht0,ht1,le_rfl,by linarith [L_pos],?_⟩
      have hwp : 0 ≤ weight z := by rw [weight,if_pos hw]; linarith
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hq) hwp]
  · refine ⟨_,ht0,ht1,le_rfl,by linarith [L_pos],?_⟩
    rw [weight,if_neg hw]
    split
    · rename_i h
      linarith [mul_le_mul_of_nonpos_left (hT.1 (le_of_not_gt hw) h) (le_of_not_gt hw)]
    ring_nf; exact le_rfl

theorem Valid.reserve_move (hf : Valid f) (O : Set α)
    {N j : ℕ} (hN : 0 < N) (hj : j ≤ N)
    (B : Finset α) (hB : ∀ i ∈ B, i ∈ O) {q : ℝ} (hT : TailAt f (atX N j) q) :
    let z := atX N j
    L*f O + base f z + weight z*q ≤ F f (someUp O B (pivot z)) +
      L*∑ i ∈ B, charge N (samples N (curve f i)) j := by
  intro z
  have hz : UnitI z := ⟨atX_nonneg _ _, (atX_mono _ hj).trans_eq (atX_N hN)⟩
  obtain ⟨_,_,_,ht,hu⟩ := ctr_limits hz
  obtain ⟨s,h0,h1,h2,h3,he⟩ := hT.correction hz
  have a := hf.long_move O hN hj B hB
  have b := hf.short_move O ht hu h0 h1 h2 h3 B hB
  have hrec : (∑ i ∈ B, charge N (samples N (curve f i)) j) =
      reserve z*(∑ i ∈ B, marg f i (pivot z)) +
      (1-reserve z)*(∑ i ∈ B, V N (curve f i) j) := by
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold charge avg
    rw [show samples N (curve f i) (N+j) = marg f i (pivot z) from by
      rw [samples,pt_eq hN,curve_at (x_range hN (show j ≤ 2*N by omega))]]
    rfl
  rw [hrec]
  have hr := reserve_unit z
  dsimp only [z] at *
  linarith only [he,mul_le_mul_of_nonneg_left b hr.1,
    mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hr.2)]

end OneRound
