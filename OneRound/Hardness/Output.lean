import OneRound.Hardness.Transcript

/-! # The expected value of a fixed output after hiding the fine labels -/

noncomputable section
open scoped Classical
namespace OneRound.Hardness

variable {ι : Type} [Fintype ι] [Nonempty ι] {δ η d : ℝ} {n m : ℕ} [NeZero m]

theorem pair_diff (p : ι → ι) {x y z : ι → ℝ} (hx : cube x)
    (h : ∀ i, |y i-z i| ≤ d) : |pair p x y - pair p x z| ≤ d := by
  unfold pair av
  rw [← Law.sub]
  apply Law.abs_le
  intro i
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hx _)).trans (h i)

theorem raw_lip {p : ι → ι} (hp : Function.Involutive p) {b x y : ι → ℝ}
    (hb : cube b) (hx : cube x) (hy : cube y) (h : ∀ i, |x i-y i| ≤ d) :
    raw p b x ≤ raw p b y + 3*d := by
  have a := (abs_le.mp (pair_diff id hb h)).2
  have b' := (abs_le.mp (pair_diff p hx h)).1
  have c := (abs_le.mp (pair_diff p hy h)).1
  rw [pair_symm hp y x] at c
  unfold raw
  linarith

variable (G : Instance ι δ) (P : Cutoff 1 η δ) (e : Fin m × ι ↪ Fin n)
  (A : Outer ι m) (S : Set (Fin n))

theorem fixed_output (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hu : d ≤ 1) (hr : 3*d ≤ δ) :
    (innerLaw G m).E (fun B => obj G P e A B S) ≤ visibleValue + 6*δ + 8*err ι m d := by
  let Y := fun (i : ι) (j : Fin m) (b : Stab G.b) => row e A S j (b.val i)
  have hc := concentrated (Law.uniform (Stab G.b)) Y (fun _ _ _ => spin_cube S _) hd hu
  apply with_exception _ hc (by norm_num : (0:ℝ) ≤ 8)
  · intro B h
    let w := fun i => av fun j => project G.b (row e A S j) i
    have hw : respects G.b w := by
      intro i k hik
      unfold w av
      apply Law.congr
      exact fun j => project_respects _ _ i k hik
    have hw' : respects (fine G) w := fun i k hik => hw i k (congrArg Prod.fst hik)
    have hcube : cube w := by
      intro i
      unfold w av
      apply Law.abs_le
      intro j
      exact project_cube _ (x := row e A S j) (fun _ => spin_cube S _) i
    change ∀ i, |samples G e A B (spin S) i - w i| ≤ d at h
    have hclose := project_close (fine G) h
    rw [project_fix _ hw'] at hclose
    have hx := readout_cube G e A B S
    have hl := raw_lip G.inv G.small hx hcube hclose
    apply (masked_close P G.inv G.b _ hx hδ).2.trans
    linarith [G.visible w hcube hw]
  · intro B
    have hv : 0 ≤ visibleValue := by unfold visibleValue; positivity
    linarith [obj_le G P e A B hδ hδ' S]

end OneRound.Hardness
