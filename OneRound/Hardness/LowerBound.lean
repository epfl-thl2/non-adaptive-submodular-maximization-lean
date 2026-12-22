import OneRound.Adversary
import OneRound.Hardness.Gadgets
import OneRound.Hardness.Output
import OneRound.Hardness.Comparison
import OneRound.Hardness.Exponential

/-! # Exponential hardness for arbitrary randomized one-batch strategies -/

noncomputable section
open scoped Classical
namespace OneRound.Hardness
variable {ι : Type} [Fintype ι] [Nonempty ι] {δ η ε d : ℝ} {n m : ℕ} [NeZero m]

theorem indistinguishable (G : Instance ι δ) (P : Cutoff 1 η δ) (e : Fin m × ι ↪ Fin n)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hu : d ≤ 1) (hr : 3*d ≤ δ)
    (hflat : ∀ t, t ≤ (2*d)^2 → P.val t = 0)
    (Q : Type) [Fintype Q] (alg : Algorithm (Fin n) Q) :
    (outerLaw ι m).E (fun A => (innerLaw G m).E (fun B => value alg (obj G P e A B))) ≤
      visibleValue + 6*δ + 8*err ι m d + 8*(dim Q * err ι m d) := by
  refine against_mixture (b := visibleValue + 6*δ + 8*err ι m d + 8*(dim Q * err ι m d))
    (outerLaw ι m) (innerLaw G m) (fun A B => obj G P e A B) ?_ alg
  intro t
  exact comparison (a := err ι m d) (b := visibleValue + 6*δ + 8*err ι m d)
    (outerLaw ι m) (innerLaw G m) (fun A B => obj G P e A B) (fake G e)
    (fun A B => obj_nn G P e A B hδ)
    (fun A B => obj_le G P e A B hδ hδ')
    (fun B S => query_bound G P e B S hd hu hflat)
    (fun A S => fixed_output G P e A S hδ hδ' hd hu hr) t

theorem obstruction (G : Instance ι δ) (P : Cutoff 1 η δ) (e : Fin m × ι ↪ Fin n)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hδε : 12*δ ≤ ε) (he : 7*η*dim ι ≤ δ)
    (hd : 0 < d) (hu : d ≤ 1) (hr : 3*d ≤ δ) (hflat : ∀ t, t ≤ (2*d)^2 → P.val t = 0)
    (Q : Type) [Fintype Q]
    (hq : 8*err ι m d + 8*(dim Q * err ι m d) ≤ ε/2) : Defeats n Q (ratio+ε) := by
  have hpos : 0 ≤ ratio + ε := by rw [show ratio = 2*L by rfl]; linarith [L_pos]
  have ha : 2 ≤ hiddenValue := by unfold hiddenValue; linarith [L_pos]
  let D : Law (Outer ι m × Inner G m) :=
    (outerLaw ι m).bind fun A => (innerLaw G m).map (fun B => (A,B))
  refine ⟨_,inferInstance,D,(fun i => obj G P e i.1 i.2),(fun i => witness G e i.1 i.2),
    fun i => valid G P e i.1 i.2 hδ he,?_,?_⟩
  · intro i
    exact lt_of_lt_of_le (by linarith : 0 < hiddenValue) (witness_le G P e i.1 i.2 hδ)
  intro alg
  have hlo := D.ge (fun i => mul_le_mul_of_nonneg_left (witness_le G P e i.1 i.2 hδ) hpos)
  apply lt_of_lt_of_le _ hlo
  apply lt_of_le_of_lt (indistinguishable G P e hδ hδ' hd hu hr hflat Q alg)
  rw [add_mul,sharp]
  linarith only [hq,hδε,hε,mul_le_mul_of_nonneg_left ha hε.le]

theorem distributional : DistributionalHard ratio := by
  intro ε hε
  let δ := min 1 (ε/12)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hδε : 12*δ ≤ ε := by linarith [show δ ≤ ε/12 from min_le_right _ _]
  obtain ⟨ι,fi,ne,⟨G⟩⟩ := Labels.gadgets hδ
  let η := δ/(7*dim ι)
  have hk := dim_pos ι
  have hη : 0 < η := by unfold η; positivity
  have he : 7*η*dim ι ≤ δ := by unfold η; field_simp; exact le_rfl
  obtain ⟨P⟩ := Cutoff.exists_small hη hδ
  obtain ⟨a,ha,hflat⟩ := P.flat
  let d := min (min 1 (a/4)) (δ/3)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ min 1 (a/4) := min_le_left _ _
  have hu := hd'.trans (min_le_left _ _)
  have hr : 3*d ≤ δ := by linarith [show d ≤ δ/3 from min_le_right _ _]
  have hs : (2*d)^2 ≤ a := by nlinarith [hd'.trans (min_le_right _ _)]
  obtain ⟨c,hc,N,hN⟩ := budget ι hε hd
  refine ⟨c,hc,N,?_⟩
  intro n hn Q inst hq
  obtain ⟨m,hm,⟨e⟩,hb⟩ := hN n hn
  letI : NeZero m := ⟨hm.ne'⟩
  exact obstruction G P e hε hδ.le hδ' hδε he hd hu hr
    (fun t ht => hflat t (ht.trans hs)) Q (hb _ hq)

theorem hardness : Hard ratio := distributional.hard

end OneRound.Hardness
