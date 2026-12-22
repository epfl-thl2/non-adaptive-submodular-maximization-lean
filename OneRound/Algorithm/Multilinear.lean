import OneRound.Rounding
import Mathlib.Tactic.FinCases

/-! # Independent rounding and the multilinear extension

All the inequalities used below follow from changing one coordinate at a time.
The derivative notation is implemented by taking an expectation of a set difference.
-/

noncomputable section
open Finset
open scoped Classical

namespace OneRound
variable {α : Type} [Fintype α]

def F (f : Set α → ℝ) (x : α → ℝ) := (roundSet x).E f
def diff (f : Set α → ℝ) (i : α) (S : Set α) := f (insert i S) - f (S \ {i})
def grad (f : Set α → ℝ) (x : α → ℝ) (i : α) := F (diff f i) x

theorem F_nonneg {f : Set α → ℝ} (hf : Valid f) (x : α → ℝ) : 0 ≤ F f x :=
  Law.nonneg _ hf.nonneg

theorem F_le {f : Set α → ℝ} {M : ℝ} (h : ∀ S, f S ≤ M) (x : α → ℝ) :
    F f x ≤ M := Law.le _ h

theorem F_vertex (f : Set α → ℝ) (S : Set α) :
    F f (fun i => if i ∈ S then 1 else 0) = f S := by
  let a : α → Bool := fun i => decide (i ∈ S)
  have ha : pick a = S := by ext i; simp [pick, a]
  have he := Law.iid_unique (fun i => coin (if i ∈ S then 1 else 0)) (Law.pure a) (by
    intro g
    rw [Law.pure_E]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ S
    · simp [h, a, coin_E (show UnitI 1 from ⟨zero_le_one, le_rfl⟩)]
    · simp [h, a, coin_E (show UnitI 0 from ⟨le_rfl, zero_le_one⟩)])
    (fun b => f (pick b))
  exact he.symm.trans (by simp only [Law.pure_E, ha])

theorem F_compl (f : Set α → ℝ) {x : α → ℝ} (hx : Box x) :
    F (fun S => f Sᶜ) x = F f (fun i => 1 - x i) := by
  let p := Law.iid fun i => coin (x i)
  let flipB (b : α → Bool) := fun i => !(b i)
  have hb (b : α → Bool) : pick (flipB b) = (pick b)ᶜ := by ext i; simp [pick, flipB]
  have he := Law.iid_unique (fun i => coin (1 - x i)) (p.map flipB) (by
    intro g
    change p.E (fun b => ∏ i, g i (!(b i))) = _
    rw [show p = _ from rfl, Law.iid_prod _ (fun i z => g i (!z))]
    refine prod_congr rfl fun i _ => ?_
    rw [coin_E (hx i), coin_E (show UnitI (1 - x i) from
      ⟨sub_nonneg.mpr (hx i).2, sub_le_self _ (hx i).1⟩)]
    simp; ring) (fun b => f (pick b))
  simpa only [Law.map_E, hb] using he

omit [Fintype α] in
theorem Valid.compl {f : Set α → ℝ} (hf : Valid f) : Valid (fun S => f Sᶜ) where
  nonneg _ := hf.nonneg _
  dr := by
    intro S T h i hi
    have hi' : i ∉ S := fun H => hi (h H)
    have u (A : Set α) (ha : i ∉ A) : insert i (insert i A)ᶜ = Aᶜ := by
      ext j
      by_cases hj : j = i <;> simp [hj, ha]
    have hsub : (insert i T)ᶜ ⊆ (insert i S)ᶜ := Set.compl_subset_compl.mpr (Set.insert_subset_insert h)
    have hh := hf.dr hsub i (by simp)
    rw [u T hi, u S hi'] at hh
    linarith

omit [Fintype α] in
theorem diff_compl (f : Set α → ℝ) (i : α) (S : Set α) :
    diff (fun A => f Aᶜ) i S = -diff f i Sᶜ := by
  have h : (insert i S)ᶜ = Sᶜ \ {i} := by ext; simp; tauto
  have h' : (S \ {i})ᶜ = insert i Sᶜ := by ext; simp; tauto
  simp only [diff, h, h', neg_sub]

theorem grad_compl (f : Set α → ℝ) {x : α → ℝ} (hx : Box x) (i : α) :
    grad (fun S => f Sᶜ) x i = -grad f (fun i => 1 - x i) i := by
  unfold grad
  rw [← F_compl _ hx]
  unfold F
  simp only [show diff (fun A => f Aᶜ) i = (fun S => -diff f i Sᶜ) from
    funext (diff_compl f i), Law.neg]

omit [Fintype α] in
theorem Valid.diff_anti {f : Set α → ℝ} (hf : Valid f) (i : α) :
    Antitone (diff f i) := by
  intro S T h
  have he (A : Set α) : insert i (A \ {i}) = insert i A := by ext; simp
  simpa only [diff, he] using hf.dr (Set.diff_subset_diff_left (t := {i}) h) i (by simp)

theorem F_resample (f : Set α → ℝ) (i : α) {x y : α → ℝ} (hy : UnitI (y i))
    (h : ∀ j, j ≠ i → x j = y j) :
    F f y = y i * F (fun S => f (insert i S)) x + (1-y i) * F (fun S => f (S \ {i})) x := by
  let p := Law.iid fun j => coin (x j)
  let upd (b : α → Bool) (z : Bool) := fun j => if j = i then z else b j
  have hu (b : α → Bool) : pick (upd b true) = insert i (pick b) := by
    ext j; by_cases hj : j = i <;> simp [hj, pick, upd]
  have hv (b : α → Bool) : pick (upd b false) = pick b \ {i} := by
    ext j; by_cases hj : j = i <;> simp [hj, pick, upd]
  have hh := Law.iid_unique (fun j => coin (y j))
    (p.bind fun b => (coin (y i)).map (upd b)) (by
      intro g
      simp only [Law.bind_E, Law.map_E]
      have hprod (b : α → Bool) (z : Bool) :
          ∏ j, g j (upd b z j) = g i z * ∏ j, if j = i then (1 : ℝ) else g j (b j) := by
        rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j =>
          if j = i then (1 : ℝ) else g j (b j)) (mem_univ i)]
        simp only [upd, if_true, one_mul]
        congr 1
        exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
      simp only [hprod, Law.mul, Law.scale]
      unfold p
      rw [Law.iid_prod _ (fun j a => if j = i then 1 else g j a)]
      rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
        (fun j => (coin (y j)).E (g j)) (mem_univ i)]
      simp only [if_true, Law.const, one_mul]
      congr 1
      exact prod_congr rfl fun j hj => by
        simp [(mem_erase.mp hj).1, h _ (mem_erase.mp hj).1]) (fun b => f (pick b))
  rw [show F f y = _ from hh.symm]
  simp only [Law.bind_E, Law.map_E, coin_E hy, hu, hv, Law.add, Law.scale]
  rfl

theorem F_increment (f : Set α → ℝ) (i : α) {x y : α → ℝ} (hx : UnitI (x i))
    (hy : UnitI (y i)) (h : ∀ j, j ≠ i → x j = y j) :
    F f y - F f x = (y i - x i) * grad f x i := by
  have hgrad : grad f x i =
      F (fun S => f (insert i S)) x - F (fun S => f (S \ {i})) x :=
    Law.sub _ _ _
  rw [F_resample f i hy h, F_resample f i hx (fun _ _ => rfl), hgrad]
  ring

/-- Linear bounds on increments may be added, as long as they hold throughout the box. -/
theorem telescope {x y : α → ℝ} (_hx : Box x) (_hy : Box y)
    (H : (α → ℝ) → ℝ) (b : α → ℝ)
    (step : ∀ i u v, (∀ j, u j = x j ∨ u j = y j) → u i = x i → v i = y i →
      (∀ j, j ≠ i → u j = v j) → H v - H u ≤ b i) :
    H y - H x ≤ ∑ i, b i := by
  let a (s : Finset α) := fun j => if j ∈ s then y j else x j
  suffices h : ∀ s, H (a s) - H x ≤ ∑ i ∈ s, b i by simpa [a] using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [a]
  | @insert i s hi ih =>
    have h := step i (a s) (a (insert i s)) (fun j => by unfold a; split <;> simp)
      (by simp [a, hi]) (by simp [a]) (fun j hj => by simp [a, hj])
    rw [sum_insert hi]; linarith

theorem F_upper {x y : α → ℝ} (hx : Box x) (hy : Box y)
    (f : Set α → ℝ) (b : α → ℝ)
    (step : ∀ i u, (∀ j, u j = x j ∨ u j = y j) →
      (y i - x i) * grad f u i ≤ b i) : F f y - F f x ≤ ∑ i, b i := by
  refine telescope hx hy (F f) b ?_
  intro i u v hu h1 h2 hv
  rw [F_increment f i (h1.symm ▸ hx i) (h2.symm ▸ hy i) hv, h1, h2]
  exact step _ _ hu

theorem F_antitone {f : Set α → ℝ} (hf : Antitone f)
    {x y : α → ℝ} (hx : Box x) (hy : Box y) (h : x ≤ y) : F f y ≤ F f x := by
  have hu := F_upper hx hy f (fun _ => 0) (fun i u _ =>
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h i))
      (show grad f u i ≤ 0 from Law.le _ fun S => sub_nonpos.mpr
        (hf (Set.diff_subset.trans (Set.subset_insert i S)))))
  simpa using hu

theorem Valid.grad_anti {f : Set α → ℝ} (hf : Valid f)
    {x y : α → ℝ} (hx : Box x) (hy : Box y) (h : x ≤ y) (i : α) :
    grad f y i ≤ grad f x i := F_antitone (hf.diff_anti i) hx hy h

omit [Fintype α] in
theorem Box.between {x y u : α → ℝ} (hx : Box x) (hy : Box y)
    (hu : ∀ i, u i = x i ∨ u i = y i) : Box u :=
  fun i => by rcases hu i with h|h <;> rw [h]; exact hx _; exact hy _

/-- Supporting hyperplane bound on every chain. -/
theorem Valid.support {f : Set α → ℝ} (hf : Valid f) {x y : α → ℝ}
    (hx : Box x) (hy : Box y) (h : x ≤ y ∨ y ≤ x) :
    F f y - F f x ≤ ∑ i, (y i - x i) * grad f x i := by
  apply F_upper hx hy
  intro i u hu
  rcases h with h|h
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (h i))
    apply hf.grad_anti hx (hx.between hy hu)
    intro j
    rcases hu j with hj|hj <;> rw [hj]; exact h j
  · apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr (h i))
    apply hf.grad_anti (hx.between hy hu) hx
    intro j
    rcases hu j with hj|hj <;> rw [hj]; exact h j

theorem Valid.chord {f : Set α → ℝ} (hf : Valid f) {x y u : α → ℝ}
    (hx : Box x) (hy : Box y) (h : x ≤ y) {t : ℝ} (ht : UnitI t)
    (hu : ∀ i, u i = (1-t) * x i + t * y i) :
    (1-t) * F f x + t * F f y ≤ F f u := by
  have a : x ≤ u := fun i => by rw [hu]; nlinarith [ht.1, h i]
  have b : u ≤ y := fun i => by rw [hu]; nlinarith [ht.2, h i]
  have c : Box u := fun i => ⟨(hx i).1.trans (a i), (b i).trans (hy i).2⟩
  have le1 := mul_le_mul_of_nonneg_left (hf.support c hx (.inr a)) (sub_nonneg.mpr ht.2)
  have le2 := mul_le_mul_of_nonneg_left (hf.support c hy (.inl b)) ht.1
  have e : (1-t)*(∑ i, (x i - u i)*grad f u i) + t*(∑ i, (y i - u i)*grad f u i) = 0 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_eq_zero fun i _ => by rw [hu i]; ring
  linarith

theorem Valid.cross {f : Set α → ℝ} (hf : Valid f)
    {x y z w : α → ℝ} (hx : Box x) (hy : Box y) (hz : Box z) (hw : Box w)
    (hxy : x ≤ y) (hxz : x ≤ z) (he : ∀ i, w i = y i + (z i - x i)) :
    F f w - F f y ≤ F f z - F f x := by
  let shift (u : α → ℝ) := fun j => y j + (u j - x j)
  have bu {u : α → ℝ} (h : ∀ j, u j = x j ∨ u j = z j) : Box (shift u) := by
    apply hy.between hw
    intro j
    dsimp [shift]
    rcases h j with h|h <;> simp [h, he j]
  have h := telescope hx hz (fun u => F f (shift u) - F f u) (fun _ => 0) (by
    intro i u v hu h1 h2 hv
    have hv' : ∀ j, v j = x j ∨ v j = z j := by
      intro j
      by_cases h : j = i
      · subst j; exact .inr h2
      · rw [← hv j h]; exact hu j
    have hshift : ∀ j, j ≠ i → shift u j = shift v j := by
      intro j h; simp [shift, hv j h]
    have hsu : u ≤ shift u := fun j => by dsimp [shift]; linarith [hxy j]
    have ha := F_increment f i (bu hu i) (bu hv' i) hshift
    have hb := F_increment f i (hx.between hz hu i) (hx.between hz hv' i) hv
    rw [show shift v i - shift u i = v i - u i from by dsimp [shift]; ring] at ha
    have hle := mul_le_mul_of_nonneg_left (hf.grad_anti (hx.between hz hu) (bu hu) hsu i)
      (sub_nonneg.mpr (show u i ≤ v i by rw [h1,h2]; exact hxz i))
    linarith)
  dsimp only at h
  rw [show shift x = y by ext; simp [shift], show shift z = w from (funext he).symm, sum_const_zero] at h
  linarith

theorem F_lip {x y : α → ℝ} (hx : Box x) (hy : Box y) {D : ℝ} (hxy : ∀ i, |x i - y i| ≤ D)
    {f : Set α → ℝ} {B : ℝ} (hf : ∀ S, |f S| ≤ B) :
    |F f x - F f y| ≤ (Fintype.card α : ℝ) * (D * (2*B)) := by
  have h {u v : α → ℝ} (hu : Box u) (hv : Box v) (hd : ∀ i, |u i - v i| ≤ D) :
      F f u - F f v ≤ (Fintype.card α : ℝ) * (D * (2*B)) := by
    have h' := F_upper hv hu f (fun _ => D * (2*B)) (by
      intro i a _
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      have bg : |grad f a i| ≤ 2 * B := by
        apply Law.abs_le
        intro S
        unfold diff
        rw [two_mul]
        exact (abs_sub _ _).trans (add_le_add (hf _) (hf _))
      exact mul_le_mul (hd _) bg (abs_nonneg _) ((abs_nonneg _).trans (hd i)))
    simpa using h'
  exact abs_sub_le_iff.mpr ⟨h hx hy hxy, h hy hx fun i => by rw [abs_sub_comm]; exact hxy i⟩

end OneRound
