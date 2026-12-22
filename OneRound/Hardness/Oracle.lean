import OneRound.Hardness.Permutations

/-! # Turning a paired instance into a nonnegative submodular set function

Every column contains one element of each type. We permute the positions in
each column, then average the spins within each fine label. Unused elements of
the ground set do not affect the value.
-/

noncomputable section
open scoped Classical
namespace OneRound.Hardness
variable {ι : Type} [Fintype ι] [Nonempty ι] {δ η : ℝ} {n m : ℕ}

abbrev allColor (_ : ι) := ()
abbrev Outer (ι : Type) (m : ℕ) := Fin m → Stab (@allColor ι)
abbrev Inner (G : Instance ι δ) (m : ℕ) := Fin m → Stab G.b
def spin (S : Set (Fin n)) (a : Fin n) : ℝ := if a ∈ S then 1 else -1

theorem spin_cube (S : Set (Fin n)) : cube (spin S) := by
  intro a
  unfold spin
  split <;> norm_num

variable (G : Instance ι δ) (P : Cutoff 1 η δ) (e : Fin m × ι ↪ Fin n)
  (A : Outer ι m) (B : Inner G m)

def fine (i : ι) := (G.b i,G.flag i)

def loc (t : Fin m × ι) := e (t.1,(A t.1).val ((B t.1).val t.2))

theorem loc_inj : Function.Injective (loc G e A B) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ h
  obtain ⟨rfl,h'⟩ := Prod.mk.inj (e.injective h)
  exact congrArg (Prod.mk j) ((B j).val.injective ((A j).val.injective h'))

variable [NeZero m]

def samples (f : Fin n → ℝ) (i : ι) := av fun j => f (loc G e A B (j,i))
def readout (f : Fin n → ℝ) := project (fine G) (samples G e A B f)
def obj (S : Set (Fin n)) := masked P G.p G.b (readout G e A B (spin S))

theorem readout_cube (S : Set (Fin n)) : cube (readout G e A B (spin S)) :=
  project_cube _ fun i => Law.abs_le (Law.uniform (Fin m)) fun j => spin_cube S (loc G e A B (j,i))

theorem obj_nn (hd : 0 ≤ δ) (S : Set (Fin n)) : 0 ≤ obj G P e A B S := by
  have hc := readout_cube G e A B S
  have hf := G.feasible _ hc (project_respects _ _)
  unfold obj
  linarith [(masked_close P G.inv G.b _ hc hd).1]

theorem pair_unit (p : ι → ι) {x y : ι → ℝ} (hx : cube x) (hy : cube y) :
    |pair p x y| ≤ 1 := by
  apply Law.abs_le
  intro i
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hy i)).trans (hx _)

theorem obj_le (hd : 0 ≤ δ) (hu : δ ≤ 1) (S : Set (Fin n)) : obj G P e A B S ≤ 8 := by
  have hc := readout_cube G e A B S
  apply (masked_close P G.inv G.b _ hc hd).2.trans
  unfold raw
  linarith [(abs_le.mp (pair_unit id G.small hc)).2,(abs_le.mp (pair_unit G.p hc hc)).1]

theorem readout_mono {f g : Fin n → ℝ} (h : f ≤ g) : readout G e A B f ≤ readout G e A B g :=
  by
    intro i
    unfold readout project samples av
    apply Law.mono
    intro τ
    apply Law.mono
    intro j
    exact h (loc G e A B (j,τ.val i))

theorem insert_readout {S : Set (Fin n)} {a : Fin n} (ha : a ∉ S) :
    readout G e A B (spin (insert a S)) =
      along (readout G e A B (spin S)) (readout G e A B (fun k => if k = a then 2 else 0)) 1 := by
  have h (k : Fin n) : spin (insert a S) k = spin S k + (if k = a then 2 else 0) := by
    by_cases hk : k = a
    · subst k; norm_num [spin,ha]
    simp [spin,hk]
  funext i
  simp only [readout,project,samples,av,h,Law.add,along,one_mul]

theorem valid (hd : 0 ≤ δ) (he : 7*η*dim ι ≤ δ) : Valid (obj G P e A B) := by
  refine ⟨obj_nn G P e A B hd,?_⟩
  intro S T h a ha
  let x := readout G e A B (spin S)
  let y := readout G e A B (spin T)
  let u := readout G e A B (fun k => if k = a then 2 else 0)
  have hu : ∀ i, 0 ≤ u i := by
    intro i
    unfold u readout project samples av
    apply Law.nonneg
    intro τ
    apply Law.nonneg
    intro j
    dsimp only
    split <;> norm_num
  have hm : x ≤ y := by
    apply readout_mono
    intro k
    by_cases hk : k ∈ S
    · simp [spin,hk,h hk]
    simp only [spin,if_neg hk]
    split <;> norm_num
  have hv : ∀ i, 0 ≤ (y-x) i := fun i => sub_nonneg.mpr (hm i)
  have hh := mask_dr P G.inv he G.b x u (y-x) hu hv
  rw [show along x (y-x) 1 = y by ext; simp [along]] at hh
  unfold obj
  rw [insert_readout G e A B ha, insert_readout G e A B (fun ha' => ha (h ha'))]
  exact hh

def witness : Set (Fin n) := {a | ∃ t, loc G e A B t = a ∧ G.flag t.2 = true}

theorem witness_le (hd : 0 ≤ δ) : hiddenValue ≤ obj G P e A B (witness G e A B) := by
  have h (j : Fin m) (i : ι) :
      spin (witness G e A B) (loc G e A B (j,i)) = bit (G.flag i) := by
    have hiff : loc G e A B (j,i) ∈ witness G e A B ↔ G.flag i = true := by
      constructor
      · rintro ⟨t,ht,hf⟩
        rwa [loc_inj G e A B ht] at hf
      · exact fun hi => ⟨_,rfl,hi⟩
    simp [spin,hiff,bit]
  have he : readout G e A B (spin (witness G e A B)) = (fun i => bit (G.flag i)) := by
    have hs : samples G e A B (spin (witness G e A B)) = (fun i => bit (G.flag i)) := by
      funext i
      simp only [samples,h,av,Law.const]
    rw [readout,hs]
    exact project_fix _ fun _ _ h' => congrArg bit (congrArg Prod.snd h')
  have hc := readout_cube G e A B (witness G e A B)
  unfold obj
  rw [he] at hc ⊢
  exact le_trans (by linarith [G.hidden]) (masked_close P G.inv G.b _ hc hd).1

end OneRound.Hardness
