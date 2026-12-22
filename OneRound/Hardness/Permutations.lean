import OneRound.Hardness.Instance

/-! # Averaging over permutations that preserve a label -/

noncomputable section
open scoped Classical
namespace OneRound.Hardness
variable {ι κ : Type}

@[ext] structure Stab (c : ι → κ) where
  val : Equiv.Perm ι
  property : ∀ i, c (val i) = c i

instance stab_fintype [Fintype ι] (c : ι → κ) : Fintype (Stab c) :=
  Fintype.ofEquiv {e : Equiv.Perm ι // ∀ i, c (e i) = c i}
    ⟨fun e => ⟨e.val,e.property⟩,fun e => ⟨e.val,e.property⟩,fun _ => rfl,fun _ => rfl⟩

instance stab_nonempty (c : ι → κ) : Nonempty (Stab c) :=
  ⟨⟨Equiv.refl _,fun _ => rfl⟩⟩

variable [Fintype ι] (c : ι → κ)

def project (x : ι → ℝ) (i : ι) := av fun e : Stab c => x (e.val i)

theorem project_respects (x : ι → ℝ) : respects c (project c x) := by
  intro i j hij
  have h (k : ι) : c (Equiv.swap i j k) = c k := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp_all
  let τ : Stab c → Stab c := fun e =>
    ⟨(Equiv.swap i j).trans e.val,fun k => (e.property _).trans (h k)⟩
  have ht : Function.Involutive τ := by
    intro e
    apply Stab.ext
    ext k
    simp [τ]
  simpa [τ,project] using (perm_inv ht (fun e => x (e.val i))).symm

theorem project_fix {x : ι → ℝ} (hx : respects c x) : project c x = x := by
  funext i
  exact (Law.congr (Law.uniform (Stab c))
    (fun e => hx (e.val i) i (e.property i))).trans (Law.const _ _)

theorem project_cube {x : ι → ℝ} (hx : cube x) : cube (project c x) :=
  fun i => Law.abs_le (Law.uniform (Stab c)) fun e => hx (e.val i)

theorem project_close {x y : ι → ℝ} {d : ℝ} (h : ∀ i, |x i - y i| ≤ d) (i : ι) :
    |project c x i - project c y i| ≤ d := by
  unfold project av
  rw [← Law.sub]
  exact Law.abs_le _ fun e => h _

variable [Nonempty ι]

theorem reindex_pair {b : ι → ℝ} (hb : respects c b) (x : ι → ℝ) (e : Stab c) :
    pair id b (fun i => x (e.val i)) = pair id b x := by
  unfold pair
  rw [← perm_avg e.val (fun i => b (id i) * x i)]
  exact Law.congr _ fun i => by simp only [id_eq,hb _ _ (e.property i)]

theorem av_project (x : ι → ℝ) : av (project c x) = av x := by
  unfold project av
  rw [Law.commute (Law.uniform ι) (Law.uniform (Stab c)) (fun i e => x (e.val i))]
  exact (Law.congr _ (fun e : Stab c => perm_avg e.val x)).trans (Law.const _ _)

theorem pair_project {b : ι → ℝ} (hb : respects c b) (x : ι → ℝ) :
    pair id b (project c x) = pair id b x := by
  unfold pair project av
  simp only [← Law.scale]
  rw [Law.commute (Law.uniform ι) (Law.uniform (Stab c))
    (fun i e => b (id i) * x (e.val i))]
  exact (Law.congr _ (reindex_pair c hb x)).trans (Law.const _ _)

theorem coarse_project {b : ι → ℝ} (hb : respects c b) (x : ι → ℝ) (δ : ℝ) :
    coarse δ b (project c x) = coarse δ b x := by
  rw [coarse,pair_project c hb,av_project,coarse]

end OneRound.Hardness
