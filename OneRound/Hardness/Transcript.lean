import OneRound.Hardness.Oracle
import OneRound.Hardness.Concentration

/-! # A whole batch has the same answers as a transcript independent of the inner permutations -/

noncomputable section
open scoped Classical
namespace OneRound.Hardness

variable {ι : Type} [Fintype ι] [Nonempty ι] {δ η : ℝ} {n m : ℕ} [NeZero m]

def row (e : Fin m × ι ↪ Fin n) (A : Outer ι m) (S : Set (Fin n))
    (j : Fin m) (i : ι) := spin S (e (j,(A j).val i))

def outerLaw (ι : Type) [Fintype ι] (m : ℕ) : Law (Outer ι m) :=
  Law.iid (fun _ => Law.uniform (Stab (@allColor ι)))
def innerLaw (G : Instance ι δ) (m : ℕ) : Law (Inner G m) :=
  Law.iid (fun _ => Law.uniform (Stab G.b))
def err (ι : Type) [Fintype ι] (m : ℕ) (d : ℝ) := dim ι * (2*Real.exp (-rate d * m))

theorem av_swap (f : ι → Fin m → ℝ) :
    av (fun i => av (f i)) = av (fun j => av (fun i => f i j)) :=
  Law.commute _ _ f

theorem pair_swap (b : ι → ℝ) (f : ι → Fin m → ℝ) :
    pair id b (fun i => av (f i)) = av (fun j => pair id b (fun i => f i j)) := by
  unfold pair av
  simp only [← Law.scale]
  exact av_swap (fun i j => b i * f i j)

theorem small_spread {x : ι → ℝ} {t d : ℝ} (hx : ∀ i, |x i - t| ≤ d) :
    spread x ≤ (2*d)^2 := by
  have ha : |av x - t| ≤ d := by
    have := (Law.uniform ι).abs_le hx
    rwa [Law.sub,Law.const] at this
  rw [spread_eq]
  apply Law.le
  intro i
  have hb := abs_sub_le (x i) t (av x)
  rw [abs_sub_comm t] at hb
  have h : |x i - av x| ≤ 2*d := by linarith [hx i]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

variable (G : Instance ι δ) (P : Cutoff 1 η δ) (e : Fin m × ι ↪ Fin n)
  (A : Outer ι m) (B : Inner G m) (S : Set (Fin n))

/-- The simulated oracle response uses only the visible labels and the outer permutations.
The theorem `query_bound` bounds the probability that the actual response differs. -/
def fake := coarse δ G.b (fun i => av fun j => row e A S j i)

theorem coarse_eq : coarse δ G.b (readout G e A B (spin S)) = fake G e A S := by
  have h : respects (fine G) G.b := fun _ _ hij => congrArg Prod.fst hij
  rw [readout,coarse_project _ h,fake]
  change coarse δ G.b (fun i => av (fun j => row e A S j ((B j).val i))) = _
  unfold coarse
  rw [pair_swap,pair_swap,av_swap,av_swap (fun i j => row e A S j i)]
  have a (j : Fin m) := reindex_pair G.b (b := G.b) (fun _ _ hij => hij) (row e A S j) (B j)
  have b (j : Fin m) := perm_avg (B j).val (row e A S j)
  simp only [a,b]

def tests (i : ι) (j : Fin m) (a : Stab (@allColor ι)) :=
  spin S (e (j,a.val ((B j).val i)))

def typical (d : ℝ) := ∀ i, |samples G e A B (spin S) i -
  av (fun j => project allColor (fun k => spin S (e (j,k))) ((B j).val i))| ≤ d

theorem typical_bound {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    (outerLaw ι m).E (fun A => miss (typical G e A B S d)) ≤ err ι m d :=
  concentrated (Law.uniform (Stab (@allColor ι))) (tests G e B S)
    (fun i j a => spin_cube S (e (j,a.val ((B j).val i)))) hd hu

theorem typical_spread {d : ℝ} (h : typical G e A B S d) :
    spread (readout G e A B (spin S)) ≤ (2*d)^2 := by
  let w := fun i => av fun j => project allColor (fun k => spin S (e (j,k))) ((B j).val i)
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hw (i : ι) : w i = w i₀ := by
    unfold w av
    apply Law.congr
    intro j
    exact project_respects allColor (fun k => spin S (e (j,k)))
      ((B j).val i) ((B j).val i₀) rfl
  apply small_spread (t := w i₀)
  intro i
  unfold readout project av
  rw [← (Law.uniform (Stab (fine G))).const (w i₀),← Law.sub]
  apply Law.abs_le
  intro a
  rw [← hw (a.val i)]
  exact h (a.val i)

theorem query_bound {d : ℝ} (hd : 0 < d) (hu : d ≤ 1)
    (hflat : ∀ t, t ≤ (2*d)^2 → P.val t = 0) :
    (outerLaw ι m).E (fun A => miss (obj G P e A B S = fake G e A S)) ≤ err ι m d := by
  refine le_trans ?_ (typical_bound G e B S hd hu)
  apply (outerLaw ι m).mono
  intro A
  apply miss_mono
  intro h
  rw [obj,masked,hflat _ (typical_spread G e A B S h),zero_mul,sub_zero,coarse_eq]

end OneRound.Hardness
