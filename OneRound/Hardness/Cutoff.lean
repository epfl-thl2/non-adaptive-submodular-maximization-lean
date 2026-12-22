import OneRound.Constants
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A flat cutoff with small scaled derivatives

Average rescaled smooth transitions supported on disjoint annuli. At a given
argument at most one term contributes derivatives. This gives exact masking on
a neighborhood of zero while allowing both derivative bounds to be arbitrarily small.
-/

noncomputable section
open Set Real Filter
open scoped Topology ContDiff
namespace OneRound.Hardness

structure Cutoff (A B R : ℝ) where
  val : ℝ → ℝ
  first : ℝ → ℝ
  second : ℝ → ℝ
  d1 : ∀ x, HasDerivAt val (first x) x
  d2 : ∀ x, HasDerivAt first (second x) x
  bounds : ∀ x, val x ∈ Icc 0 A
  flat : ∃ a : ℝ, 0 < a ∧ ∀ x, x ≤ a → val x = 0
  full : ∀ x, R ≤ x → val x = A
  small1 : ∀ x, |first x * x| ≤ B
  small2 : ∀ x, |second x * x^2| ≤ B

namespace Cutoff
variable {A B R : ℝ}

theorem const_deriv {f g : ℝ → ℝ} {x c : ℝ} (h : f =ᶠ[𝓝 x] fun _ => c)
    (d : ∀ t, HasDerivAt f (g t) t) : g x = 0 :=
  (d x).unique ((hasDerivAt_const x c).congr_of_eventuallyEq h)

theorem flat_derivs {f g k : ℝ → ℝ} {x c : ℝ} (h : f =ᶠ[𝓝 x] fun _ => c)
    (d : ∀ t, HasDerivAt f (g t) t) (e : ∀ t, HasDerivAt g (k t) t) :
    g x = 0 ∧ k x = 0 := by
  refine ⟨const_deriv h d, const_deriv (c := 0) ?_ e⟩
  exact (eventually_eventually_nhds.mpr h).mono fun _ hy => const_deriv hy d

theorem full_derivs (p : Cutoff A B R) {x : ℝ} (hx : R < x) :
    p.first x = 0 ∧ p.second x = 0 :=
  flat_derivs ((lt_mem_nhds hx).mono fun y hy => p.full y (le_of_lt hy)) p.d1 p.d2

theorem start : ∃ B : ℝ, 0 < B ∧ ∃ p : Cutoff 1 B 2, ∀ x, x < 1 →
    p.first x = 0 ∧ p.second x = 0 := by
  let f := fun x : ℝ => smoothTransition (x-1)
  have h : ContDiff ℝ 3 f := by
    have h0 : ContDiff ℝ 3 smoothTransition := smoothTransition.contDiff (n := 3)
    exact h0.comp (contDiff_id.sub contDiff_const)
  have dg : ContDiff ℝ 2 (deriv f) := h.deriv' (n := 2)
  have dk : ContDiff ℝ 1 (deriv (deriv f)) := dg.deriv' (n := 1)
  have d1 (x : ℝ) : HasDerivAt f (deriv f x) x := (h.differentiable (by norm_num) _).hasDerivAt
  have d2 (x : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    (dg.differentiable (by norm_num) _).hasDerivAt
  have lo (x : ℝ) (hx : x ≤ 1) : f x = 0 := smoothTransition.zero_of_nonpos (by linarith : x-1 ≤ 0)
  have hi (x : ℝ) (hx : 2 ≤ x) : f x = 1 := smoothTransition.one_of_one_le (by linarith : 1 ≤ x-1)
  have ld (x : ℝ) (hx : x < 1) : deriv f x = 0 ∧ deriv (deriv f) x = 0 :=
    flat_derivs ((gt_mem_nhds hx).mono fun y hy => lo y (le_of_lt hy)) d1 d2
  have hd (x : ℝ) (hx : 2 < x) : deriv f x = 0 ∧ deriv (deriv f) x = 0 :=
    flat_derivs ((lt_mem_nhds hx).mono fun y hy => hi y (le_of_lt hy)) d1 d2
  let C := fun x => |deriv f x * x| + |deriv (deriv f) x * x^2|
  have hC : Continuous C := (dg.continuous.mul continuous_id').abs.add
    (dk.continuous.mul (continuous_id'.pow 2)).abs
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (1:ℝ) 2).Nonempty from ⟨1,le_rfl,by norm_num⟩) hC.continuousOn
  have hB : 0 < C a+1 := by unfold C; positivity
  have he (x : ℝ) : C x ≤ C a + 1 := by
    rcases lt_or_ge x 1 with hx|hx
    · simp [C,(ld x hx).1,(ld x hx).2] at *
      exact hB.le
    rcases lt_or_ge 2 x with hx'|hx'
    · simp only [C,(hd x hx').1,(hd x hx').2,zero_mul,abs_zero,add_zero]
      exact hB.le
    exact (ha ⟨hx,hx'⟩).trans (by linarith)
  exact ⟨C a + 1,hB,⟨f,deriv f,deriv (deriv f),d1,d2,
    fun x => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,
    ⟨1,one_pos,lo⟩,hi,
    fun x => (le_add_of_nonneg_right (abs_nonneg _)).trans (he x),
    fun x => (le_add_of_nonneg_left (abs_nonneg _)).trans (he x)⟩,ld⟩

theorem stack (b : Cutoff 1 B 2) (hb : ∀ x, x < 1 → b.first x = 0 ∧ b.second x = 0)
    (n : ℕ) : Nonempty (Cutoff ((n:ℝ)+1) B 2) := by
  induction n with
  | zero => simpa using (show Nonempty (Cutoff 1 B 2) from ⟨b⟩)
  | succ n ih =>
    rw [Nat.cast_succ]
    obtain ⟨p⟩ := ih
    refine ⟨⟨fun x => p.val (3*x) + b.val x, fun x => p.first (3*x)*3 + b.first x,
      fun x => p.second (3*x)*3*3 + b.second x, ?_,?_,?_,?_,?_,?_,?_⟩⟩
    · intro x
      have e : HasDerivAt (fun y : ℝ => 3*y) 3 x := by simpa using (hasDerivAt_id' x).const_mul 3
      exact ((p.d1 _).comp x e).fun_add (b.d1 x)
    · intro x
      have e : HasDerivAt (fun y : ℝ => 3*y) 3 x := by simpa using (hasDerivAt_id' x).const_mul 3
      exact (((p.d2 _).comp x e).mul_const 3).fun_add (b.d2 x)
    · intro x
      exact ⟨add_nonneg (p.bounds _).1 (b.bounds _).1,add_le_add (p.bounds _).2 (b.bounds _).2⟩
    · obtain ⟨u,hu,hu'⟩ := p.flat
      obtain ⟨v,hv,hv'⟩ := b.flat
      refine ⟨min (u/3) v,by positivity,fun x hx => ?_⟩
      dsimp only
      rw [hu' (3*x) (by linarith [(le_min_iff.mp hx).1]),hv' _ (le_min_iff.mp hx).2,zero_add]
    · intro x hx
      dsimp only
      rw [p.full (3*x) (by linarith),b.full _ hx]
    · intro x
      dsimp only
      rcases lt_or_ge x 1 with h|h
      · rw [(hb x h).1,add_zero,mul_assoc]
        exact p.small1 _
      rw [(p.full_derivs (by linarith : 2 < 3*x)).1,zero_mul,zero_add]
      exact b.small1 _
    · intro x
      dsimp only
      rcases lt_or_ge x 1 with h|h
      · rw [(hb x h).2,add_zero,show p.second (3*x)*3*3*x^2 = p.second (3*x)*(3*x)^2 by ring]
        exact p.small2 _
      rw [(p.full_derivs (by linarith : 2 < 3*x)).2,zero_mul,zero_mul,zero_add]
      exact b.small2 _

theorem exists_small {η R : ℝ} (hη : 0 < η) (hR : 0 < R) : Nonempty (Cutoff 1 η R) := by
  obtain ⟨B,hB,b,hb⟩ := start
  obtain ⟨n,hn⟩ := exists_nat_gt (B/η)
  obtain ⟨p⟩ := stack b hb n
  let A := (n:ℝ)+1
  let r := 2/R
  have hA : 0 < A := by unfold A; positivity
  have hr : 0 < r := by unfold r; positivity
  have hle : B/A ≤ η := (div_le_iff₀ hA).mpr (by
    unfold A; linarith [(div_lt_iff₀ hη).mp hn])
  have e (x : ℝ) : HasDerivAt (fun t => r*t) r x := by simpa using (hasDerivAt_id' x).const_mul r
  refine ⟨⟨fun x => p.val (r*x)/A,fun x => p.first (r*x)*r/A,fun x => p.second (r*x)*r*r/A,
    fun x => ((p.d1 _).comp x (e x)).div_const A,
    fun x => (((p.d2 _).comp x (e x)).mul_const r).div_const A,?_,?_,?_,?_,?_⟩⟩
  · exact fun x => ⟨div_nonneg (p.bounds _).1 hA.le,(div_le_iff₀ hA).mpr (by
      rw [one_mul]; exact (p.bounds _).2)⟩
  · obtain ⟨a,ha,ha'⟩ := p.flat
    refine ⟨a/r,div_pos ha hr,fun x hx => ?_⟩
    dsimp only
    rw [ha' (r*x) (by linarith [(le_div_iff₀ hr).mp hx]),zero_div]
  · intro x hx
    have ht : 2 ≤ r*x := by unfold r; rw [div_mul_eq_mul_div,le_div_iff₀ hR]; linarith
    dsimp only
    rw [p.full _ ht]
    exact div_self hA.ne'
  · intro x
    dsimp only
    rw [div_mul_eq_mul_div,mul_assoc,abs_div,abs_of_pos hA]
    exact (div_le_div_of_nonneg_right (p.small1 _) hA.le).trans hle
  · intro x
    dsimp only
    rw [div_mul_eq_mul_div,show p.second (r*x)*r*r*x^2 = p.second (r*x)*(r*x)^2 by ring,
      abs_div,abs_of_pos hA]
    exact (div_le_div_of_nonneg_right (p.small2 _) hA.le).trans hle

end Cutoff
end OneRound.Hardness
