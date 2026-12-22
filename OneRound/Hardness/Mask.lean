import OneRound.Hardness.Moments

/-! # Exact masking near the diagonal with a uniform diminishing returns bound -/

noncomputable section
namespace OneRound.Hardness
open Finset

variable {ι : Type} [Fintype ι] [Nonempty ι] {p : ι → ι} {η δ : ℝ}

def raw (p : ι → ι) (b x : ι → ℝ) := 1 + pair id b x - pair p x x

def coarse (δ : ℝ) (b x : ι → ℝ) :=
  1 + pair id b x - av x ^ 2 + δ*(4-av x ^ 2)

def masked (P : Cutoff 1 η δ) (p : ι → ι) (b x : ι → ℝ) :=
  coarse δ b x - P.val (spread x)*cov p x x

theorem masked_close (P : Cutoff 1 η δ) (hp : Function.Involutive p) (b x : ι → ℝ)
    (hx : cube x) (hd : 0 ≤ δ) :
    raw p b x + δ ≤ masked P p b x ∧ masked P p b x ≤ raw p b x + 5*δ := by
  have h1 : |av x| ≤ 1 := Law.abs_le _ hx
  have h2 : av x ^ 2 ≤ 1 := by nlinarith [abs_le.mp h1 |>.1,abs_le.mp h1 |>.2]
  have a : |(1-P.val (spread x))*cov p x x| ≤ δ := by
    rcases le_total δ (spread x) with h|h
    · simpa [P.full _ h] using hd
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (P.bounds _).2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (P.bounds _).1)).trans
      ((cov_diag hp x).trans h)
  rw [abs_le] at a
  have e : masked P p b x = raw p b x + δ*(4-av x^2) + (1-P.val (spread x))*cov p x x := by
    unfold masked coarse raw cov; ring
  rw [e]
  constructor <;> nlinarith [a.1,a.2,mul_le_mul_of_nonneg_left h2 hd,mul_nonneg hd (sq_nonneg (av x))]

def along (x u : ι → ℝ) (t : ℝ) := fun i => x i + t*u i

omit [Fintype ι] [Nonempty ι] in
@[simp] theorem along_zero (x u : ι → ℝ) : along x u 0 = x := by ext; simp [along]

theorem deriv_av (x u : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => av (along x u s)) (av u) t := by
  unfold along av
  simp only [Law.add,Law.scale]
  simpa using ((hasDerivAt_id' t).mul_const (av u)).const_add (av x)

theorem deriv_pair (p : ι → ι) (x u v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => pair p (along x u s) v) (pair p u v) t := by
  simp only [pair,along,av,add_mul,mul_assoc,Law.add,Law.scale]
  simpa [pair,av] using ((hasDerivAt_id' t).mul_const (pair p u v)).const_add (pair p x v)

theorem deriv_cov (p : ι → ι) (x u v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => cov p (along x u s) v) (cov p u v) t :=
  (deriv_pair p x u v t).fun_sub ((deriv_av x u t).mul_const (av v))

theorem deriv_diag (hp : Function.Involutive p) (x u : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => cov p (along x u s) (along x u s)) (2*cov p (along x u t) u) t := by
  have e (s : ℝ) : cov p (along x u s) (along x u s) =
      cov p (along x u s) x + s*cov p (along x u s) u := by
    unfold cov pair along av
    simp only [mul_add,mul_left_comm (x _ + _),Law.add,Law.scale]
    ring
  simp_rw [e]
  convert (deriv_cov p x u x t).fun_add
    ((hasDerivAt_id' t).fun_mul (deriv_cov p x u u t)) using 1
  rw [cov_symm hp u x]
  have a : cov p (along x u t) u = cov p x u + t*cov p u u := by
    unfold cov pair along av
    simp only [add_mul,mul_assoc,Law.add,Law.scale]
    ring
  linarith

def slope (P : Cutoff 1 η δ) (p : ι → ι) (b x u : ι → ℝ) :=
  pair id u b - 2*av x*av u - δ*(2*av x*av u) -
    (P.first (spread x)*(2*cov id x u)*cov p x x + P.val (spread x)*(2*cov p x u))

def mixed (P : Cutoff 1 η δ) (p : ι → ι) (x u v : ι → ℝ) :=
  -2*av v*av u - δ*(2*av v*av u) -
    ((P.second (spread x)*(2*cov id x v)*(2*cov id x u) + P.first (spread x)*(2*cov id v u))*cov p x x +
      P.first (spread x)*(2*cov id x u)*(2*cov p x v) +
      (P.first (spread x)*(2*cov id x v)*(2*cov p x u) + P.val (spread x)*(2*cov p v u)))

theorem deriv_mask (P : Cutoff 1 η δ) (hp : Function.Involutive p) (b x u : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => masked P p b (along x u s)) (slope P p b (along x u t) u) t := by
  have a := (deriv_av x u t).fun_pow 2
  have h : Function.Involutive (@id ι) := fun _ => rfl
  have e := (P.d1 _).comp t (deriv_diag h x u t)
  unfold masked coarse
  simp_rw [pair_symm h b]
  convert ((((deriv_pair id x u b t).const_add 1).fun_sub a).fun_add
    ((a.const_sub 4).const_mul δ)).fun_sub (e.fun_mul (deriv_diag hp x u t)) using 1
  simp only [slope,spread,Function.comp_apply]
  ring

theorem deriv_mixed (P : Cutoff 1 η δ) (hp : Function.Involutive p) (b x u v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => slope P p b (along x v s) u) (mixed P p (along x v t) u v) t := by
  have a := ((deriv_av x v t).const_mul 2).mul_const (av u)
  have e := deriv_diag (p := id) (fun _ => rfl) x v t
  have c := ((P.d2 _).comp t e).fun_mul ((deriv_cov id x v u t).const_mul 2)
  have d := ((P.d1 _).comp t e).fun_mul ((deriv_cov p x v u t).const_mul 2)
  convert (((a.const_sub (pair id u b)).fun_sub (a.const_mul δ)).fun_sub
    ((c.fun_mul (deriv_diag hp x v t)).fun_add d)) using 1
  simp only [mixed,spread,Function.comp_apply]
  ring

theorem mixed_nonpos (P : Cutoff 1 η δ) (hp : Function.Involutive p) (he : 7*η*dim ι ≤ δ)
    (x u v : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    mixed P p x u v ≤ 0 := by
  let q := spread x
  let z := dim ι * (av v * av u)
  have hn : 0 ≤ z := mul_nonneg (dim_pos ι).le (mul_nonneg (av_nonneg hv) (av_nonneg hu))
  have hq := spread_nonneg x
  have e (a : ℝ) (ha : |a| ≤ spread x*z) : |P.first (spread x)*a| ≤ η*z := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans
    rw [← mul_assoc,← abs_of_nonneg hq,← abs_mul]
    simpa [abs_of_nonneg hq] using mul_le_mul_of_nonneg_right (P.small1 (spread x)) hn
  have c := cov_diag hp x
  have a := abs_le.mp (e _ (cov_prod id p x hv hu))
  have b := abs_le.mp (e _ (by
    rw [abs_mul]
    exact mul_le_mul c (cov_bound id hv hu) (abs_nonneg _) hq :
    |cov p x x * cov id v u| ≤ spread x*z))
  have a' := abs_le.mp (e _ (cov_prod p id x hv hu))
  have h2 : |P.second (spread x)*(cov id x v * cov id x u * cov p x x)| ≤ η*z := by
    rw [abs_mul,abs_mul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (cov_prod id id x hv hu) c
      (abs_nonneg _) (mul_nonneg hq hn)) (abs_nonneg _)).trans
    have t := mul_le_mul_of_nonneg_right (P.small2 (spread x)) hn
    rw [abs_mul,abs_of_nonneg (sq_nonneg (spread x))] at t
    linarith only [t]
  have h3 : 0 ≤ P.val (spread x)*pair p v u := mul_nonneg (P.bounds _).1 (pair_nn p hv hu)
  have h4 := mul_le_mul_of_nonneg_right (P.bounds (spread x)).2 (mul_nonneg (av_nonneg hv) (av_nonneg hu))
  have h5 := mul_le_mul_of_nonneg_right he (mul_nonneg (av_nonneg hv) (av_nonneg hu))
  have h6 := (abs_le.mp h2).1
  unfold z at a b a' h6
  unfold mixed
  rw [show cov p v u = pair p v u - av v * av u from rfl]
  linarith only [a.1,a'.1,b.1,h6,h3,h4,h5]

theorem mask_dr (P : Cutoff 1 η δ) (hp : Function.Involutive p) (he : 7*η*dim ι ≤ δ)
    (b x u v : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    masked P p b (along (along x v 1) u 1) - masked P p b (along x v 1) ≤
    masked P p b (along x u 1) - masked P p b x := by
  have h (y : ι → ℝ) : Antitone (fun s => slope P p b (along y v s) u) := by
    apply antitone_of_deriv_nonpos
    · exact fun t => (deriv_mixed P hp b y u v t).differentiableAt
    intro t
    rw [(deriv_mixed P hp b y u v t).deriv]
    exact mixed_nonpos P hp he _ _ _ hu hv
  have hm : Monotone (fun s => masked P p b (along x u s) -
      masked P p b (along (along x v 1) u s)) := by
    have a (t : ℝ) := (deriv_mask P hp b x u t).fun_sub (deriv_mask P hp b (along x v 1) u t)
    apply monotone_of_deriv_nonneg (fun t => (a t).differentiableAt)
    intro t
    rw [(a t).deriv,sub_nonneg]
    have ha := h (along x u t) (show (0:ℝ) ≤ 1 by norm_num)
    dsimp only at ha
    rw [along_zero,show along (along x u t) v 1 = along (along x v 1) u t by ext; unfold along; ring] at ha
    exact ha
  have H := hm zero_le_one
  simp only [along_zero] at H
  linarith

end OneRound.Hardness
