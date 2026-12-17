import EntropyRealPowers.ScalarEndpoints
import Mathlib.Analysis.Convex.Deriv

/-!
# The final inequality in two variables

We fix the reciprocal critical order `α`. Our goal is to reduce positivity
on an interval in the variable `U` to positivity at its endpoints. There
are two minima in the formula. The minimum in `ε` is concave by itself.
For the other one, each choice is added to the entire expression before
checking concavity. This lets the negative second derivative of `log U`
compensate for the exponential and the positive quadratic terms.
-/

noncomputable section

namespace RealPowers.Last

open Real Set Filter Topology

/-- A convenient second derivative test when the two derivatives have
already been computed on the whole interval, including the endpoints. -/
theorem concave_of_derivatives {s : Set ℝ} (hs : Convex ℝ s)
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hd : ∀ x ∈ s, HasDerivAt f' (f'' x) x)
    (hn : ∀ x ∈ s, f'' x ≤ 0) : ConcaveOn ℝ s f := by
  have hdd : ∀ x ∈ interior s, HasDerivAt (deriv f) (f'' x) x := by
    intro x hx
    apply (hd x (interior_subset hx)).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact (hf y hy).deriv
  refine concaveOn_of_deriv2_nonpos hs
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hdd x hx).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  change deriv (deriv f) x ≤ 0
  rw [(hdd x hx).deriv]
  exact hn x (interior_subset hx)

/-- A common interval for the estimates of second derivatives. -/
def domain : Set ℝ := Icc 0.48 1.28

theorem domain_convex : Convex ℝ domain := convex_Icc _ _

theorem poly_pos {U : ℝ} (h : U ∈ domain) : 0 < poly U := by
  unfold poly
  nlinarith only [h.2, sq_nonneg U]

theorem hasDerivAt_poly (u : ℝ) : HasDerivAt poly (-0.5 + 0.018 * u) u := by
  apply (((hasDerivAt_id' u).div_const 2).const_sub 1 |>.add
    ((hasDerivAt_pow 2 u).const_mul (0.009 : ℝ))).congr_deriv
  norm_num
  ring

/-- The logarithm of `poly` is concave because `poly'' * poly < (poly')²`. -/
theorem log_poly_concave : ConcaveOn ℝ domain (fun U => log (poly U)) := by
  let d (u : ℝ) := -0.5 + 0.018 * u
  refine concave_of_derivatives domain_convex
    (f' := fun u => d u / poly u)
    (f'' := fun u => (0.018 * poly u - d u * d u) / (poly u) ^ 2) ?_ ?_ ?_
  · exact fun u hu => (hasDerivAt_poly u).log (poly_pos hu).ne'
  · intro u hu
    have hd : HasDerivAt d 0.018 u := by
      apply (((hasDerivAt_id' u).const_mul (0.018 : ℝ)).const_add (-0.5 : ℝ)).congr_deriv
      ring
    exact hd.div (hasDerivAt_poly u) (poly_pos hu).ne'
  · intro u hu
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    dsimp only [d, poly]
    nlinarith only [hu.2, sq_nonneg u]

/-- After separating the two concave terms, the other terms all have
this form. Neither the constant nor the linear coefficient needs a bound. -/
def curve (a b c d e u : ℝ) : ℝ :=
  a + b * u + c * u ^ 2 + d * log u + e * exp (-1 - u)

theorem curve_concave {a b c d e : ℝ}
    (hc : c ≤ 0.091) (hd : 0.65 ≤ d) (he : e ≤ 0.43) :
    ConcaveOn ℝ domain (curve a b c d e) := by
  refine concave_of_derivatives domain_convex
    (f' := fun u => b + 2 * c * u + d / u - e * exp (-1 - u))
    (f'' := fun u => 2 * c - d / u ^ 2 + e * exp (-1 - u)) ?_ ?_ ?_
  · intro u hu
    have hu' : 0 < u := by linarith only [hu.1]
    have hi := hasDerivAt_id' u
    apply (((((hi.const_mul b).const_add a).add ((hasDerivAt_pow 2 u).const_mul c)).add
      ((hi.log hu'.ne').const_mul d)).add ((hi.const_sub (-1)).exp.const_mul e)).congr_deriv
    norm_num
    ring
  · intro u hu
    have hu' : 0 < u := by linarith only [hu.1]
    have hi := hasDerivAt_id' u
    apply ((((hi.const_mul (2 * c)).const_add b).add
      ((hasDerivAt_const u d).div hi hu'.ne')).sub
      ((hi.const_sub (-1)).exp.const_mul e)).congr_deriv
    ring
  · intro u hu
    have hu' : 0 < u := by linarith only [hu.1]
    have hlog : 0.39 ≤ d / u ^ 2 := by
      apply (le_div_iff₀ (by positivity : 0 < u ^ 2)).mpr
      nlinarith only [hd, pow_le_pow_left₀ hu'.le hu.2 2]
    have hexp : exp (-1 - u) < 0.23 := by
      apply lt_of_le_of_lt (Real.exp_le_exp.mpr (show -1 - u ≤ -1.48 by linarith only [hu.1]))
      apply Numerics.exp_upper (-3) <;> norm_num [Numerics.lower, Numerics.series]
    have he' := mul_le_mul_of_nonneg_right he (exp_pos (-1 - u)).le
    linarith only [hc, hlog, hexp, he']

/-- The piecewise correction to the linear term is a minimum of two
affine functions. -/
theorem ε_concave (q : Weights) : ConcaveOn ℝ domain (ε q) := by
  by_cases h : q.η = 0
  · exact (concaveOn_const (0 : ℝ) domain_convex).congr (fun _ _ => by simp [ε, h])
  have hlin : ConcaveOn ℝ domain (fun u => (1 - u) / 2) := by
    refine ⟨domain_convex, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    linarith only [hab]
  have hmin := (concaveOn_const ((1 : ℝ) / 8) domain_convex).inf hlin
  exact hmin.congr (fun u _ => by simp [ε, h])

/-- Only three extra inequalities on the weights enter the second
derivative argument. -/
structure CurvatureBounds (q : Weights) extends Admissible q where
  sum_le : q.b + q.r + q.η ≤ 1
  r_le : q.r ≤ 0.43
  log_ge : 0.65 ≤ 1 + q.e - q.η

theorem curvature₁ : CurvatureBounds row₁ := by
  exact ⟨admissible₁, by norm_num [row₁], by norm_num [row₁], by norm_num [Weights.e, row₁]⟩

theorem curvature₂ : CurvatureBounds row₂ := by
  exact ⟨admissible₂, by norm_num [row₂], by norm_num [row₂], by norm_num [Weights.e, row₂]⟩

/-- Replace the gain by one of its possible expressions. -/
def withGain (q : Weights) (C : ℝ) (i : Range) (α : ℝ) (g : ℝ → ℝ) (U : ℝ) : ℝ :=
  B q C U - D₀ q i + q.r * g U - (q.η + (1 - q.η / 2) * U) * α
    + (0.041 * (2 - q.η) * U ^ 2 + ε q U * q.η - D₁ q i) * α ^ 2

/-- A single second derivative estimate applies to all three choices of
the gain. In the low range we keep the maximum fixed while varying `U`. -/
theorem withGain_concave {q : Weights} (hq : CurvatureBounds q)
    (C : ℝ) (i : Range) {α : ℝ} (hα : α ^ 2 ≤ 1)
    {g : ℝ → ℝ} (a b c e : ℝ) (hc : c ≤ 0) (he : e ≤ 1)
    (h : ∀ u, g u = a + b * u + c * u ^ 2 + e * exp (-1 - u)) :
    ConcaveOn ℝ domain (withGain q C i α g) := by
  have hr := (hq.b_pos.trans hq.br).le
  -- Collect the constant, linear and quadratic coefficients in U.
  let A := C - q.r - D₀ q i + q.r * a - q.η * α - D₁ q i * α ^ 2
  let A₁ := -q.r + q.r * b - (1 - q.η / 2) * α
  let A₂ := 0.0089 * (q.b + q.r + q.η) + q.r * c + 0.041 * (2 - q.η) * α ^ 2
  have hA₂ : A₂ ≤ 0.091 := by
    dsimp only [A₂]
    linarith only [hq.sum_le, mul_nonpos_of_nonneg_of_nonpos hr hc,
      mul_nonneg hq.η_nonneg (sq_nonneg α), hα]
  have hE : q.r * e ≤ 0.43 := by
    linarith only [mul_le_mul_of_nonneg_left he hr, hq.r_le]
  have hcurve := curve_concave (a := A) (b := A₁) hA₂ hq.log_ge hE
  have hp := log_poly_concave.smul hq.a_pos.le
  have hε := (ε_concave q).smul (mul_nonneg hq.η_nonneg (sq_nonneg α))
  apply ((hcurve.add hp).add hε).congr
  intro u hu
  simp only [Pi.add_apply, smul_eq_mul, curve, withGain, B, A, A₁, A₂, h]
  ring

/-- The minimum of the two low range expressions is concave since its
coefficient `r` is positive. In the high range there is just one choice. -/
theorem scalar_concave {q : Weights} (hq : CurvatureBounds q)
    (C : ℝ) (i : Range) {α : ℝ} (hα : α ^ 2 ≤ 1) :
    ConcaveOn ℝ domain (scalar q C i α) := by
  cases i with
  | high =>
    exact withGain_concave hq C .high hα (g := fun u => G₀ q (α ^ 2) u .high)
      (0.46 * α ^ 2) 0 0 1 le_rfl le_rfl (by intro u; simp [G₀])
  | low =>
    have h₁ := withGain_concave hq C .low hα (g := fun _ => 0.384)
      0.384 0 0 0 le_rfl zero_le_one (by intro u; simp)
    have h₂ := withGain_concave hq C .low hα
      (g := fun u => 0.61 * α ^ 2 + P₀ q (α ^ 2) u)
      (0.61 * α ^ 2) (-0.26 * max 0 (1 - (1 + 2.4 * α ^ 2) * q.X₀))
      (-0.012) 1 (by norm_num) le_rfl (by intro u; unfold P₀; ring)
    apply (h₁.inf h₂).congr
    intro u hu
    have hr := (hq.b_pos.trans hq.br).le
    simp only [Pi.inf_apply, scalar, withGain, G₀]
    rcases le_total 0.384 (0.61 * α ^ 2 + P₀ q (α ^ 2) u) with h | h
    · rw [min_eq_left h, min_eq_left]
      linarith only [mul_le_mul_of_nonneg_left h hr]
    · rw [min_eq_right h, min_eq_right]
      linarith only [mul_le_mul_of_nonneg_left h hr]

/-- The three rows of the endpoint argument, including the range
condition on the square of the reciprocal critical order. Both low range
choices are allowed at `U = 0.93`. -/
inductive Choice (α U : ℝ) : Weights → ℝ → Range → Prop
  | first (hw : α ^ 2 ≤ 9 / 16) (hu : U ∈ Icc 0.48 0.93) :
      Choice α U row₁ 2.8968 .low
  | second (hw : α ^ 2 ≤ 9 / 16) (hu : U ∈ Icc 0.93 1.28) :
      Choice α U row₂ 2.8676 .low
  | high (hw : 9 / 16 < α ^ 2) (hu : U ∈ Icc 0.48 0.89) :
      Choice α U row₁ 2.8968 .high

theorem Choice.admissible {α U C : ℝ} {q : Weights} {i : Range}
    (h : Choice α U q C i) : Admissible q := by
  cases h <;> first | exact admissible₁ | exact admissible₂

theorem Choice.constant {α U C : ℝ} {q : Weights} {i : Range}
    (h : Choice α U q C i) : C ≤ q.logC := by
  cases h <;> first | exact logC₁ | exact logC₂

theorem Choice.mem_domain {α U C : ℝ} {q : Weights} {i : Range}
    (h : Choice α U q C i) : U ∈ domain := by
  cases h with
  | first _ hu => exact ⟨hu.1, hu.2.trans (by norm_num)⟩
  | second _ hu => exact ⟨le_trans (by norm_num) hu.1, hu.2⟩
  | high _ hu => exact ⟨hu.1, hu.2.trans (by norm_num)⟩

/-- Passing from the two endpoints to the interval. -/
theorem positive_between {f : ℝ → ℝ} (hf : ConcaveOn ℝ domain f)
    {a b u : ℝ} (ha : a ∈ domain) (hb : b ∈ domain)
    (hfa : 0 < f a) (hfb : 0 < f b) (hu : u ∈ Icc a b) : 0 < f u := by
  have hseg : u ∈ segment ℝ a b := by
    rw [segment_eq_Icc (hu.1.trans hu.2)]
    exact hu
  exact (lt_min hfa hfb).trans_le (hf.min_le_of_mem_segment ha hb hseg)

/-- **The final inequality in two variables** (Lemma 21.3).
The three cases use the same second derivative estimate. The fourteen
strict endpoint inequalities were proved separately in `ScalarEndpoints`. -/
theorem scalar_pos {α U C : ℝ} {q : Weights} {i : Range} (hα : 0 < α) (hα' : α < 1)
    (h : Choice α U q C i) : 0 < scalar q C i α U := by
  have hsq : α ^ 2 ≤ 1 := by nlinarith
  cases h with
  | first _ hu =>
    exact positive_between (scalar_concave curvature₁ _ _ hsq)
      (by norm_num [domain]) (by norm_num [domain]) (scalar₁_048 α) (scalar₁_093 α) hu
  | second _ hu =>
    exact positive_between (scalar_concave curvature₂ _ _ hsq)
      (by norm_num [domain]) (by norm_num [domain]) (scalar₂_093 α) (scalar₂_128 α) hu
  | high _ hu =>
    exact positive_between (scalar_concave curvature₁ _ _ hsq)
      (by norm_num [domain]) (by norm_num [domain]) (scalar₁_high_048 α) (scalar₁_high_089 α) hu

end RealPowers.Last
