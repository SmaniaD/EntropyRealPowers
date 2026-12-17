import EntropyRealPowers.Schwarzian
import Mathlib.Analysis.Convex.Deriv

/-!
# Tangents and chords for a map with nonnegative Schwarzian

We prove Lemma 9.1 for either orientation of the map and either order
of the two points. We use the concavity of `U = 1 / √|G'|`. The tangent
and the chord to `U` bound it from above and below. For each bound we
apply the Cauchy mean value theorem with the primitive of the reciprocal
square of the appropriate affine function.

The two tangent factors in opposite directions have product at least
one. Expanding this product gives the inequality for nonlinearities.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- Half the logarithmic derivative of the derivative, denoted by
`k_G` in the article. -/
def halfN (G : ℝ → ℝ) (x : ℝ) : ℝ := nonlinearity G x / 2

/-- The tangent to `1 / √|G'|` at `u`, evaluated at `v` and divided by
its value at `u`. -/
def tangentFactor (G : ℝ → ℝ) (u v : ℝ) := 1 - (v - u) * halfN G u

/-- We multiply the chord inequalities by the length of the interval
so that they hold also for equal endpoints. -/
structure TangentBounds (G : ℝ → ℝ) (u v : ℝ) : Prop where
  pos : 0 < tangentFactor G u v
  deriv_le : |deriv G u| / tangentFactor G u v ^ 2 ≤ |deriv G v|
  chord_lower : |deriv G u| * |v - u| / tangentFactor G u v ≤ |G v - G u|
  chord_upper : |G v - G u| ≤ |v - u| * Real.sqrt |deriv G u * deriv G v|
  halfN_le : u < v → halfN G u / tangentFactor G u v ≤ halfN G v

variable {G : ℝ → ℝ} {u v x t A B : ℝ}

theorem inverseRootDeriv_pos (G : ℝ → ℝ) (x : ℝ) : 0 < inverseRootDeriv G x :=
  Real.exp_pos _

theorem abs_deriv_mul_inverseRootDeriv_sq (hd : deriv G x ≠ 0) :
    |deriv G x| * inverseRootDeriv G x ^ 2 = 1 := by
  rw [inverseRootDeriv, pow_two, ← Real.exp_add,
    show -Real.log (deriv G x) / 2 + -Real.log (deriv G x) / 2 =
      -Real.log (deriv G x) by ring,
    Real.exp_neg, Real.exp_log_eq_abs hd, mul_inv_cancel₀ (abs_pos.mpr hd).ne']

/-- The sign of the Schwarzian makes the inverse square root concave.
Only smoothness at individual points of the closed segment is used. -/
theorem inverseRootDeriv_concave {I : Set ℝ} (hI : Convex ℝ I)
    (h : ∀ z ∈ I, ContDiffAt ℝ 3 G z ∧ deriv G z ≠ 0 ∧ 0 ≤ schwarzian G z) :
    ConcaveOn ℝ I (inverseRootDeriv G) := by
  apply concaveOn_of_deriv2_nonpos' hI
  · intro z hz
    exact (inverseRootDeriv_hasDerivAt (h z hz).1 (h z hz).2.1).differentiableAt.differentiableWithinAt
  · intro z hz
    exact (inverseRootDeriv_second (h z hz).1 (h z hz).2.1).differentiableAt.differentiableWithinAt
  · intro z hz
    obtain ⟨hf, hd, hs⟩ := h z hz
    change deriv (deriv (inverseRootDeriv G)) z ≤ 0
    rw [(inverseRootDeriv_second hf hd).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inverseRootDeriv_pos G z).le) hs)
      (by norm_num)

/-- The tangent inequality with no order restriction on the endpoints. -/
theorem inverseRootDeriv_le_tangent {I : Set ℝ} (hI : ConcaveOn ℝ I (inverseRootDeriv G))
    (hu : u ∈ I) (hv : v ∈ I) (hc : ContDiffAt ℝ 3 G u) (hd : deriv G u ≠ 0) :
    inverseRootDeriv G v ≤ inverseRootDeriv G u * tangentFactor G u v := by
  have h := inverseRootDeriv_hasDerivAt hc hd
  have hs : inverseRootDeriv G v - inverseRootDeriv G u ≤
      deriv (inverseRootDeriv G) u * (v-u) := by
    rcases lt_trichotomy u v with hlt | heq | hgt
    · have hs := hI.slope_le_deriv hu hv hlt h.differentiableAt
      rw [slope_def_field] at hs
      exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hs
    · simp [heq]
    · have hs := hI.deriv_le_slope hv hu hgt h.differentiableAt
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hs
      linarith
  rw [h.deriv] at hs
  unfold tangentFactor halfN
  linarith

/-- The product of the forward and backward tangent factors is at
least one. The factor at either end is positive. -/
theorem tangentFactor_pair
    (h : ∀ z ∈ uIcc u v, ContDiffAt ℝ 3 G z ∧ deriv G z ≠ 0 ∧ 0 ≤ schwarzian G z) :
    0 < tangentFactor G u v ∧ 1 ≤ tangentFactor G u v * tangentFactor G v u := by
  have hU := inverseRootDeriv_concave (convex_uIcc u v) h
  have hu := h u left_mem_uIcc
  have hv := h v right_mem_uIcc
  have h₁ := inverseRootDeriv_le_tangent hU left_mem_uIcc right_mem_uIcc hu.1 hu.2.1
  have h₂ := inverseRootDeriv_le_tangent hU right_mem_uIcc left_mem_uIcc hv.1 hv.2.1
  have hup := inverseRootDeriv_pos G u
  have hvp := inverseRootDeriv_pos G v
  have hp := pos_of_mul_pos_right (hvp.trans_le h₁) hup.le
  refine ⟨hp, (mul_le_mul_iff_right₀ hvp).mp ?_⟩
  rw [mul_one, mul_comm (tangentFactor G u v), ← mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ hp.le)

theorem halfN_le_of_tangentFactor_pair
    (hp : 0 < tangentFactor G u v) (h : 1 ≤ tangentFactor G u v * tangentFactor G v u)
    (huv : u < v) : halfN G u / tangentFactor G u v ≤ halfN G v := by
  rw [div_le_iff₀ hp]
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr huv)).mp
  unfold tangentFactor at *
  linarith

/-- Write the points of the segment in their affine parameter. This
parameter always increases from zero to one, even when `v < u`. -/
private theorem affine_mem (u v : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    u + t * (v - u) ∈ uIcc u v := by
  have h := (convex_uIcc (𝕜 := ℝ) u v) left_mem_uIcc right_mem_uIcc
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [smul_eq_mul, smul_eq_mul, show (1-t)*u + t*v = u + t*(v-u) by ring] at h
  exact h

private theorem affine_pos (hA : 0 < A) (hB : 0 < B) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < A + t * (B - A) :=
  (lt_min hA hB).trans_le (affine_mem A B ht).1

/-- A positive affine function has reciprocal square proportional to
the derivative of a fractional linear function. -/
private theorem mobius_primitive (h : 0 < A + t * (B-A)) :
    HasDerivAt (fun r ↦ r / (A + r * (B-A))) (A / (A + t * (B-A)) ^ 2) t := by
  convert (hasDerivAt_id' t).div
    (((hasDerivAt_id' t).mul_const (B-A)).const_add A) h.ne' using 1
  ring

/-- Cauchy's mean value theorem gives an exact chord formula for any
positive endpoints `A,B` of a comparison line. It avoids an integral
and does not require choosing a sign for `G'`. -/
private theorem chord_formula (h : ∀ z ∈ uIcc u v, DifferentiableAt ℝ G z)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ t ∈ Ioo (0 : ℝ) 1, |G v - G u| * (A * B) =
      |v - u| * (|deriv G (u + t * (v-u))| * (A + t * (B-A)) ^ 2) := by
  let F := fun t ↦ G (u + t * (v-u))
  let P := fun t ↦ t / (A + t * (B-A))
  have hF (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F (deriv G (u + r * (v-u)) * (v-u)) r := by
    have hL := ((hasDerivAt_id' r).mul_const (v-u)).const_add u
    rw [one_mul] at hL
    exact (h _ (affine_mem _ _ hr)).hasDerivAt.comp r hL
  have hP (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt P (A / (A + r * (B-A)) ^ 2) r :=
    mobius_primitive (affine_pos hA hB hr)
  obtain ⟨t, ht, he⟩ := exists_ratio_deriv_eq_ratio_slope F zero_lt_one
    (fun r hr ↦ (hF r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hF r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt)
    P (fun r hr ↦ (hP r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hP r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt)
  have ht' := Ioo_subset_Icc_self ht
  have hp := affine_pos hA hB ht'
  rw [(hF t ht').deriv, (hP t ht').deriv,
    show P 1 = 1 / B by simp [P], show P 0 = 0 by simp [P],
    show F 1 = G v by simp [F], show F 0 = G u by simp [F], sub_zero] at he
  have he' := congrArg abs he
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos zero_lt_one hB),
    abs_of_pos (div_pos hA (sq_pos_of_pos hp))] at he'
  refine ⟨t, ht, ?_⟩
  field_simp at he'
  linarith only [he']

/-- Evaluate the tangent bound for U at v. Both values of U are
positive. Squaring and using U² |G′| = 1 turns the upper bound on U(v)
into a lower bound on the absolute derivative at v. -/
theorem tangent_deriv_le
    (h : ∀ z ∈ uIcc u v, ContDiffAt ℝ 3 G z ∧ deriv G z ≠ 0 ∧ 0 ≤ schwarzian G z) :
    |deriv G u| / tangentFactor G u v ^ 2 ≤ |deriv G v| := by
  have hu := h u left_mem_uIcc
  have hv := h v right_mem_uIcc
  have hp := (tangentFactor_pair h).1
  have hU := inverseRootDeriv_concave (convex_uIcc u v) h
  have h₁ := inverseRootDeriv_le_tangent hU left_mem_uIcc right_mem_uIcc hu.1 hu.2.1
  have hup := inverseRootDeriv_pos G u
  have hvp := inverseRootDeriv_pos G v
  rw [div_le_iff₀ (sq_pos_of_pos hp)]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hup)).mp
  rw [abs_deriv_mul_inverseRootDeriv_sq hu.2.1, mul_assoc, mul_comm (tangentFactor G u v ^ 2),
    ← mul_pow]
  exact (abs_deriv_mul_inverseRootDeriv_sq hv.2.1).symm.le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hvp.le h₁ 2) (abs_nonneg _))

/-- Use the chord joining the two endpoint values of U. Concavity
puts this affine function below U at the point supplied by the mean value
theorem. Its two endpoint factors give the geometric mean of |G′|. -/
theorem tangent_chord_upper
    (h : ∀ z ∈ uIcc u v, ContDiffAt ℝ 3 G z ∧ deriv G z ≠ 0 ∧ 0 ≤ schwarzian G z) :
    |G v - G u| ≤ |v - u| * Real.sqrt |deriv G u * deriv G v| := by
  have hu := inverseRootDeriv_pos G u
  have hv := inverseRootDeriv_pos G v
  have hU := inverseRootDeriv_concave (convex_uIcc u v) h
  have hdiff (z : ℝ) (hz : z ∈ uIcc u v) := (h z hz).1.differentiableAt (by norm_num)
  obtain ⟨t, ht, he⟩ := chord_formula hdiff hu hv
  have ht' := Ioo_subset_Icc_self ht
  have hline := hU.2 left_mem_uIcc right_mem_uIcc (sub_nonneg.mpr ht'.2) ht'.1
    (sub_add_cancel 1 t)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (1 - t) * u + t * v = u + t * (v-u) by ring,
    show (1 - t) * inverseRootDeriv G u + t * inverseRootDeriv G v =
      inverseRootDeriv G u + t * (inverseRootDeriv G v - inverseRootDeriv G u) by ring] at hline
  have hs : Real.sqrt |deriv G u * deriv G v| *
      (inverseRootDeriv G u * inverseRootDeriv G v) = 1 := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (mul_pos hu hv).le) zero_le_one).mp
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), abs_mul, mul_pow, mul_mul_mul_comm,
      abs_deriv_mul_inverseRootDeriv_sq (h u left_mem_uIcc).2.1,
      abs_deriv_mul_inverseRootDeriv_sq (h v right_mem_uIcc).2.1, one_mul, one_pow]
  apply (mul_le_mul_iff_left₀ (mul_pos hu hv)).mp
  rw [he, mul_assoc _ (Real.sqrt _) _, hs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (affine_pos hu hv ht').le hline 2) (abs_nonneg _)).trans_eq
      (abs_deriv_mul_inverseRootDeriv_sq (h _ (affine_mem u v ht')).2.1)

/-- This time use the tangent at u. It lies above U, so the
inequality for the reciprocal square goes in the opposite direction.
Positivity of the tangent factor permits division even when v < u. -/
theorem tangent_chord_lower
    (h : ∀ z ∈ uIcc u v, ContDiffAt ℝ 3 G z ∧ deriv G z ≠ 0 ∧ 0 ≤ schwarzian G z) :
    |deriv G u| * |v - u| / tangentFactor G u v ≤ |G v - G u| := by
  have hu := inverseRootDeriv_pos G u
  have hp := (tangentFactor_pair h).1
  have hU := inverseRootDeriv_concave (convex_uIcc u v) h
  have hdiff (z : ℝ) (hz : z ∈ uIcc u v) := (h z hz).1.differentiableAt (by norm_num)
  obtain ⟨t, ht, he⟩ := chord_formula hdiff hu (mul_pos hu hp)
  have ht' := Ioo_subset_Icc_self ht
  have hx := affine_mem u v ht'
  have hline := inverseRootDeriv_le_tangent hU left_mem_uIcc hx
    (h u left_mem_uIcc).1 (h u left_mem_uIcc).2.1
  have heq : inverseRootDeriv G u * tangentFactor G u (u + t * (v-u)) =
      inverseRootDeriv G u + t * (inverseRootDeriv G u * tangentFactor G u v -
        inverseRootDeriv G u) := by
    unfold tangentFactor
    ring
  rw [heq] at hline
  have hl := pow_le_pow_left₀ (inverseRootDeriv_pos G _).le hline 2
  have h₁ := mul_le_mul_of_nonneg_left hl (abs_nonneg (deriv G (u + t * (v-u))))
  rw [abs_deriv_mul_inverseRootDeriv_sq (h _ hx).2.1] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (v-u))
  rw [← he, mul_one] at h₂
  rw [div_le_iff₀ hp]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hu)).mp
  calc
    _ = |v-u| * (|deriv G u| * inverseRootDeriv G u ^ 2) := by ring
    _ = |v-u| := by rw [abs_deriv_mul_inverseRootDeriv_sq (h u left_mem_uIcc).2.1, mul_one]
    _ ≤ _ := h₂.trans_eq (by ring)

/-- Lemma 9.1. The hypotheses on the closed segment can be obtained
by restriction from any interval on which the inverse branch is regular. -/
theorem tangent_bounds
    (h : ∀ z ∈ uIcc u v, ContDiffAt ℝ 3 G z ∧ deriv G z ≠ 0 ∧ 0 ≤ schwarzian G z) :
    TangentBounds G u v := by
  obtain ⟨hp, hpair⟩ := tangentFactor_pair h
  exact ⟨hp, tangent_deriv_le h, tangent_chord_lower h, tangent_chord_upper h,
    halfN_le_of_tangentFactor_pair hp hpair⟩

/-- The two absolute slope estimates in the notation of the article. -/
theorem TangentBounds.chord (h : TangentBounds G u v) (hne : v ≠ u) :
    |deriv G u| / tangentFactor G u v ≤ |G v - G u| / |v - u| ∧
    |G v - G u| / |v - u| ≤ Real.sqrt |deriv G u * deriv G v| := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [le_div_iff₀ hp, div_le_iff₀ hp, div_mul_eq_mul_div,
    mul_comm (Real.sqrt _)]
  exact ⟨h.chord_lower, h.chord_upper⟩

end RealPowers
