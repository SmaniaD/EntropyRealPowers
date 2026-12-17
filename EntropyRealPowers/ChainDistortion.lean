import EntropyRealPowers.Orientation

/-!
# Distortion on adjacent intervals

To compare the three distortions it is enough to use the tangent
estimate twice at the common endpoint b, once towards a and once
towards c. The two terms containing the nonlinearity cancel. This
proves the adjacent interval inequality without taking a mixed
derivative or passing to a limit on the diagonal.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

open Real

variable {D : Model} {V C R N : Word} {a b c r s t u x y z : ℝ} {m : ℕ}

/-- The distortion of the increasing ordinary inverse on [a,b]. -/
def distortion (D : Model) (V : Word) (a b : ℝ) :=
  (b-a)*sqrt (D.Pval V a * D.Pval V b) / (D.g V b - D.g V a)

/-- The chord estimate gives the lower bound on the distortion. -/
theorem distortion_ge_one (ha : D.Domain V a) (hb : D.Domain V b)
    (ho : orientation V = 1) (hab : a < b) : 1 ≤ D.distortion V a b := by
  have h := (ha.tangent hb).chord_upper
  have hlt := D.g_strictMono ho ha hb hab
  have hp := ha.orientation_pos.mpr ho
  have hp' := hb.orientation_pos.mpr ho
  rw [ha.deriv_g,hb.deriv_g,abs_of_pos (mul_pos hp hp'),
    abs_of_pos (sub_pos.mpr hlt),abs_of_pos (sub_pos.mpr hab)] at h
  rw [distortion,le_div_iff₀ (sub_pos.mpr hlt),one_mul]
  exact h

/-- The lower chord estimate from the right endpoint, with the
positive denominator moved to the other side. -/
theorem chord_from_right (ha : D.Domain V a) (hb : D.Domain V b)
    (ho : orientation V = 1) (hab : a < b) :
    D.Pval V b * (b-a) ≤ (D.g V b - D.g V a) * (1+(b-a)*halfN (D.g V) b) := by
  have h := hb.tangent ha
  have ht := (div_le_iff₀ h.pos).mp h.chord_lower
  have hlt := D.g_strictMono ho ha hb hab
  rw [hb.deriv_g,abs_of_pos (hb.orientation_pos.mpr ho),abs_sub_comm a b,
    abs_sub_comm (D.g V a) (D.g V b),abs_of_pos (sub_pos.mpr hlt),
    abs_of_pos (sub_pos.mpr hab),tangentFactor] at ht
  linarith only [ht]

/-- Clearing the adjacent distortion inequality leaves just this
comparison of lengths and a single derivative. We will reuse this
form in the induction over the first meetings. -/
theorem adjacent_chords (ha : D.Domain V a) (hb : D.Domain V b) (hc : D.Domain V c)
    (ho : orientation V = 1) (hab : a < b) (hbc : b < c) :
    D.Pval V b * (b-a) * (c-b) * (D.g V c-D.g V a) ≤
      (c-a)*(D.g V b-D.g V a)*(D.g V c-D.g V b) := by
  have h₁ := chord_from_right ha hb ho hab
  have h := hb.tangent hc
  have h₂ := (div_le_iff₀ h.pos).mp h.chord_lower
  have hlt := D.g_strictMono ho ha hb hab
  have hlt' := D.g_strictMono ho hb hc hbc
  rw [hb.deriv_g,abs_of_pos (hb.orientation_pos.mpr ho),
    abs_of_pos (sub_pos.mpr hlt'),abs_of_pos (sub_pos.mpr hbc),tangentFactor] at h₂
  linarith only [mul_le_mul_of_nonneg_right h₁
    (mul_nonneg (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr hlt'.le)),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hlt.le))]

/-- Lemma 17.2. Adjacent distortions multiply to at most the
distortion on the full interval. -/
theorem adjacent_distortion (ha : D.Domain V a) (hb : D.Domain V b) (hc : D.Domain V c)
    (ho : orientation V = 1) (hab : a < b) (hbc : b < c) :
    D.distortion V a b * D.distortion V b c ≤ D.distortion V a c := by
  have h₁ := sub_pos.mpr (D.g_strictMono ho ha hb hab)
  have h₂ := sub_pos.mpr (D.g_strictMono ho hb hc hbc)
  have h₃ := sub_pos.mpr (D.g_strictMono ho ha hc (hab.trans hbc))
  have hp := ha.orientation_pos.mpr ho
  have hp' := hb.orientation_pos.mpr ho
  have hp'' := hc.orientation_pos.mpr ho
  have he : sqrt (D.Pval V a*D.Pval V b) * sqrt (D.Pval V b*D.Pval V c) =
      D.Pval V b * sqrt (D.Pval V a*D.Pval V c) := by
    rw [← Real.sqrt_mul (by positivity),
      show D.Pval V a*D.Pval V b*(D.Pval V b*D.Pval V c) =
        (D.Pval V b)^2*(D.Pval V a*D.Pval V c) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hp'.le]
  unfold distortion
  rw [div_mul_div_comm, mul_mul_mul_comm, he, div_le_div_iff₀ (mul_pos h₁ h₂) h₃]
  linarith only [mul_le_mul_of_nonneg_right (adjacent_chords ha hb hc ho hab hbc)
    (Real.sqrt_nonneg (D.Pval V a*D.Pval V c))]

/-- The tangent at the right endpoint compensates for the change in
the logarithmic derivative under composition. -/
theorem corrected_coefficient (ha : D.Domain V a) (hb : D.Domain V b)
    (ho : orientation V = 1) (hab : a < b) {n : ℝ} (hn : 0 < n) :
    2*(D.Pval V b*n)/(D.g V b-D.g V a) ≤
      2*n*halfN (D.g V) b + 2*n/(b-a) := by
  have h₁ := sub_pos.mpr hab
  have h₂ := sub_pos.mpr (D.g_strictMono ho ha hb hab)
  have h₃ := chord_from_right ha hb ho hab
  field_simp
  linarith only [h₃]

/-- The adjacent chord comparison in the coordinates used by the
chain. The two square roots in the distortion have canceled. -/
theorem adjacent_quotients (ha : D.Domain V a) (hb : D.Domain V b) (hc : D.Domain V c)
    (ho : orientation V = 1) (hab : a < b) (hbc : b < c) {n : ℝ} (hn : 0 < n) :
    (c-b)*(b-a)/(n*(D.g V c-D.g V b)) ≤
      (c-a)*(D.g V b-D.g V a)/(D.Pval V b*n*(D.g V c-D.g V a)) := by
  have h₁ := sub_pos.mpr (D.g_strictMono ho hb hc hbc)
  have h₂ := sub_pos.mpr (D.g_strictMono ho ha hc (hab.trans hbc))
  have hp := hb.orientation_pos.mpr ho
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (adjacent_chords ha hb hc ho hab hbc) hn.le]

end Model

end RealPowers
