import EntropyRealPowers.Tangent

/-!
# Two bounds for the inverse power

For an exponent between zero and one the power map itself has positive
Schwarzian on the positive axis. Applying Lemma 9.1 to this map gives
the lower bound (12.1) and the upper chord bound needed when changing
the tangent coefficient in Lemma 12.1. This gives both estimates
without a separate integral or a hyperbolic substitution.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

variable {α x w p d : ℝ}

theorem power_nonlinearity (hα : 0 < α) (hx : 0 < x) :
    nonlinearity (fun z : ℝ ↦ z ^ α) x = (α - 1) / x := by
  have hd : deriv (fun z : ℝ ↦ z ^ α) = fun z ↦ α * z ^ (α - 1) :=
    funext fun z ↦ Real.deriv_rpow_const _ _
  have hpos := Real.rpow_pos_of_pos hx (α - 1)
  unfold nonlinearity
  rw [hd, ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx.ne')).const_mul α).deriv,
    Real.rpow_sub_one hx.ne' (α - 1)]
  field_simp

theorem power_regular (hα : 0 < α) (hx : 0 < x) :
    ContDiffAt ℝ 3 (fun z : ℝ ↦ z ^ α) x ∧
    deriv (fun z : ℝ ↦ z ^ α) x ≠ 0 := by
  refine ⟨Real.contDiffAt_rpow_const (n := 3) (Or.inl hx.ne'), ?_⟩
  rw [Real.deriv_rpow_const]
  exact (mul_pos hα (Real.rpow_pos_of_pos hx _)).ne'

theorem power_schwarzian (hα : 0 < α) (hx : 0 < x) :
    schwarzian (fun z : ℝ ↦ z ^ α) x = (1 - α ^ 2) / (2 * x ^ 2) := by
  obtain ⟨hc, hd⟩ := power_regular hα hx
  have h : nonlinearity (fun z : ℝ ↦ z ^ α) =ᶠ[𝓝 x] (fun z ↦ (α - 1) / z) := by
    filter_upwards [lt_mem_nhds hx] with z hz
    exact power_nonlinearity hα hz
  have he := (nonlinearity_hasDerivAt hc hd).unique
    (((hasDerivAt_const x (α - 1)).div (hasDerivAt_id' x) hx.ne').congr_of_eventuallyEq h)
  rw [power_nonlinearity hα hx] at he
  rw [eq_sub_of_add_eq he]
  field_simp
  ring

theorem power_tangents (hα : 0 < α) (hα' : α ≤ 1) (hw : 1 ≤ w) :
    TangentBounds (fun z : ℝ ↦ z ^ α) 1 w := by
  apply tangent_bounds
  intro z hz
  rw [uIcc_of_le hw] at hz
  have hp := zero_lt_one.trans_le hz.1
  obtain ⟨hc, hd⟩ := power_regular hα hp
  refine ⟨hc, hd, ?_⟩
  rw [power_schwarzian hα hp]
  exact div_nonneg (by nlinarith) (by positivity)

/-- Equation (12.1). The bound keeps a positive denominator even
for displacements larger than one. -/
theorem power_lower (hα : 0 < α) (hα' : α ≤ 1) (hd : 0 ≤ d) :
    1 + α * d / (1 + (1 - α) * d / 2) ≤ (1+d) ^ α := by
  have hd' : 1 ≤ 1 + d := le_add_of_nonneg_right hd
  have h := (power_tangents hα hα' hd').chord_lower
  rw [Real.one_rpow, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_rpow hd' hα.le)),
    add_sub_cancel_left, abs_of_nonneg hd, Real.deriv_rpow_const, Real.one_rpow, mul_one,
    abs_of_pos hα, tangentFactor, halfN, power_nonlinearity hα zero_lt_one,
    show 1 - (1+d-1) * ((α-1)/1/2) = 1 + (1-α)*d/2 by ring] at h
  linarith

theorem power_chord_sq (hα : 0 < α) (hα' : α ≤ 1) (hw : 1 ≤ w) :
    (w ^ α - 1) ^ 2 ≤ (w - 1) ^ 2 * (α ^ 2 * w ^ (α - 1)) := by
  have h := (power_tangents hα hα' hw).chord_upper
  rw [Real.one_rpow, Real.deriv_rpow_const, Real.deriv_rpow_const, Real.one_rpow,
    mul_one, ← mul_assoc, ← pow_two,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hw) _))] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, sq_abs, Real.sq_sqrt
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hw) _))] at hs
  exact hs

theorem power_upper (hα : 0 < α) (hα' : α ≤ 1) (hw : 1 ≤ w) :
    w ^ α - 1 ≤ α * (w - 1) := by
  apply le_of_sq_le_sq _ (mul_nonneg hα.le (sub_nonneg.mpr hw))
  rw [mul_pow, mul_comm (α ^ 2)]
  apply (power_chord_sq hα hα' hw).trans
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos hw (sub_nonpos.mpr hα'))) (sq_nonneg _)

/-- The difference of the two reciprocal displacements decreases.
This is the estimate which lets us increase `k` simultaneously in
both appearances in the two-turn bound. -/
theorem reciprocal_power_antitone (hα : 0 < α) (hα' : α ≤ 1) (hp : p ≤ 1) :
    AntitoneOn (fun w : ℝ ↦ 1 / (w ^ α - 1) - (p / α) / (w - 1)) (Ioi 1) := by
  have hd (w : ℝ) (hw : 1 < w) :
      HasDerivAt (fun w : ℝ ↦ 1 / (w ^ α - 1) - (p / α) / (w - 1))
        (-(α * w ^ (α-1)) / (w ^ α - 1)^2 + (p / α) / (w - 1)^2) w := by
    have hpow := ((Real.hasDerivAt_rpow_const (p := α)
      (Or.inl (zero_lt_one.trans hw).ne')).sub_const 1)
    have hp' := (sub_pos.mpr (Real.one_lt_rpow hw hα)).ne'
    convert ((hasDerivAt_const w (1 : ℝ)).div hpow hp').sub
      ((hasDerivAt_const w (p / α)).div ((hasDerivAt_id' w).sub_const 1)
        (sub_pos.mpr hw).ne') using 1
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun w hw ↦ (hd w hw).continuousAt.continuousWithinAt
  · exact fun w hw ↦ (hd w (interior_subset hw)).differentiableAt.differentiableWithinAt
  intro w hw
  have hw' : 1 < w := interior_subset hw
  have h₁ := sub_pos.mpr (Real.one_lt_rpow hw' hα)
  have h₂ := sub_pos.mpr hw'
  rw [(hd w hw').deriv, neg_div, neg_add_eq_sub, sub_nonpos, div_le_div_iff₀
    (sq_pos_of_pos h₂) (sq_pos_of_pos h₁), div_mul_eq_mul_div, div_le_iff₀ hα]
  calc
    _ ≤ (w ^ α - 1) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hp
    _ ≤ _ := (power_chord_sq hα hα' hw'.le).trans_eq (by ring)

theorem power_ratio_lower (hα : 0 < α) (hα' : α ≤ 1) {A : ℝ} (hA : 0 < A)
    (hp : 0 < p) (hw : (1 + 2 * p / A) ^ α ≤ w) :
    α * p / (A+p) ≤ (w-1) / (w+1) := by
  have hp' : 0 < 2 * p / A := by positivity
  have hw' := (Real.one_lt_rpow (lt_add_of_pos_right 1 hp') hα).trans_le hw
  have h := (power_lower hα hα' hp'.le).trans hw
  have hδ : 0 ≤ 1-α := sub_nonneg.mpr hα'
  have hden : 0 < 1 + (1-α)*(2*p/A)/2 := by positivity
  rw [← le_sub_iff_add_le', div_le_iff₀ hden] at h
  field_simp at h
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  linarith only [h]

end Comparison

end RealPowers
