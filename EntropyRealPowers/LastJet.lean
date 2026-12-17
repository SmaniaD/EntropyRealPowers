import EntropyRealPowers.Jet
import EntropyRealPowers.LastLandingDiagonal

/-!
# Tangent estimates for ordinary inverse words

These identities substitute the jets of the actual inverse word in
the signed calculations. We always write the terminal value as `exp U`
when a tangent integral is involved. In particular, the hypothesis on
the order in the estimate for the scaled derivative is exactly `1 < ℓ`.
-/

noncomputable section

namespace RealPowers.Last

open Real Set Model

variable {D : Model} {W : Word} {u y U : ℝ}

/-- The coefficient evaluated in ordinary coordinates. -/
def A (D : Model) (W : Word) (u : ℝ) : ℝ := 1 - D.δ * D.Hval W u

theorem δγ (D : Model) : D.δ * D.γ = 2 * D.α := by
  have hd := D.δ_pos
  rw [Model.γ, Model.σ, inv_div]
  exact mul_div_cancel₀ _ hd.ne'

theorem ordinary_coefficient (h : D.Domain W y) (hw : W ≠ []) :
    coefficient D.α (D.G W) (y ^ D.α) = A D W y := by
  have hd : D.δ = 1 - D.α := rfl
  rw [A, h.H_jet hw, coefficient]
  linarith only [hd, congrArg (fun x => x * y ^ D.α * halfN (D.G W) (y ^ D.α)) (δγ D)]

theorem negative_coefficient (h : D.Domain (flipLast W) y) (hw : W ≠ []) :
    coefficient D.α (D.G W) (-(y ^ D.α)) = A D (flipLast W) y := by
  have hd : D.δ = 1 - D.α := rfl
  rw [A, h.H_jet_neg hw, coefficient]
  linarith only [hd, congrArg (fun x => x * y ^ D.α * halfN (D.G W) (-(y ^ D.α))) (δγ D)]

theorem coefficient_one (h : D.Domain W 1) (hw : W ≠ []) :
    coefficient D.α (D.G W) 1 = A D W 1 := by simpa using ordinary_coefficient h hw

theorem coefficient_neg_one (h : D.Domain (flipLast W) 1) (hw : W ≠ []) :
    coefficient D.α (D.G W) (-1) = A D (flipLast W) 1 := by
  simpa using negative_coefficient h hw

theorem speed_one (h : D.Domain W 1) (hw : W ≠ []) :
    speed D.α (D.G W) 1 = |D.Pval W 1| := by
  rw [h.P_at_one hw, abs_mul, abs_of_pos D.α_pos, speed]

theorem speed_neg_one (h : D.Domain (flipLast W) 1) (hw : W ≠ []) :
    speed D.α (D.G W) (-1) = |D.Pval (flipLast W) 1| := by
  rw [h.P_jet_neg hw, one_rpow, div_one, mul_neg_one, abs_mul, abs_neg, abs_of_pos D.α_pos, speed]

theorem signed_speed (h : D.Domain W y) (hw : W ≠ []) :
    y * |D.Pval W y| = D.α * y ^ D.α * |deriv (D.G W) (y ^ D.α)| := by
  have hy := h.pos hw
  have hα := D.α_pos
  rw [h.P_jet hw, abs_mul, abs_of_pos (by positivity : 0 < D.α * y ^ D.α / y)]
  field_simp

theorem signed_speed_neg (h : D.Domain (flipLast W) y) (hw : W ≠ []) :
    y * |D.Pval (flipLast W) y| = D.α * y ^ D.α * |deriv (D.G W) (-(y ^ D.α))| := by
  have hy := h.pos (flipLast_ne_nil.mpr hw)
  have hα := D.α_pos
  rw [h.P_jet_neg hw, abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos D.α_pos,
    abs_of_pos (Real.rpow_pos_of_pos hy D.α), abs_of_pos hy]
  field_simp

theorem signed_power (h : D.Domain W (exp U)) (hw : W ≠ []) :
    D.SignedDomain W (power D.α U) := by
  rw [power_rpow]
  exact h.signed hw

theorem signed_power_neg (h : D.Domain (flipLast W) (exp U)) (hw : W ≠ []) :
    D.SignedDomain W (-power D.α U) := by
  rw [power_rpow, D.signedDomain_neg_root hw (exp_pos _)]
  exact h

/-- Tangent integral at the endpoint of any regular ordinary inverse. -/
theorem ordinary_area (h₁ : D.Domain W 1) (h₂ : D.Domain W (exp U)) (hw : W ≠ [])
    (hU : 0 < U) :
    A D W 1 < d D.α U ∧
      |D.Pval W 1| * tangent D.α U (A D W 1) ≤ |D.g W (exp U) - D.g W 1| := by
  have ht := (h₁.signed_one hw).tangent (signed_power h₂ hw)
  have h := signed_area D.α_pos hU (s := 1) (by norm_num) (by simpa using ht)
  rw [speed_one h₁ hw, coefficient_one h₁ hw, one_mul, power_rpow, D.G_root hw, D.G_one hw] at h
  exact h

/-- The scaled derivative estimate applied to the actual inverse. -/
theorem ordinary_scaled (h₁ : D.Domain W 1) (h₂ : D.Domain W (exp U)) (hw : W ≠ [])
    (hU : 0 < U) (hU' : U ≤ 4) (ha : D.α ^ 2 ≤ A D W 1) :
    |D.Pval W 1| ≤ exp U * |D.Pval W (exp U)| := by
  rw [← coefficient_one h₁ hw] at ha
  have hs := scaled_derivative D.α_pos D.α_lt hU hU' ha
    ((h₁.signed_one hw).tangent (signed_power h₂ hw))
  rw [speed_one h₁ hw, power_rpow] at hs
  rw [signed_speed h₂ hw]
  exact hs

/-- Expressing the derivative of the slope in terms of `A` permits
the product rule for `y P(y)` to be used directly. -/
theorem derivative_P (h : D.Domain W y) (hw : W ≠ []) :
    HasDerivAt (D.Pval W) ((A D W y - 1) * D.Pval W y / y) y := by
  apply h.Pval_hasDerivAt.congr_deriv
  have hy := h.pos hw
  rw [A, h.H_eq hw]
  field_simp
  ring

theorem derivative_yP (h : D.Domain W y) (hw : W ≠ []) :
    HasDerivAt (fun x => x * D.Pval W x) (A D W y * D.Pval W y) y := by
  apply ((hasDerivAt_id' y).mul (derivative_P h hw)).congr_deriv
  rw [mul_div_cancel₀ _ (h.pos hw).ne']
  ring

end RealPowers.Last
