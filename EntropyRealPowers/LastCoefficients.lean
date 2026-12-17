import EntropyRealPowers.LastDisplacements

/-!
# The coefficients in the estimate of the derivative

The high range uses the lower bound `w` on the logarithmic derivative.
For a large derivative in the low range the stronger bound is
`w + (0.45 + 0.025 w) w (1-w)`. We estimate the corresponding factors
in the landing inequality and give the bound on `log(c + p + α)`.
-/

noncomputable section

namespace RealPowers.Last

open Real Set

/-- The lower bound on the logarithmic derivative for a large landing derivative. -/
def bLow (w : ℝ) : ℝ := w + (0.45 + 0.025 * w) * w * (1 - w)

/-- The coefficient in the landing estimate after using the upper bound on `coth`. -/
def factor (w b : ℝ) : ℝ := 1 - b / 2 + w / 12

/-- The value of `e t` as a function of the logarithmic length. -/
def M' (U : ℝ) : ℝ := exp (1 + U)

theorem M'_pos (U : ℝ) : 0 < M' U := exp_pos _

theorem log_M' (U : ℝ) : log (M' U) = 1 + U := log_exp _

theorem inv_M' (U : ℝ) : 1 / M' U = exp (-1 - U) := by
  rw [M', one_div, ← exp_neg]
  congr 1
  ring

/-- A quadratic lower bound for the exponential on the positive half-line. -/
theorem exp_quad {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ exp x := by
  have h := le_of_nonneg_deriv (f := fun u => exp u - (1 + u + u ^ 2 / 2))
    (d := fun u => exp u - (u + 1)) hx (by
      intro u hu
      apply ((hasDerivAt_exp u).sub (((hasDerivAt_id' u).const_add 1).add
        ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv
      norm_num
      ring) (fun u _ => sub_nonneg.mpr (Real.add_one_le_exp u))
  simpa using h

/-- For a negative exponent the quadratic polynomial is an upper bound. -/
theorem exp_neg_quad {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := le_of_nonneg_deriv (f := fun u => 1 - u + u ^ 2 / 2 - exp (-u))
    (d := fun u => exp (-u) - (-u + 1)) hx (by
      intro u hu
      have hi := hasDerivAt_id' u
      apply (((hi.const_sub 1).add ((hasDerivAt_pow 2 u).div_const 2)).sub
        hi.neg.exp).congr_deriv
      norm_num
      ring) (fun u _ => sub_nonneg.mpr (Real.add_one_le_exp (-u)))
  simpa using h

/-- The cubic polynomial is the lower bound that we use in both ranges. -/
theorem exp_neg_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ exp (-x) := by
  have h := le_of_nonneg_deriv (f := fun u => exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6))
    (d := fun u => 1 - u + u ^ 2 / 2 - exp (-u)) hx (by
      intro u hu
      have hi := hasDerivAt_id' u
      apply (hi.neg.exp.sub (((hi.const_sub 1).add
        ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6))).congr_deriv
      norm_num
      ring) (fun u hu => sub_nonneg.mpr (exp_neg_quad hu.1))
  simpa using h

variable {w : ℝ}

theorem factor_self (w : ℝ) : factor w w = 1 - 5 * w / 12 := by
  unfold factor
  ring

theorem factor_pos (hw : 0 ≤ w) {b : ℝ} (hb : b ≤ 1) : 0 < factor w b := by
  unfold factor
  linarith only [hw, hb]

theorem bLow_ge (hw : 0 ≤ w) (hw' : w ≤ 1) : w ≤ bLow w :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hw'))

theorem bLow_lt (hw : 0 ≤ w) (hw' : w ≤ 9 / 16) : bLow w < 1 := by
  have h₁ := mul_le_mul (show 0.45 + 0.025 * w ≤ 0.5 by linarith) hw' hw (by norm_num)
  unfold bLow
  linarith only [hw', mul_le_mul h₁ (show 1 - w ≤ 1 by linarith)
    (show 0 ≤ 1 - w by linarith) (by norm_num)]

theorem factor_low_loss (hw : 0 ≤ w) (hw' : w ≤ 9 / 16) :
    0.51 * w ≤ 1 - factor w (bLow w) := by
  have h₁ := pow_le_pow_left₀ hw hw' 2
  unfold factor bLow
  linarith only [hw, mul_le_mul_of_nonneg_left hw' hw, mul_le_mul_of_nonneg_left h₁ hw]

theorem factor_low_ratio (hw : 0 ≤ w) (hw' : w ≤ 9 / 16) :
    1.45 * w * factor w (bLow w) ≤ bLow w := by
  have h := mul_le_mul_of_nonneg_left (factor_low_loss hw hw') hw
  have h₂ := mul_le_mul_of_nonneg_left hw' (sq_nonneg w)
  unfold bLow at h ⊢
  linarith only [h, h₂, sq_nonneg w]

theorem factor_low_exp (hw : 0 ≤ w) (hw' : w ≤ 9 / 16) :
    factor w (bLow w) ≤ exp (-(0.61 * w)) := by
  apply le_trans _ (exp_neg_cubic (by positivity))
  have h₂ := pow_le_pow_left₀ hw hw' 2
  unfold factor bLow
  linarith only [hw, mul_le_mul_of_nonneg_left hw' hw, mul_le_mul_of_nonneg_left h₂ hw]

theorem factor_high_exp (hw : 9 / 16 < w) (hw' : w ≤ 1) :
    factor w w ≤ exp (-(0.46 * w)) := by
  have hw₀ : 0 ≤ w := by linarith
  apply le_trans _ (exp_neg_cubic (by positivity))
  rw [factor_self]
  linarith only [hw₀, mul_le_mul_of_nonneg_left hw.le hw₀,
    mul_le_mul_of_nonneg_left hw' (sq_nonneg w)]

/-- The two terms containing the derivative and the critical order
combine into a logarithmic correction. The derivative of the difference
has a factor `x²`, so we need only check the remaining affine function. -/
theorem log_C_polynomial {α e : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1 / 8) :
    log (1 + α + (1 / 2 - e) * α ^ 2) ≤ α - e * α ^ 2 := by
  let P (x : ℝ) := 1 + x + (1 / 2 - e) * x ^ 2
  have hk : 0 ≤ 1 / 2 - e := by linarith
  have hp (x : ℝ) (hx : 0 ≤ x) : 0 < P x := by unfold P; positivity
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun u => u - e * u ^ 2 - log (P u))
      (x ^ 2 * (1 / 2 - 3 * e - 2 * e * (1 / 2 - e) * x) / P x) x := by
    intro x hx
    have h := hp x hx
    have hi := hasDerivAt_id' x
    have hs := hasDerivAt_pow 2 x
    apply ((hi.sub (hs.const_mul e)).sub
      (((hi.const_add 1).add (hs.const_mul (1 / 2 - e))).log h.ne')).congr_deriv
    norm_num
    apply (eq_div_iff h.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ h.ne']
    unfold P
    ring
  have h := le_of_nonneg_deriv hα (fun x hx => hd x hx.1) (by
    intro x hx
    apply div_nonneg (mul_nonneg (sq_nonneg x) _) (hp x hx.1).le
    linarith only [he', sq_nonneg e, mul_le_of_le_one_right (show
      0 ≤ 2 * e * (1 / 2 - e) by positivity) (hx.2.trans hα')])
  simpa [P] using h

/-- The three scalar consequences used from the cycle and partner bounds.
The estimate when `p ≤ 1/2` is stronger than the general one. -/
structure Cycle (v : Data) : Prop where
  p_le : v.p ≤ 4 / 7
  full : v.p ≤ 1 / 2 → v.c + v.p ≤ 1 + v.α ^ 2 * v.p
  partner : v.c + v.p ≤ 1 + v.p / 18 + v.α ^ 2 * v.p

/-- Recover the two bounds by substituting `c = 1 - (1-α) H`. This version
uses the lower bound `(1+α)/2` for the constant at the cycle minimum. -/
theorem cycle_of_minimum {v : Data} {H h₀ : ℝ} (h : Bounds v) (hp : v.p ≤ 4 / 7)
    (hc : v.c = 1 - (1 - v.α) * H) (h₀' : (1 + v.α) / 2 ≤ h₀)
    (hH : min h₀ ((1 + v.α) * v.p) ≤ H)
    (hr : 1 - v.α ^ 2 - 1 / 18 ≤ (1 - v.α) * H / v.p) : Cycle v := by
  refine ⟨hp, ?_, ?_⟩
  · intro hp'
    have hm : (1 + v.α) * v.p ≤ h₀ := by
      linarith only [h₀', mul_le_mul_of_nonneg_left hp'
        (add_pos zero_lt_one h.α_pos).le]
    rw [min_eq_right hm] at hH
    linarith only [hc, mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr h.α_lt.le)]
  · linarith only [hc, (le_div_iff₀ h.p_pos).mp hr]

theorem log_C {v : Data} (h : Bounds v) (hc : Cycle v) {e : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1 / 8) (hp : v.p ≤ 1 / 2 - e) :
    log v.C ≤ v.α - e * v.α ^ 2 := by
  apply le_trans _ (log_C_polynomial h.α_pos.le h.α_lt.le he he')
  apply Real.log_le_log h.C_pos
  unfold Data.C
  linarith only [hc.full (by linarith), mul_le_mul_of_nonneg_left hp (sq_nonneg v.α)]

theorem log_C_fixed {v : Data} (h : Bounds v) (hc : Cycle v) (hu : v.U ≤ 0.93) :
    log v.C ≤ v.α - 0.035 * v.α ^ 2 :=
  log_C h hc (by norm_num) (by norm_num) (by linarith only [hu, h.p_le])

theorem log_C_first {v : Data} (h : Bounds v) (hc : Cycle v) (hu : v.U ≤ 0.93) :
    log v.C ≤ v.α - ε row₁ v.U * v.α ^ 2 := by
  have hε : ε row₁ v.U = min (1 / 8) ((1 - v.U) / 2) := by
    unfold ε
    rw [ite_eq_right (by norm_num [row₁])]
  rw [hε]
  exact log_C h hc (le_min (by norm_num) (by linarith)) (min_le_left _ _)
    (by linarith only [h.p_le, min_le_right ((1 : ℝ) / 8) ((1 - v.U) / 2)])

end RealPowers.Last
