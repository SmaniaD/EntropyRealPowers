import EntropyRealPowers.LastPrefix

/-!
# A bound on the displacement relative to the length

We prove `s / M' ≤ 0.26 U` in the low range of the critical order.
When the three lengths are used to estimate `s`, what remains is a
bound on the product `τ Q C D`. The first row follows from a quadratic
upper bound on its logarithm. The second row separates the cases of
a small and a large quotient.
-/

noncomputable section

namespace RealPowers.Last

open Real Numerics

variable {v : Data}

theorem Bounds.sq_le (h : Bounds v) : v.α ^ 2 ≤ 1 := by
  nlinarith only [h.α_pos, h.α_lt]

theorem low_α (hw : v.α ^ 2 ≤ 9 / 16) : v.α ≤ 0.75 := by
  nlinarith only [hw]

theorem low_pos (v : Data) (hw : v.α ^ 2 ≤ 9 / 16) : 0 < factor (v.α ^ 2) (bLow (v.α ^ 2)) :=
  factor_pos (sq_nonneg _) (bLow_lt (sq_nonneg v.α) hw).le

/-- The first step uses the bound on `m` and `R₀ ≥ 1`. -/
theorem s_from_product (h : Bounds v) (hw : v.Widths) {D : ℝ}
    (hl : v.L ≤ D * M' v.U) (hp : v.τ * Q v.α v.U * v.C * D ≤ 8.32) :
    v.s / M' v.U ≤ 0.26 * v.U := by
  have hR := h.R_pos
  have hM := M'_pos v.U
  have h₁ := (le_div_iff₀ (by positivity)).mp (width_product h hw)
  have hm : 32 * v.m ≤ v.L * v.C * v.U * Q v.α v.U := by
    apply le_trans _ h₁
    linarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (R₀_one h.U_pos) (n := 2)) h.m_pos.le]
  have h₂ := mul_le_mul_of_nonneg_right hl
    (mul_pos (mul_pos h.C_pos h.U_pos) h.Q_pos).le
  have h₃ := mul_le_mul_of_nonneg_right hp (mul_pos h.U_pos hM).le
  rw [div_le_iff₀ hM, Data.s]
  linarith only [mul_le_mul_of_nonneg_right hm h.τ_pos.le,
    mul_le_mul_of_nonneg_right h₂ h.τ_pos.le, h₃]

/-- The same completed square will also be used in the short interval estimates. -/
theorem parabola (x a b : ℝ) (hb : 0 < b) : a * x - b * x ^ 2 ≤ a ^ 2 / (4 * b) := by
  apply (le_div_iff₀ (by positivity : 0 < 4 * b)).mpr
  linarith only [sq_nonneg (2 * b * x - a)]

theorem product_first (h : Bounds v) (c : Chain v) (hc : Cycle v)
    (hw : v.α ^ 2 ≤ 9 / 16) (hu : v.U ≤ 0.93) :
    v.τ * Q v.α v.U * v.C * factor (v.α ^ 2) (bLow (v.α ^ 2)) ≤ 8.32 := by
  have hT := Real.log_le_log h.τ_pos c.τ_le
  rw [ceiling, ite_eq_left hw, Real.log_exp] at hT
  have hD := Real.log_le_log (low_pos v hw) (factor_low_exp (sq_nonneg v.α) hw)
  have hQ := Real.log_le_log h.Q_pos (Q_upper_exp h.α_pos h.U_pos)
  rw [Real.log_exp] at hD hQ
  have h₁ : 1.696 + 1.465 ^ 2 / (4 * 1.32) < log 8.32 := by
    apply log_lower 3 <;> norm_num [lower, series]
  have hp := h.τ_pos
  have hq := h.Q_pos
  have hC := h.C_pos
  have hd := low_pos v hw
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [Real.log_mul]
  linarith only [hT, hD, hQ, log_C_fixed h hc hu, h₁,
    mul_le_mul_of_nonneg_left hu h.α_pos.le, parabola v.α 1.465 1.32 (by norm_num)]

theorem Q_low (h : Bounds v) (hw : v.α ^ 2 ≤ 9 / 16) : Q v.α v.U < 1.62 := by
  apply lt_of_le_of_lt (Q_upper_exp h.α_pos h.U_pos)
  have h₁ : v.α * v.U / 2 ≤ 0.48 := by
    linarith only [mul_le_mul (low_α hw) h.U_le h.U_pos.le (by norm_num)]
  apply lt_of_le_of_lt (Real.exp_le_exp.mpr h₁)
  apply exp_upper 0 <;> norm_num [lower, series]

theorem C_factor_low (h : Bounds v) (hc : Cycle v) (hw : v.α ^ 2 ≤ 9 / 16) :
    v.C * factor (v.α ^ 2) (bLow (v.α ^ 2)) ≤ 1.8 := by
  apply (mul_le_mul_of_nonneg_left (factor_low_exp (sq_nonneg v.α) hw) h.C_pos.le).trans
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), Data.C]
  linarith only [hc.partner, low_α hw, hc.p_le, sq_nonneg v.α,
    mul_le_mul_of_nonneg_left hc.p_le (sq_nonneg v.α), Real.add_one_le_exp (0.61 * v.α ^ 2)]

theorem product_second (h : Bounds v) (hc : Cycle v) (hw : v.α ^ 2 ≤ 9 / 16)
    (ht : v.τ ≤ 2.75) :
    v.τ * Q v.α v.U * v.C * factor (v.α ^ 2) (bLow (v.α ^ 2)) ≤ 8.32 := by
  rw [mul_assoc]
  have h₁ := mul_le_mul ht (Q_low h hw).le h.Q_pos.le (by norm_num)
  apply le_trans (mul_le_mul h₁ (C_factor_low h hc hw)
    (mul_pos h.C_pos (low_pos v hw)).le (by norm_num))
  norm_num

theorem s_large_quotient (c : Chain v) (hw : v.α ^ 2 ≤ 9 / 16) (hu : 0.93 ≤ v.U)
    (ht : 2.75 ≤ v.τ) : v.s / M' v.U ≤ 0.26 * v.U := by
  have h₁ : 6.88 < M' v.U := by
    apply lt_of_lt_of_le _ (Real.exp_le_exp.mpr (show 1.93 ≤ 1 + v.U by linarith))
    apply exp_lower 2 <;> norm_num [upper, series]
  rw [div_le_iff₀ (M'_pos _)]
  linarith only [c.displacement_small hw ht, mul_le_mul hu h₁.le (by norm_num)
    (show 0 ≤ v.U by linarith)]

/-- The uniform displacement estimate in the case needing a quadratic
loss. If the landing derivative is small, the gain is estimated directly. -/
theorem uniform_displacement (h : Bounds v) (c : Chain v) (hc : Cycle v)
    (hw : v.α ^ 2 ≤ 9 / 16) (hwidth : v.Widths) {z : ℝ}
    (hl : LandingEstimate v (bLow (v.α ^ 2)) z) :
    v.s / M' v.U ≤ 0.26 * v.U := by
  have hL : v.L ≤ factor (v.α ^ 2) (bLow (v.α ^ 2)) * M' v.U := by
    have hb := (sq_nonneg v.α).trans (bLow_ge (sq_nonneg v.α) h.sq_le)
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hb h.m_pos.le) h.F_pos.le)).trans
      (hl.derivative.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hl.positive.le)
        (low_pos v hw).le))
  rcases le_total v.U 0.93 with hu | hu
  · exact s_from_product h hwidth hL (product_first h c hc hw hu)
  rcases le_total v.τ 2.75 with ht | ht
  · exact s_from_product h hwidth hL (product_second h hc hw ht)
  exact s_large_quotient c hw hu ht

end RealPowers.Last
