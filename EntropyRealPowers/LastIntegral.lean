import EntropyRealPowers.LastCommon

/-!
# Derivative of a tangent integral

The tangent integral admits an expression rational in `t ^ α`
which extends to `t = 1`. We use it to calculate the derivative,
to retain the factor `D(J)` in Section 18 and to estimate the chord
in the other direction, from the meeting to one.
-/

noncomputable section

namespace RealPowers.Last

open Real Set Model

variable {α b t y U : ℝ} {D : Model} {W : Word}

/-- Denominator in the tangent written in the root coordinate. -/
def den (α b t : ℝ) := 1 + (α - b) / (2 * α) * (t ^ α - 1)

/-- `I_b(t)`, with the continuous value zero at one. -/
def integral (α b t : ℝ) := (t ^ α - 1) / (α * den α b t)

/-- The polynomial in the scaled derivative of `I`. -/
def scale (w J : ℝ) := 1 + w * J - w * (1-w) * J ^ 2 / 4

theorem den_eq (hα : 0 < α) (ht : 1 < t) :
    d α (log t) - b = 2 * α * den α b t / (t ^ α - 1) := by
  have hr := sub_pos.mpr (one_lt_rpow ht hα)
  rw [d_power hα (log_pos ht),power_rpow,exp_log (one_pos.trans ht),den]
  field_simp
  ring

theorem integral_one (α b : ℝ) : integral α b 1 = 0 := by simp [integral]

theorem integral_eq (hα : 0 < α) (ht : 1 < t) :
    integral α b t = tangent α (log t) b := by
  rw [tangent,den_eq hα ht,div_div_eq_mul_div,integral]
  by_cases hd : den α b t = 0
  · simp [hd]
  field_simp

theorem den_positive (hα : 0 < α) (ht : 1 < t) (hb : b < d α (log t)) :
    0 < den α b t := by
  have hh := sub_pos.mpr hb
  rw [den_eq hα ht] at hh
  exact pos_of_mul_pos_right
    ((div_pos_iff_of_pos_right (sub_pos.mpr (one_lt_rpow ht hα))).mp hh) (by positivity)

theorem integral_deriv (hα : 0 < α) (ht : 0 < t) (hd : 0 < den α b t) :
    HasDerivAt (integral α b) (t ^ α / den α b t ^ 2 / t) t := by
  have hr := ((hasDerivAt_id' t).rpow_const (p := α) (Or.inl ht.ne')).sub_const 1
  have he := (((hr.const_mul ((α-b)/(2*α))).const_add 1).const_mul α)
  apply (hr.div he (mul_pos hα hd).ne').congr_deriv
  rw [rpow_sub_one ht.ne']
  unfold den
  have hh := hd.ne'
  unfold den at hh
  field_simp
  ring

theorem den_base (hα : 0 < α) (t : ℝ) :
    den α (α ^ 2) t = 1 + (1-α) * (t ^ α - 1) / 2 := by
  rw [den]
  field_simp

theorem den_base_pos (hα : 0 < α) (hα' : α ≤ 1) (ht : 1 ≤ t) :
    0 < den α (α ^ 2) t := by
  rw [den_base hα]
  exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_nonneg
    (sub_nonneg.mpr hα') (sub_nonneg.mpr (one_le_rpow ht hα.le))) two_pos.le)

theorem scale_eq (hα : 0 < α) (hα' : α ≤ 1) (ht : 1 ≤ t) :
    scale (α ^ 2) (integral α (α ^ 2) t) = t ^ α / den α (α ^ 2) t ^ 2 := by
  have hd := den_base_pos hα hα' ht
  rw [scale,integral]
  field_simp
  rw [den_base hα]
  ring

/-- The reciprocal form of the same derivative. -/
theorem den_hyperbolic (hα : 0 < α) (ht : 0 < t) (b : ℝ) :
    t ^ α / den α b t ^ 2 =
      1 / (cosh (α * log t / 2) - b / α * sinh (α * log t / 2)) ^ 2 := by
  have he : t ^ α = exp (α * log t / 2) ^ 2 := by
    rw [sq,← exp_add,add_halves,mul_comm,← rpow_def_of_pos ht]
  have hx : den α b t = exp (α * log t / 2) *
      (cosh (α * log t / 2) - b / α * sinh (α * log t / 2)) := by
    rw [den,he,cosh_eq,sinh_eq,exp_neg]
    field_simp
    ring
  rw [hx,mul_pow,he,← div_div,div_self (by positivity)]

theorem den_of_word (hd : D.Domain W 1) (hw : W ≠ []) (t : ℝ) :
    den D.α (A D W 1) t = tangentFactor (D.G W) 1 (t ^ D.α) := by
  have ha := D.α_pos
  rw [← coefficient_one hd hw,den,coefficient,tangentFactor]
  field_simp
  ring

/-- Compare the derivative at a terminal point with the derivative
of the corresponding tangent. We keep a variable lower bound `b`
to cover both the sharp coefficient and the simpler one `α²`. -/
theorem ordinary_derivative (h₁ : D.Domain W 1) (hd : D.Domain W t) (hw : W ≠ [])
    (ht : 1 ≤ t) (hb : b ≤ A D W 1) :
    0 < den D.α b t ∧
      |D.Pval W 1| * (t ^ D.α / den D.α b t ^ 2) ≤ t * |D.Pval W t| := by
  have hα := D.α_pos
  have hh := (h₁.signed_one hw).tangent (hd.signed hw)
  have he : tangentFactor (D.G W) 1 (t ^ D.α) ≤ den D.α b t := by
    rw [← den_of_word h₁ hw,den,den]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_left hb _) (by positivity))
      (sub_nonneg.mpr (one_le_rpow ht hα.le))) _
  have hp := hh.pos.trans_le he
  refine ⟨hp,?_⟩
  have hr := rpow_pos_of_pos (zero_lt_one.trans_le ht) D.α
  have hl := (div_le_div_of_nonneg_left (abs_nonneg (deriv (D.G W) 1))
    (sq_pos_of_pos hh.pos) (pow_le_pow_left₀ hh.pos.le he 2)).trans hh.deriv_le
  rw [← speed_one h₁ hw,speed,signed_speed hd hw]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (mul_pos hα hr).le)
  exact le_of_eq (by ring)

theorem ordinary_scale (h₁ : D.Domain W 1) (hd : D.Domain W t) (hw : W ≠ [])
    (ht : 1 < t) (hb : D.α ^ 2 ≤ A D W 1) :
    |D.Pval W 1| * scale (D.α ^ 2) (tangent D.α (log t) (D.α ^ 2)) ≤ t * |D.Pval W t| := by
  rw [← integral_eq D.α_pos ht,scale_eq D.α_pos D.α_lt.le ht.le]
  exact (ordinary_derivative h₁ hd hw ht.le hb).2

/-- Reverse tangent. Both the sign of the denominator and the
inequality are needed, since the coefficient at the other end can
have either sign. -/
theorem reverse_area (h₁ : D.Domain W 1) (hd : D.Domain W t) (hw : W ≠ []) (ht : 1 < t) :
    0 < d D.α (log t) + A D W t ∧
      2 * t * |D.Pval W t| ≤ |D.g W 1 - D.g W t| * (d D.α (log t) + A D W t) := by
  have hp := zero_lt_one.trans ht
  have ha := D.α_pos
  have hr := rpow_pos_of_pos hp D.α
  have hx := sub_pos.mpr (one_lt_rpow ht ha)
  have hh := (hd.signed hw).tangent (h₁.signed_one hw)
  have he : (d D.α (log t) + A D W t) * (t ^ D.α - 1) =
      2 * D.α * t ^ D.α * tangentFactor (D.G W) (t ^ D.α) 1 := by
    rw [d_power ha (log_pos ht),power_rpow,exp_log hp,← ordinary_coefficient hd hw,
      add_mul,div_mul_cancel₀ _ hx.ne',coefficient,tangentFactor]
    ring
  have hf := hh.pos
  refine ⟨pos_of_mul_pos_left (he.trans_gt (by positivity)) hx.le,?_⟩
  have hc := hh.chord_lower
  rw [abs_sub_comm 1,abs_of_pos hx,D.G_one hw,D.G_root hw,div_le_iff₀ hf] at hc
  rw [mul_assoc,signed_speed hd hw]
  apply le_of_mul_le_mul_right _ hx
  rw [mul_assoc (|D.g W 1 - D.g W t|),he]
  linarith only [mul_le_mul_of_nonneg_left hc (mul_pos ha hr).le]

/-- Pointwise form of the derivative comparison in (18.6) and (18.10).
When `b = α²` the scaled derivative equals the polynomial
`scale (α²) (integral α (α²) y)`. -/
theorem pointwise (h₁ : D.Domain W 1) (hd : D.Domain W t) (hw : W ≠ [])
    (ht : log t ≤ 4) (hy : y ∈ Icc 1 t)
    (hb : D.α ^ 2 ≤ b) (hb' : b ≤ A D W 1) :
    HasDerivAt (integral D.α b) (y ^ D.α / den D.α b y ^ 2 / y) y ∧
      |D.Pval W 1| * deriv (integral D.α b) y ≤ |D.Pval W y| ∧
      1 ≤ y * deriv (integral D.α b) y := by
  have hp := zero_lt_one.trans_le hy.1
  have ha := D.α_pos
  have hy' := h₁.interval hd (t := y) (by rwa [uIcc_of_le (hy.1.trans hy.2)])
  obtain ⟨hh,hs⟩ := ordinary_derivative h₁ hy' hw hy.1 hb'
  have he := integral_deriv ha hp hh
  refine ⟨he,?_,?_⟩
  · rw [he.deriv,← mul_div_assoc,div_le_iff₀ hp,mul_comm _ y]
    exact hs
  rw [he.deriv,mul_div_cancel₀ _ hp.ne',le_div_iff₀ (sq_pos_of_pos hh),one_mul]
  have hle : den D.α b y ≤ den D.α (D.α ^ 2) y := by
    rw [den,den]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_left hb _) (by positivity))
      (sub_nonneg.mpr (one_le_rpow hy.1 ha.le))) _
  apply (pow_le_pow_left₀ hh.le hle 2).trans
  rw [den_base ha]
  have hl := power_four ha D.α_lt ((log_le_log hp hy.2).trans ht)
  rw [power_rpow,exp_log hp] at hl
  linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (one_le_rpow hy.1 ha.le))]

end RealPowers.Last
