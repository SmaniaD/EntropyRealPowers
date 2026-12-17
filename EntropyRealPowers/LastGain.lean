import EntropyRealPowers.LastUniform

/-!
# Displacement and change of the derivative

There are three contributions to the gain. The last one is nonnegative
by the chain estimates. For the other two we first obtain a lower bound
which is affine in the proportion `X`. Completing a square then removes
the dependence on `X` in the low range.
-/

noncomputable section

namespace RealPowers.Last

open Real Numerics Set

/-- The gain in logarithmic units. Keeping the last two terms separate
makes the two choices of weights easy to compare. -/
def gain (v : Data) (q : Weights) : ℝ :=
  log (M' v.U / v.L₁ q.r) + 2 * (1 + q.e) / q.r * (v.X - q.X₀) ^ 2
    + 1 / q.r * (log (ceiling (v.α ^ 2) / v.τ)
      + q.e * (0.17 + 0.14 * v.α ^ 2 - log v.s))

variable {v : Data} {q : Weights} {C : ℝ} {i : Range}

theorem choice_exists (h : Bounds v) (c : Chain v) (ha : v.Areas) (hu : 0.48 ≤ v.U) :
    ∃ q C i, Choice v.α v.U q C i := by
  rcases le_or_gt (v.α ^ 2) (9 / 16) with hw | hw
  · rcases le_total v.U 0.93 with hu' | hu'
    · exact ⟨_, _, _, Choice.first hw ⟨hu, hu'⟩⟩
    · exact ⟨_, _, _, Choice.second hw ⟨hu', h.U_le⟩⟩
  · exact ⟨_, _, _, Choice.high hw ⟨hu, (high_length h c ha hw).le⟩⟩

/-- The last term of `gain` is nonnegative, also in the second row. -/
theorem gain_lower (h : Bounds v) (c : Chain v) (hq : Choice v.α v.U q C i) :
    log (M' v.U / v.L₁ q.r) + 2 * (1 + q.e) / q.r * (v.X - q.X₀) ^ 2 ≤ gain v q := by
  apply le_add_of_nonneg_right
  apply mul_nonneg (div_nonneg zero_le_one hq.admissible.r_pos.le)
  rw [Real.log_div (ceiling_pos _).ne' h.τ_pos.ne']
  have hT := Real.log_le_log h.τ_pos c.τ_le
  cases hq with
  | first _ _ | high _ _ => rw [row₁_e]; linarith only [hT]
  | second hw _ => rw [row₂_e]; linarith only [c.log_product h hw]

theorem gain_log_lower (h : Bounds v) (c : Chain v) (hq : Choice v.α v.U q C i) :
    log (M' v.U) - log v.L ≤ gain v q := by
  apply le_trans _ (gain_lower h c hq)
  rw [Real.log_div (M'_pos _).ne' (h.L₁_pos _).ne', h.log_L₁]
  have h₁ := mul_nonneg (div_nonneg hq.admissible.one_sub_r.le hq.admissible.r_pos.le)
    (Real.log_nonneg h.correction_ge)
  have h₂ := mul_nonneg (div_nonneg (mul_pos (by norm_num : (0 : ℝ) < 2)
    hq.admissible.one_add_e).le hq.admissible.r_pos.le) (sq_nonneg (v.X - q.X₀))
  linarith only [h₁, h₂]

/-- A lower bound for the logarithm after clearing a positive factor.
This form avoids quotients when adding the two derivative estimates. -/
theorem scaled_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y - x ≤ y * (log y - log x) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have hs := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hy.ne', mul_one] at hs
  linarith only [hs]

namespace LandingEstimate

variable {b z : ℝ} (hl : LandingEstimate v b z) (h : Bounds v)
  (hb : 0 ≤ b) (hD : 0 < factor (v.α ^ 2) b)

include hl h hb hD

/-- The prefix estimate pays for the correction in the effective
derivative. The inequality `b ≤ ν` is used before replacing the
denominator by twice the upper bound on `L + b m F`. -/
theorem correction_log :
    b * v.m * v.F ≤ 2 * factor (v.α ^ 2) b * M' v.U * log v.correction := by
  let x := 2 * v.L
  let y := x + b * v.m * v.F
  have hx : 0 < x := mul_pos (by norm_num) h.L_pos
  have hy : 0 < y := add_pos_of_pos_of_nonneg hx
    (mul_nonneg (mul_nonneg hb h.m_pos.le) h.F_pos.le)
  have he : y / x ≤ v.correction := by
    unfold Data.correction
    rw [show y / x = 1 + b * v.m * v.F / x by
      unfold y; rw [add_div, div_self hx.ne']]
    apply add_le_add_right
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl.ν h.m_pos.le) h.F_pos.le) hx.le
  have hlog := Real.log_le_log (div_pos hy hx) he
  rw [Real.log_div hy.ne' hx.ne'] at hlog
  have hbound : y ≤ 2 * factor (v.α ^ 2) b * M' v.U := by
    unfold y x
    linarith only [hl.derivative, mul_pos hD hl.positive,
      mul_nonneg (mul_nonneg hb h.m_pos.le) h.F_pos.le]
  calc
    b * v.m * v.F = y - x := by unfold y; ring
    _ ≤ y * (log y - log x) := scaled_log hx hy
    _ ≤ y * log v.correction := mul_le_mul_of_nonneg_left hlog hy.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (Real.log_nonneg h.correction_ge)

/-- Choose the coefficient of the increasing displacement up to the
maximum allowed by the two derivative estimates. -/
theorem derivative_log (hq : Admissible q) {χ : ℝ}
    (hχ : 2 * q.r * factor (v.α ^ 2) b * (χ - 1) ≤ (1 + q.r) * b) :
    (1 - v.s + χ * v.s * v.X) / M' v.U ≤
      log (M' v.U / v.L₁ q.r) + log (factor (v.α ^ 2) b) := by
  let D := factor (v.α ^ 2) b
  have hM := M'_pos v.U
  have hr := hq.r_pos
  have h₁ := scaled_log h.L_pos (mul_pos hD hM)
  rw [Real.log_mul hD.ne' hM.ne'] at h₁
  have h₂ : D * z + b * v.m * v.F ≤ D * M' v.U *
      (log D + log (M' v.U) - log v.L) := by
    unfold D
    linarith only [h₁, hl.derivative]
  have h₃ := hl.correction_log h hb hD
  have h₄ : q.r * log (v.L₁ q.r) =
      q.r * log v.L - (1 - q.r) * log v.correction := by
    rw [h.log_L₁]
    field_simp
  rw [Real.log_div hM.ne' (h.L₁_pos _).ne', div_le_iff₀ hM, mul_assoc χ, ← h.mF_eq]
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hr) hD)).mp
  unfold D at h₂
  linarith only [mul_le_mul_of_nonneg_left h₂ hr.le,
    mul_le_mul_of_nonneg_left h₃ hq.one_sub_r.le,
    congrArg (fun u => factor (v.α ^ 2) b * M' v.U * u) h₄,
    mul_le_mul_of_nonneg_left hl.position (mul_pos hr hD).le,
    mul_le_mul_of_nonneg_right hχ (mul_pos h.m_pos h.F_pos).le]

end LandingEstimate

/-- The high range gives a proportion at least one half. We can use
`χ = 2`, so the position term is at least one. -/
theorem gain_high (h : Bounds v) (c : Chain v) {z : ℝ}
    (hl : LandingEstimate v (v.α ^ 2) z)
    (hw : 9 / 16 < v.α ^ 2) (hu : v.U ∈ Icc 0.48 0.89) :
    G₀ row₁ (v.α ^ 2) v.U .high ≤ gain v row₁ := by
  have hd := factor_pos (sq_nonneg v.α) h.sq_le
  have hχ : 2 * row₁.r * factor (v.α ^ 2) (v.α ^ 2) * (2 - 1) ≤
      (1 + row₁.r) * v.α ^ 2 := by
    rw [factor_self]
    norm_num [row₁]
    linarith only [hw]
  have h₁ := hl.derivative_log h (sq_nonneg _) hd admissible₁ hχ
  have hx : 1 / 2 ≤ v.X :=
    (le_div_iff₀ h.τ_pos).mpr (by linarith only [h.F_two, c.τ_high hw])
  have h₂ : 1 / M' v.U ≤ (1 - v.s + 2 * v.s * v.X) / M' v.U := by
    apply div_le_div_of_nonneg_right _ (M'_pos _).le
    linarith only [mul_le_mul_of_nonneg_left hx h.s_pos.le]
  have h₃ := Real.log_le_log hd (factor_high_exp hw h.sq_le)
  rw [Real.log_exp] at h₃
  have h₄ := gain_lower h c (.high hw hu)
  have h₅ := mul_nonneg (div_nonneg (mul_pos (by norm_num : (0 : ℝ) < 2)
    admissible₁.one_add_e).le admissible₁.r_pos.le) (sq_nonneg (v.X - row₁.X₀))
  rw [G₀, ← inv_M']
  linarith only [h₁, h₂, h₃, h₄, h₅]

/-- The largest coefficient we use in the low range. The first entry
keeps `1 - χ X₀` nonnegative. -/
def χ (q : Weights) (w : ℝ) : ℝ := min (1 / q.X₀) (1 + 2.4 * w)

theorem χ_pos (hq : Admissible q) {w : ℝ} (hw : 0 ≤ w) : 0 < χ q w :=
  lt_min (div_pos zero_lt_one hq.X₀_pos) (by positivity)

theorem χ_eq (hq : Admissible q) (w : ℝ) :
    1 - χ q w * q.X₀ = max 0 (1 - (1 + 2.4 * w) * q.X₀) := by
  unfold χ
  rcases le_total (1 / q.X₀) (1 + 2.4 * w) with h | h
  · rw [min_eq_left h, div_mul_cancel₀ _ hq.X₀_pos.ne', sub_self, max_eq_left]
    exact sub_nonpos.mpr ((div_le_iff₀ hq.X₀_pos).mp h)
  · rw [min_eq_right h, max_eq_right]
    exact sub_nonneg.mpr ((le_div_iff₀ hq.X₀_pos).mp h)

theorem Choice.curvature {α U : ℝ} (h : Choice α U q C i) : CurvatureBounds q := by
  cases h <;> first | exact curvature₁ | exact curvature₂

/-- The ratio `bLow / D ≥ 1.45 w` permits the second entry of `χ` in
both rows. -/
theorem χ_allowed {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 9 / 16) (hq : CurvatureBounds q) :
    2 * q.r * factor w (bLow w) * (χ q w - 1) ≤ (1 + q.r) * bLow w := by
  have hd := factor_pos hw (bLow_lt hw hw').le
  have hr := hq.r_pos
  have hb := factor_low_ratio hw hw'
  have ha : 4.8 * q.r ≤ 1.45 * (1 + q.r) := by linarith only [hq.r_le]
  have hx : χ q w ≤ 1 + 2.4 * w := min_le_right _ _
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hw hd.le),
    mul_le_mul_of_nonneg_left hb (add_pos zero_lt_one hr).le,
    mul_le_mul_of_nonneg_left hx (mul_pos hr hd).le]

/-- Completing the square in `X - X₀` preserves the useful part of the
quadratic loss from the elimination lemma. -/
theorem square_loss (hq : Admissible q) (x z : ℝ) :
    -(q.r / (8 * (1 + q.e)) * z ^ 2) ≤ 2 * (1 + q.e) / q.r * x ^ 2 + z * x := by
  have hr := hq.r_pos
  have he := hq.one_add_e
  field_simp
  linarith only [sq_nonneg (4 * (1 + q.e) * x + q.r * z)]

theorem gain_linear (h : Bounds v) (c : Chain v) (hq : Choice v.α v.U q C .low)
    {z : ℝ} (hl : LandingEstimate v (bLow (v.α ^ 2)) z) (hw : v.α ^ 2 ≤ 9 / 16) :
    1 / M' v.U - (1 - χ q (v.α ^ 2) * q.X₀) * (v.s / M' v.U)
      - q.r / (8 * (1 + q.e)) * (χ q (v.α ^ 2) * (v.s / M' v.U)) ^ 2 ≤
      gain v q + log (factor (v.α ^ 2) (bLow (v.α ^ 2))) := by
  have hb := (sq_nonneg v.α).trans (bLow_ge (sq_nonneg v.α) h.sq_le)
  have h₁ := hl.derivative_log h hb (low_pos v hw) hq.admissible
    (χ_allowed (sq_nonneg _) hw hq.curvature)
  have h₂ := square_loss hq.admissible (v.X - q.X₀) (χ q (v.α ^ 2) * (v.s / M' v.U))
  have h₃ := gain_lower h c hq
  have ht : (1 - v.s + χ q (v.α ^ 2) * v.s * v.X) / M' v.U =
      1 / M' v.U - (1 - χ q (v.α ^ 2) * q.X₀) * (v.s / M' v.U)
        + χ q (v.α ^ 2) * (v.s / M' v.U) * (v.X - q.X₀) := by ring
  rw [ht] at h₁
  linarith only [h₁, h₂, h₃]

/-- Substitution of the uniform bound and `χ ≤ 1 / X₀`. The last
numerical comparison is independent of `α`, `U` and the landing. -/
theorem quadratic_error (h : Bounds v) (hq : Choice v.α v.U q C .low)
    (hs : v.s / M' v.U ≤ 0.26 * v.U) :
    q.r / (8 * (1 + q.e)) * (χ q (v.α ^ 2) * (v.s / M' v.U)) ^ 2 ≤
      0.012 * v.U ^ 2 := by
  have h₁ := div_pos h.s_pos (M'_pos v.U)
  have h₂ := χ_pos hq.admissible (sq_nonneg v.α)
  have h₃ : χ q (v.α ^ 2) * (v.s / M' v.U) ≤ 1 / q.X₀ * (0.26 * v.U) :=
    mul_le_mul (min_le_left _ _) hs h₁.le (div_pos zero_lt_one hq.admissible.X₀_pos).le
  have hb : q.r / (8 * (1 + q.e)) * (1 / q.X₀ * 0.26) ^ 2 ≤ 0.012 := by
    cases hq <;> norm_num [row₁, row₂, Weights.e, Weights.X₀]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos h₂ h₁).le h₃ 2)
    (div_nonneg hq.admissible.r_pos.le
      (mul_pos (by norm_num) hq.admissible.one_add_e).le))
  rw [← mul_assoc (1 / q.X₀), mul_pow (_ * _) v.U, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

/-- The low range estimate for a single turn with large landing derivative. -/
theorem gain_low (h : Bounds v) (c : Chain v) (hc : Cycle v) (hwidth : v.Widths)
    (hq : Choice v.α v.U q C .low) {z : ℝ}
    (hl : LandingEstimate v (bLow (v.α ^ 2)) z) (hw : v.α ^ 2 ≤ 9 / 16) :
    G₀ q (v.α ^ 2) v.U .low ≤ gain v q := by
  have hs := uniform_displacement h c hc hw hwidth hl
  have h₁ := gain_linear h c hq hl hw
  rw [χ_eq hq.admissible] at h₁
  have h₂ := quadratic_error h hq hs
  have h₃ := Real.log_le_log (low_pos v hw) (factor_low_exp (sq_nonneg v.α) hw)
  rw [Real.log_exp] at h₃
  have h₄ := mul_le_mul_of_nonneg_left hs
    (le_max_left (0 : ℝ) (1 - (1 + 2.4 * v.α ^ 2) * q.X₀))
  rw [G₀, P₀, ← inv_M']
  apply (min_le_right _ _).trans
  linarith only [h₁, h₂, h₃, h₄]

/-- When the landing derivative is small, the constant entry in the
minimum suffices. -/
theorem gain_small_derivative {p : Prefix} (h : Bounds v) (c : Chain v)
    (k : PrefixBounds v p) (hq : Choice v.α v.U q C .low) (hμ : p.μ ≤ 1.85) :
    G₀ q (v.α ^ 2) v.U .low ≤ gain v q := by
  have h₁ := Real.log_le_log h.L_pos ((k.L_landing h).trans
    (mul_le_mul_of_nonneg_left hμ (exp_pos _).le))
  rw [Real.log_mul (exp_pos _).ne' (by norm_num), Real.log_exp] at h₁
  have h₂ : log 1.85 < 0.616 := by
    apply log_upper 0 <;> norm_num [upper, series]
  rw [G₀]
  apply (min_le_left _ _).trans
  apply le_trans _ (gain_log_lower h c hq)
  rw [log_M']
  linarith only [h₁, h₂]

/-- One additional turn already gives `log 2` in the gain. This is
larger than the required bound throughout both intervals. -/
theorem gain_extra_turn {p : Prefix} (h : Bounds v) (c : Chain v) (k : PrefixBounds v p)
    (hq : Choice v.α v.U q C i) (hj : p.turns ≠ 0) :
    G₀ q (v.α ^ 2) v.U i ≤ gain v q := by
  have hD := factor_pos (sq_nonneg v.α) h.sq_le
  have hM := M'_pos v.U
  have h₁ := Real.log_le_log h.L_pos (k.L_half h hj)
  rw [Real.log_div (mul_pos hD hM).ne' (by norm_num), Real.log_mul hD.ne' hM.ne'] at h₁
  have h₂ := Real.log_nonpos hD.le (show factor (v.α ^ 2) (v.α ^ 2) ≤ 1 by
    rw [factor_self]; nlinarith)
  have h₃ : log 2 ≤ gain v q := by linarith only [h₁, h₂, gain_log_lower h c hq]
  apply le_trans _ h₃
  cases hq with
  | first _ _ | second _ _ =>
    rw [G₀]
    exact (min_le_left _ _).trans (by linarith only [Real.log_two_gt_d9])
  | high hw hu =>
    rw [G₀]
    have he : exp (-1 - v.U) < 0.23 := by
      apply lt_of_le_of_lt (Real.exp_le_exp.mpr (show -1 - v.U ≤ -1.48 by
        linarith only [hu.1]))
      apply exp_upper (-3) <;> norm_num [lower, series]
    linarith only [h.sq_le, he, Real.log_two_gt_d9]

/-- **Displacement and change of the derivative** (Lemma 21.2). -/
theorem gain_estimate {p : Prefix} (h : Bounds v) (c : Chain v) (hc : Cycle v)
    (k : PrefixBounds v p) (hq : Choice v.α v.U q C i) :
    G₀ q (v.α ^ 2) v.U i ≤ gain v q := by
  by_cases hj : p.turns = 0
  · cases i with
    | high =>
      cases hq with
      | high hw hu => exact gain_high h c (k.landing_high h hj) hw hu
    | low =>
      rcases le_total p.μ 1.85 with hμ | hμ
      · exact gain_small_derivative h c k hq hμ
      have hw : v.α ^ 2 ≤ 9 / 16 := by cases hq with
        | first hw _ | second hw _ => exact hw
      exact gain_low h c hc (k.widths h) hq (k.landing_low h hj hw hμ) hw
  · exact gain_extra_turn h c k hq hj

end RealPowers.Last
