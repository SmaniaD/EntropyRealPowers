import EntropyRealPowers.LastUniform

/-!
# Constants for the short interval argument

The coefficient `K` in the two estimates of available length depends
on both inverse branches. We bound it by `K₀`, a function of the
critical order alone. In the low range a completed square gives each
of the required numerical bounds. In the high range the relevant
product increases up to the endpoint `α = 1`.
-/

noncomputable section

namespace RealPowers.Last.Short

open Real Numerics Set

/-- The coefficient multiplying the first logarithmic length. -/
def K (v : Data) : ℝ := ceiling (v.α ^ 2) * Q v.α v.U * v.C / 2

/-- An upper bound on `C` for `U ≤ 0.48`. -/
def C₀ (α : ℝ) := 1 + α + 0.24 * α ^ 2

/-- An upper bound on `Q` for `U ≤ 0.48`. -/
def Q₀ (α : ℝ) := 1 + 0.24 * α + 0.0192 * α ^ 2

/-- The upper bound on `K` used in the two comparisons. -/
def K₀ (α : ℝ) : ℝ := ceiling (α ^ 2) / 2 * C₀ α * Q₀ α

/-- The basic coefficient from the estimate on a landing. -/
def D (α : ℝ) : ℝ := factor (α ^ 2) (α ^ 2)

variable {v : Data} {α : ℝ}

theorem D_eq (α : ℝ) : D α = 1 - 5 * α ^ 2 / 12 := factor_self _

theorem D_pos (h : Bounds v) : 0 < D v.α := factor_pos (sq_nonneg _) h.sq_le

theorem K_pos (h : Bounds v) : 0 < K v :=
  div_pos (mul_pos (mul_pos (ceiling_pos _) h.Q_pos) h.C_pos) (by norm_num)

theorem C₀_ge (hα : 0 ≤ α) : 1 ≤ C₀ α := by
  unfold C₀
  linarith only [hα, sq_nonneg α]

theorem Q₀_ge (hα : 0 ≤ α) : 1 ≤ Q₀ α := by
  unfold Q₀
  linarith only [hα, sq_nonneg α]

theorem Q_le (h : Bounds v) (hu : v.U ≤ 0.48) : Q v.α v.U ≤ Q₀ v.α := by
  apply le_trans (Q_upper_poly h.α_pos h.U_pos)
  unfold Q₀
  linarith only [mul_le_mul_of_nonneg_left hu h.α_pos.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.U_pos.le hu 2) (sq_nonneg v.α)]

theorem C_le (h : Bounds v) (hc : Cycle v) (hu : v.U ≤ 0.48) : v.C ≤ C₀ v.α := by
  have hp : v.p ≤ 0.24 := by linarith only [h.p_le, hu]
  unfold Data.C C₀
  linarith only [hc.full (by linarith), mul_le_mul_of_nonneg_left hp (sq_nonneg v.α)]

theorem K_le (h : Bounds v) (hc : Cycle v) (hu : v.U ≤ 0.48) : K v ≤ K₀ v.α := by
  have h₁ := mul_le_mul (C_le h hc hu) (Q_le h hu) h.Q_pos.le
    (zero_le_one.trans (C₀_ge h.α_pos.le))
  unfold K K₀
  linarith only [mul_le_mul_of_nonneg_left h₁ (ceiling_pos (v.α ^ 2)).le]

theorem K₀_lower (h : Bounds v) : 2.1 < K₀ v.α := by
  have hT := ceiling_pos (v.α ^ 2)
  have hC := C₀_ge h.α_pos.le
  have hQ := Q₀_ge h.α_pos.le
  have h₁ : 2.1 < ceiling (v.α ^ 2) / 2 * C₀ v.α := by
    rcases le_total v.α 0.5 with hx | hx
    · have hw : v.α ^ 2 ≤ 1 / 4 := by nlinarith only [h.α_pos, hx]
      have ht : 4.5 < ceiling (v.α ^ 2) := by
        rw [ceiling, ite_eq_left (by linarith only [hw] : v.α ^ 2 ≤ 9 / 16)]
        apply lt_of_lt_of_le _ (Real.exp_le_exp.mpr
          (show 1.696 - 0.675 / 4 ≤ 1.696 - 0.675 * v.α ^ 2 by linarith only [hw]))
        apply exp_lower 2 <;> norm_num [upper, series]
      linarith only [ht, mul_le_mul_of_nonneg_left hC hT.le]
    · have hc : 1.5 ≤ C₀ v.α := by unfold C₀; linarith only [hx, sq_nonneg v.α]
      linarith only [ceiling_lower h.sq_le, mul_le_mul_of_nonneg_left hc hT.le]
  exact h₁.trans_le (le_mul_of_one_le_right (by linarith) hQ)

/-- We estimate the logarithm directly. The numerator of the derivative
of the difference is `x * (0.16 - 0.12 x - 0.0864 x²)`. -/
theorem log_C₀ (hα : 0 ≤ α) (hα' : α ≤ 0.75) :
    log (C₀ α) ≤ α - 0.18 * α ^ 2 := by
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun u => u - 0.18 * u ^ 2 - log (C₀ u))
      (x * (0.16 - 0.12 * x - 0.0864 * x ^ 2) / C₀ x) x := by
    intro x hx
    have hp := zero_lt_one.trans_le (C₀_ge hx)
    have hi := hasDerivAt_id' x
    have hs := hasDerivAt_pow 2 x
    apply ((hi.sub (hs.const_mul (0.18 : ℝ))).sub
      (((hi.const_add 1).add (hs.const_mul (0.24 : ℝ))).log hp.ne')).congr_deriv
    apply (eq_div_iff hp.ne').mpr
    unfold C₀ at hp ⊢
    simp only [Pi.add_apply]
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    norm_num
    ring
  have h₁ := le_of_nonneg_deriv hα (fun x hx => hd x hx.1) (by
    intro x hx
    apply div_nonneg (mul_nonneg hx.1 _) (zero_le_one.trans (C₀_ge hx.1))
    linarith only [hx.2, hα', pow_le_pow_left₀ hx.1 (hx.2.trans hα') 2])
  simpa [C₀] using h₁

theorem Q₀_exp (hα : 0 ≤ α) : Q₀ α ≤ exp (0.24 * α) := by
  apply le_trans _ (exp_quad (by positivity))
  unfold Q₀
  linarith only [sq_nonneg α]

theorem K₀_exp (h : Bounds v) (hw : v.α ^ 2 ≤ 9 / 16) :
    K₀ v.α ≤ 2.74 * exp (1.24 * v.α - 0.854 * v.α ^ 2) := by
  have hT := ceiling_pos (v.α ^ 2)
  have hC := zero_lt_one.trans_le (C₀_ge h.α_pos.le)
  have hQ := zero_lt_one.trans_le (Q₀_ge h.α_pos.le)
  have hl := Real.log_le_log hQ (Q₀_exp h.α_pos.le)
  rw [Real.log_exp] at hl
  have ht : 1.696 < log 2.74 + log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    apply log_lower 2 <;> norm_num [lower, series]
  unfold K₀
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_exp]
  rw [ceiling, ite_eq_left hw, Real.log_exp]
  linarith only [ht, hl, log_C₀ h.α_pos.le (low_α hw), sq_nonneg v.α]

theorem K₀_low (h : Bounds v) (hw : v.α ^ 2 ≤ 9 / 16) : K₀ v.α < 4.7 := by
  apply lt_of_le_of_lt (K₀_exp h hw)
  rw [mul_comm, ← lt_div_iff₀ (by norm_num : (0 : ℝ) < 2.74)]
  apply lt_of_le_of_lt (exp_le_exp.mpr (parabola v.α 1.24 0.854 (by norm_num)))
  apply exp_upper 0 <;> norm_num [lower, series]

theorem product_low (h : Bounds v) (hw : v.α ^ 2 ≤ 9 / 16) :
    D v.α * ceiling (v.α ^ 2) * Q₀ v.α < 5.56 := by
  have hd : D v.α ≤ exp (-(5 * v.α ^ 2 / 12)) := by
    rw [D_eq]
    linarith only [Real.add_one_le_exp (-(5 * v.α ^ 2 / 12))]
  have hT := ceiling_pos (v.α ^ 2)
  have hp := mul_le_mul (mul_le_mul_of_nonneg_right hd hT.le) (Q₀_exp h.α_pos.le)
    (zero_le_one.trans (Q₀_ge h.α_pos.le)) (mul_pos (exp_pos _) hT).le
  apply lt_of_le_of_lt hp
  rw [ceiling, ite_eq_left hw, ← Real.exp_add, ← Real.exp_add]
  have h₁ : -(5 * v.α ^ 2 / 12) + (1.696 - 0.675 * v.α ^ 2) + 0.24 * v.α ≤
      1.696 + 0.24 ^ 2 / (4 * 1.09) := by
    linarith only [sq_nonneg v.α, parabola v.α 0.24 1.09 (by norm_num)]
  apply lt_of_le_of_lt (exp_le_exp.mpr h₁)
  apply exp_upper 2 <;> norm_num [lower, series]

/-- Keep `D` in the comparison with `a` instead of using `D ≤ 1`. This
is important when the argument of the quadratic term is at least 1.6. -/
theorem gap_low (h : Bounds v) (hw : v.α ^ 2 ≤ 9 / 16)
    {a z : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hz : exp (1.24 ^ 2 / (4 * (0.854 + 5 * a / (12 * (1 - a))))) <
      z / (2.74 * (1 - a))) :
    D v.α * (1 - z / K₀ v.α) < a := by
  have haa := sub_pos.mpr ha'
  let b := 5 * a / (12 * (1 - a))
  have hb : 0 < b := by unfold b; positivity
  have hD := D_pos h
  have hK : 0 < K₀ v.α := by linarith only [K₀_lower h]
  have hgap : D v.α * (1 - z / K₀ v.α) < a ↔ K₀ v.α * (1 - a / D v.α) < z := by
    field_simp
    constructor <;> intro hu <;> linarith only [hu]
  rw [hgap]
  have hi : 1 + 5 * v.α ^ 2 / 12 ≤ 1 / D v.α := by
    rw [le_div_iff₀ hD, D_eq]
    linarith only [sq_nonneg (v.α ^ 2)]
  have h₁ : 1 - a / D v.α ≤ (1 - a) * exp (-(b * v.α ^ 2)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(b * v.α ^ 2)))
      (sub_nonneg.mpr ha'.le))
    have h₂ : (1 - a) * b = 5 * a / 12 := by unfold b; field_simp
    rw [show a / D v.α = a * (1 / D v.α) by ring]
    linarith only [mul_le_mul_of_nonneg_left hi ha.le, congrArg (fun y => y * v.α ^ 2) h₂]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ hK.le)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (K₀_exp h hw)
    (mul_pos (sub_pos.mpr ha') (exp_pos _)).le)
  have he := Real.exp_le_exp.mpr (parabola v.α 1.24 (0.854 + b) (by positivity))
  have h₂ := (lt_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr ha'))).mp (he.trans_lt hz)
  rw [show 2.74 * exp (1.24 * v.α - 0.854 * v.α ^ 2) *
      ((1 - a) * exp (-(b * v.α ^ 2))) = exp (1.24 * v.α - (0.854 + b) * v.α ^ 2) *
      (2.74 * (1 - a)) by
    rw [show 1.24 * v.α - (0.854 + b) * v.α ^ 2 =
      1.24 * v.α - 0.854 * v.α ^ 2 + -(b * v.α ^ 2) by ring, Real.exp_add]; ring]
  exact h₂

/-- The derivative of the product is positive on the whole unit
interval. We use this estimate only in the high range. -/
theorem high_C_exp (hα : 0 ≤ α) (hα' : α ≤ 1) :
    C₀ α * exp (1.475 - 0.28 * α ^ 2) ≤ 2.24 * exp 1.195 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun u => C₀ u * exp (1.475 - 0.28 * u ^ 2))
      ((1 + 0.48 * x - 0.56 * x * C₀ x) * exp (1.475 - 0.28 * x ^ 2)) x := by
    intro x
    have hi := hasDerivAt_id' x
    have hs := hasDerivAt_pow 2 x
    apply ((((hi.const_add 1).add (hs.const_mul (0.24 : ℝ))).mul
      (((hs.const_mul (0.28 : ℝ)).const_sub (1.475 : ℝ)).exp))).congr_deriv
    unfold C₀
    norm_num
    ring
  have h := le_of_nonneg_deriv hα' (fun x _ => hd x) (by
    intro x hx
    have hx' := hα.trans hx.1
    have hc : C₀ x ≤ 2.24 := by
      unfold C₀
      linarith only [hx.2, pow_le_pow_left₀ hx' hx.2 2]
    apply mul_nonneg _ (exp_pos _).le
    linarith only [hx.2, mul_le_mul_of_nonneg_left hc hx'])
  norm_num [C₀] at h ⊢
  exact h

theorem Q₀_upper (h : Bounds v) : Q₀ v.α ≤ 1.26 := by
  unfold Q₀
  linarith only [h.α_lt, h.sq_le]

theorem D_high (hw : 9 / 16 < α ^ 2) : D α ≤ 49 / 64 := by
  rw [D_eq]
  linarith only [hw]

theorem K₀_high (h : Bounds v) (hw : 9 / 16 < v.α ^ 2) : K₀ v.α < 4.7 := by
  have he : exp 1.195 < 7.41 / 2.24 := by
    apply exp_upper 1 <;> norm_num [lower, series]
  have h₁ : C₀ v.α * ceiling (v.α ^ 2) ≤ 7.41 := by
    rw [ceiling, ite_eq_right (not_le.mpr hw)]
    linarith only [high_C_exp h.α_pos.le h.α_lt.le, he]
  unfold K₀
  linarith only [mul_le_mul h₁ (Q₀_upper h) (zero_le_one.trans (Q₀_ge h.α_pos.le))
    (by norm_num)]

/-- All four numerical bounds used in the comparison. -/
structure Estimates (v : Data) : Prop where
  upper : K₀ v.α < 4.7
  product : D v.α * ceiling (v.α ^ 2) * Q v.α v.U < 5.56
  first : D v.α * (1 - 1 / K₀ v.α) < 0.75
  second : D v.α * (1 - 1.6 / K₀ v.α) < 0.57

theorem estimates (h : Bounds v) (hu : v.U ≤ 0.48) : Estimates v := by
  have hD := D_pos h
  have hT := ceiling_pos (v.α ^ 2)
  have hQ := mul_le_mul_of_nonneg_left (Q_le h hu) (mul_pos hD hT).le
  rcases le_or_gt (v.α ^ 2) (9 / 16) with hw | hw
  · refine ⟨K₀_low h hw, hQ.trans_lt (product_low h hw), ?_, ?_⟩
    · apply gap_low h hw (by norm_num) (by norm_num)
      apply exp_upper 0 <;> norm_num [lower, series]
    · apply gap_low h hw (by norm_num) (by norm_num)
      apply exp_upper 0 <;> norm_num [lower, series]
  · have hk := K₀_high h hw
    have hk' := K₀_lower h
    have hp : 0 < K₀ v.α := by linarith
    have hh := D_high hw
    refine ⟨hk, ?_, ?_, ?_⟩
    · have h₁ := mul_le_mul hh (ceiling_high hw).le hT.le (by norm_num)
      linarith only [hQ, mul_le_mul h₁ (Q₀_upper h)
        (zero_le_one.trans (Q₀_ge h.α_pos.le)) (by norm_num)]
    · have hs : 1 - 1 / K₀ v.α ≤ 1 - 1 / 4.7 :=
        sub_le_sub_left (one_div_le_one_div_of_le hp hk.le) _
      linarith only [mul_le_mul_of_nonneg_left hs hD.le, hh]
    · have hs : 1 - 1.6 / K₀ v.α ≤ 1 - 1.6 / 4.7 :=
        sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) hp hk.le) _
      linarith only [mul_le_mul_of_nonneg_left hs hD.le, hh]

end RealPowers.Last.Short
