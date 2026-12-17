import EntropyRealPowers.LastData
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The bounds on the displacement from the chain of meetings

We derive the estimates on `s τ` and `log τ + (log s)/5` from the
bound on the chain quotient and the estimate at its starting point.
For the logarithmic bound, exponentiating first reduces the convexity
check in the critical order to a sum of two exponentials.
-/

noncomputable section

namespace RealPowers.Last

open Real Numerics Set

/-- The upper bound on the quotient, as a function of `w = α²`. -/
def ceiling (w : ℝ) : ℝ :=
  if w ≤ 9 / 16 then exp (1.696 - 0.675 * w) else exp (1.475 - 0.28 * w)

/-- Upper bound on the coefficient of the product of the two derivatives
in the estimate at the starting point. -/
def κ (w : ℝ) : ℝ :=
  if w ≤ 9 / 16 then (7 / 6) / (1 + 8 * w / 27) else 1

theorem ceiling_pos (w : ℝ) : 0 < ceiling w := by
  unfold ceiling
  split <;> exact exp_pos _

theorem ceiling_high {w : ℝ} (hw : 9 / 16 < w) : ceiling w < 3.74 := by
  rw [ceiling, ite_eq_right (not_le.mpr hw)]
  apply lt_of_le_of_lt (exp_le_exp.mpr (show 1.475 - 0.28 * w ≤ 1.3175 by linarith))
  apply exp_upper 1 <;> norm_num [lower, series]

theorem ceiling_upper {w : ℝ} (hw : 0 ≤ w) : ceiling w < 5.48 := by
  rcases le_or_gt w (9 / 16) with h | h
  · rw [ceiling, ite_eq_left h]
    apply lt_of_le_of_lt (exp_le_exp.mpr (show 1.696 - 0.675 * w ≤ 1.696 by linarith))
    apply exp_upper 2 <;> norm_num [lower, series]
  · linarith only [ceiling_high h]

theorem ceiling_lower {w : ℝ} (hw : w ≤ 1) : 3 < ceiling w := by
  apply lt_of_lt_of_le (show (3 : ℝ) < exp 1.195 by
    apply exp_lower 1 <;> norm_num [upper, series])
  unfold ceiling
  split <;> apply Real.exp_le_exp.mpr <;> linarith

theorem κ_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ κ w := by
  unfold κ
  split <;> positivity

theorem κ_le {w : ℝ} (hw : 0 ≤ w) : κ w ≤ 7 / 6 := by
  unfold κ
  split
  · exact div_le_self (by norm_num) (by linarith)
  · norm_num

/-- The logarithm of the denominator in `κ` supplies most of the
improvement from `0.675` to `0.41`. -/
theorem κ_ratio {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 9 / 16) :
    κ w / ceiling w ≤ 0.214 * exp (0.41 * w) := by
  have hd : 0 < 1 + 8 * w / 27 := by positivity
  have hlog : 0.265 * w ≤ log (1 + 8 * w / 27) := by
    apply le_trans _ (log_one_add_lower (by positivity))
    linarith only [hw, mul_le_mul_of_nonneg_left hw' hw]
  have hc : log (7 / 6 / 0.214) < 1.696 := by
    apply log_upper 2 <;> norm_num [upper, series]
  rw [Real.log_div (by norm_num) (by norm_num)] at hc
  rw [κ, ceiling, ite_eq_left hw', ite_eq_left hw']
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) (exp_pos _).ne', Real.log_div (by norm_num) hd.ne',
    Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp, Real.log_exp]
  linarith only [hc, hlog]

/-- Interpolate between `0` and `9 / 16` with the same coefficient for both
exponentials. This is the chord estimate used in the logarithmic bound. -/
theorem ceiling_chord {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 9 / 16) :
    0.931 * exp (-(0.17 + 0.14 * w)) + 0.214 * exp (0.41 * w) ≤ 1 := by
  let t := 16 * w / 9
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : 0 ≤ 1 - t := by dsimp [t]; linarith
  have hc (x y : ℝ) := convexOn_exp.2 (mem_univ x) (mem_univ y) ht' ht (sub_add_cancel _ _)
  have h₁ := hc (-0.17) (-0.24875)
  have h₂ := hc 0 (0.41 * 9 / 16)
  simp only [smul_eq_mul, exp_zero] at h₁ h₂
  rw [show (1 - t) * (-0.17) + t * (-0.24875) = -(0.17 + 0.14 * w) by
    unfold t; ring] at h₁
  rw [show (1 - t) * 0 + t * (0.41 * 9 / 16) = 0.41 * w by unfold t; ring] at h₂
  have h₃ : exp (-0.17) < 0.844 := by
    apply exp_upper (-1) <;> norm_num [lower, series]
  have h₄ : exp (-0.24875) < 0.78 := by
    apply exp_upper (-1) <;> norm_num [lower, series]
  have h₅ : exp (0.41 * 9 / 16) < 1.26 := by
    apply exp_upper 0 <;> norm_num [lower, series]
  linarith only [ht, ht', h₁, h₂, mul_le_mul_of_nonneg_left h₃.le ht',
    mul_le_mul_of_nonneg_left h₄.le ht, mul_le_mul_of_nonneg_left h₅.le ht]

/-- The estimate for the logarithm at the upper endpoint of the chain. -/
theorem ceiling_log {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 9 / 16) :
    log (0.931 * ceiling w / (ceiling w - κ w)) ≤ 0.17 + 0.14 * w := by
  have hT := ceiling_pos w
  have hd : 0 < ceiling w - κ w := by
    linarith only [κ_le hw, ceiling_lower (show w ≤ 1 by linarith)]
  have hr : 0.931 * exp (-(0.17 + 0.14 * w)) ≤ (ceiling w - κ w) / ceiling w := by
    rw [sub_div, div_self hT.ne']
    linarith only [κ_ratio hw hw', ceiling_chord hw hw']
  rw [Real.exp_neg] at hr
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  field_simp at hr ⊢
  exact hr

/-- Monotonicity in the quotient. The logarithm we need is, up to a
constant, one fifth of `6 log x - log (x-k)`. -/
theorem logarithm_at_ceiling {τ T k : ℝ} (hτ : 2 ≤ τ) (hT : τ ≤ T) (hk : k ≤ 7 / 6) :
    6 * log τ - log (τ - k) ≤ 6 * log T - log (T - k) := by
  apply le_of_nonneg_deriv (f := fun x => 6 * log x - log (x - k))
    (d := fun x => (5 * x - 6 * k) / (x * (x - k))) hT
  · intro x hx
    have hx' : 0 < x := by linarith only [hτ, hx.1]
    have hd : 0 < x - k := by linarith only [hτ, hk, hx.1]
    have hi := hasDerivAt_id' x
    apply (((hi.log hx'.ne').const_mul 6).sub ((hi.sub_const k).log hd.ne')).congr_deriv
    field_simp
    ring
  · intro x hx
    exact div_nonneg (by linarith only [hτ, hk, hx.1])
      (mul_nonneg (by linarith only [hx.1, hτ]) (by linarith only [hτ, hk, hx.1]))

/-- The alternatives at the starting point distinguish a positive
starting value from the exceptional initial step of the chain. -/
structure Chain (v : Data) : Prop where
  τ_ge : 2 ≤ v.τ
  τ_le : v.τ ≤ ceiling (v.α ^ 2)
  start : v.s ≤ 1 ∨ v.s ≤ (if v.α ^ 2 ≤ 9 / 16 then 0.931 else 1) + κ (v.α ^ 2) * v.m

variable {v : Data}

namespace Chain

variable (c : Chain v)

include c

theorem τ_upper : v.τ < 5.48 := c.τ_le.trans_lt (ceiling_upper (sq_nonneg v.α))

theorem τ_high (hw : 9 / 16 < v.α ^ 2) : v.τ < 3.74 :=
  c.τ_le.trans_lt (ceiling_high hw)

/-- Rearranging the bound on `s` is legitimate because `τ - κ` is positive. -/
theorem displacement (hw : v.α ^ 2 ≤ 9 / 16) :
    v.s ≤ 1 ∨ v.s ≤ 0.931 * v.τ / (v.τ - κ (v.α ^ 2)) := by
  rcases c.start with h | h
  · exact .inl h
  right
  rw [ite_eq_left hw] at h
  have ht : 0 < v.τ := by linarith only [c.τ_ge]
  have hd : 0 < v.τ - κ (v.α ^ 2) := by
    linarith only [κ_le (sq_nonneg v.α), c.τ_ge]
  rw [le_div_iff₀ hd]
  unfold Data.s at h ⊢
  linarith only [mul_le_mul_of_nonneg_right h ht.le]

/-- In the range with large quotient the displacement is at most `1.62`. -/
theorem displacement_small (hw : v.α ^ 2 ≤ 9 / 16) (ht : 2.75 ≤ v.τ) : v.s ≤ 1.62 := by
  rcases c.displacement hw with h | h
  · linarith only [h]
  have hk := κ_le (sq_nonneg v.α)
  apply h.trans
  rw [div_le_iff₀ (by linarith only [ht, hk] : 0 < v.τ - κ (v.α ^ 2))]
  linarith only [ht, hk]

/-- The product bound for the low range. After clearing the denominator,
the required quadratic inequality follows from its endpoint values. -/
theorem product_low (hw : v.α ^ 2 ≤ 9 / 16) : v.s * v.τ ≤ 6.5 := by
  have ht : 0 < v.τ := by linarith only [c.τ_ge]
  rcases c.displacement hw with h | h
  · linarith only [mul_le_mul_of_nonneg_right h ht.le, c.τ_upper]
  have hk := κ_le (sq_nonneg v.α)
  apply (mul_le_mul_of_nonneg_right h ht.le).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [c.τ_ge, hk] : 0 < v.τ - κ (v.α ^ 2))]
  linarith only [hk, c.τ_ge, c.τ_upper,
    mul_nonneg (sub_nonneg.mpr c.τ_ge) (sub_nonneg.mpr c.τ_upper.le)]

/-- The sharper estimate `5.11` in the high range is needed to restrict
the endpoint to `U < 0.89`. -/
theorem product_high (hw : 9 / 16 < v.α ^ 2) : v.s * v.τ ≤ 5.11 := by
  have ht : 0 < v.τ := by linarith only [c.τ_ge]
  have h : v.s ≤ 1 + v.m ∨ v.s ≤ 1 := by
    rcases c.start with h | h
    · exact .inr h
    · left
      simpa only [κ, ite_eq_right (not_le.mpr hw), one_mul] using h
  rcases h with h | h
  · have hd : 0 < v.τ - 1 := by linarith only [c.τ_ge]
    have h₁ : v.s ≤ v.τ / (v.τ - 1) := by
      rw [le_div_iff₀ hd]
      unfold Data.s at h ⊢
      linarith only [mul_le_mul_of_nonneg_right h ht.le]
    apply (mul_le_mul_of_nonneg_right h₁ ht.le).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    linarith only [c.τ_ge, c.τ_high hw,
      mul_nonneg (sub_nonneg.mpr c.τ_ge) (sub_nonneg.mpr (c.τ_high hw).le)]
  · linarith only [mul_le_mul_of_nonneg_right h ht.le, c.τ_high hw]

/-- The logarithmic product estimate in the second row. -/
theorem log_product (h : Bounds v) (hw : v.α ^ 2 ≤ 9 / 16) :
    log v.τ + (1 / 5) * log v.s ≤ log (ceiling (v.α ^ 2)) + (0.17 + 0.14 * v.α ^ 2) / 5 := by
  have hτ := Real.log_le_log h.τ_pos c.τ_le
  rcases c.displacement hw with hs | hs
  · have hl := Real.log_le_log h.s_pos hs
    rw [Real.log_one] at hl
    linarith only [hl, hτ, sq_nonneg v.α]
  have hk := κ_le (sq_nonneg v.α)
  have hd : 0 < v.τ - κ (v.α ^ 2) := by linarith only [hk, c.τ_ge]
  have hD : 0 < ceiling (v.α ^ 2) - κ (v.α ^ 2) := by linarith only [hd, c.τ_le]
  have hl := Real.log_le_log h.s_pos hs
  have ht := ceiling_log (sq_nonneg v.α) hw
  have hm := logarithm_at_ceiling c.τ_ge c.τ_le hk
  have hp := h.τ_pos
  have hT := ceiling_pos (v.α ^ 2)
  simp (disch := positivity) only [Real.log_div, Real.log_mul] at hl ht
  linarith only [hl, ht, hm]

end Chain

/-- If the logarithmic length were at least `0.89`, each tangent
integral would be larger than half the square root of `5.11`.
We use `1.131` to avoid taking a square root. -/
theorem long_tangent (h : Bounds v) (hw : 9 / 16 < v.α ^ 2) (hu : 0.89 ≤ v.U)
    {c : ℝ} (hc : v.α ^ 2 ≤ c) (hc' : c < d v.α v.U) :
    1.131 ≤ tangent v.α v.U c := by
  have hl : 0.89 * (1 - 0.89 / 6) ≤ v.U * (1 - v.U / 6) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h.U_le), hu]
  have hb := mul_le_mul hl hw.le (by norm_num)
    (le_trans (by norm_num : (0 : ℝ) ≤ 0.89 * (1 - 0.89 / 6)) hl)
  have hd := mul_le_mul_of_nonneg_right (d_upper h.α_pos h.U_pos) h.U_pos.le
  rw [add_mul, div_mul_cancel₀ _ h.U_pos.ne'] at hd
  rw [tangent, le_div_iff₀ (sub_pos.mpr hc')]
  apply (mul_le_mul_iff_left₀ h.U_pos).mp
  linarith only [hd, hb, hu, mul_le_mul_of_nonneg_right hc h.U_pos.le]

/-- The range of `U` when `w > 9 / 16`. Squaring the sum of the two
displacements and using `(p + Λ)² ≥ 4 p Λ` gives the contradiction. -/
theorem high_length (h : Bounds v) (c : Chain v) (ha : v.Areas) (hw : 9 / 16 < v.α ^ 2) :
    v.U < 0.89 := by
  by_contra! hu
  have hA := long_tangent h hw hu h.a_ge h.a_lt
  have hC := long_tangent h hw hu h.c_ge h.c_lt
  have hm := mul_le_mul_of_nonneg_left (show v.F + v.E / v.m ≤ v.τ from ha) h.m_pos.le
  rw [mul_add, mul_div_cancel₀ _ h.m_pos.ne'] at hm
  have hF : v.m * v.F = v.Λ * tangent v.α v.U v.a₁ := by
    have hp := h.p_pos
    unfold Data.m Data.F
    field_simp
  rw [hF, Data.E] at hm
  have hs : 1.131 * (v.p + v.Λ) ≤ v.s := by
    unfold Data.s
    linarith only [hm, mul_le_mul_of_nonneg_left hA h.Λ_pos.le,
      mul_le_mul_of_nonneg_left hC h.p_pos.le]
  have hs' := pow_le_pow_left₀ (mul_pos (by norm_num) (add_pos h.p_pos h.Λ_pos)).le hs 2
  have hs'' : v.s ^ 2 ≤ 5.11 * v.m := by
    have hu' := mul_le_mul_of_nonneg_right (c.product_high hw) h.m_pos.le
    unfold Data.s at hu' ⊢
    linarith only [hu']
  unfold Data.m at hs''
  linarith only [hs', hs'', sq_nonneg (v.p - v.Λ), mul_pos h.p_pos h.Λ_pos]

end RealPowers.Last
