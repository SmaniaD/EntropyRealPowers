import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational bounds for the logarithm and the exponential

The tables in the last sections use only rational arguments. First divide
the argument by a power of two. Writing the resulting number as
`(1+t)/(1-t)` makes the odd power series for the logarithm useful even at
the right endpoint of `[1,2]`. We use seven terms and an explicit bound for
the remainder. All computations with decimals in this file are exact.

To check, for example, `Real.exp 1.696 < 5.48`, use
`apply Numerics.exp_upper 2 <;> norm_num [Numerics.lower, Numerics.series]`.
Here `2` was chosen because `5.48 / 2^2` belongs to `[1,2]`.
-/

noncomputable section

namespace RealPowers.Numerics

open Real

/-- Twice the first seven odd terms of the series for the inverse hyperbolic tangent. -/
def series (t : ℝ) : ℝ :=
  2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11 + t ^ 13 / 13)

/-- A lower bound for `log x` when `2^k ≤ x`. -/
def lower (x : ℝ) (k : ℤ) : ℝ :=
  let y := x / 2 ^ k
  series ((y - 1) / (y + 1)) + k * 0.6931471805 - |(k : ℝ)| * 0.0000000003

/-- The upper bound includes the remainder and the rounding error for `log 2`. -/
def upper (x : ℝ) (k : ℤ) : ℝ :=
  let y := x / 2 ^ k
  let t := (y - 1) / (y + 1)
  series t + 2 * (t ^ 15 / (1 - t ^ 2)) + k * 0.6931471805 + |(k : ℝ)| * 0.0000000003

/-- To use the series we need the lower endpoint `1` only. Taking `y ≤ 2`
as well gives `t ≤ 1/3`, making the remainder small. -/
theorem series_bounds {y : ℝ} (hy : 1 ≤ y) :
    let t := (y - 1) / (y + 1)
    series t ≤ log y ∧ log y ≤ series t + 2 * (t ^ 15 / (1 - t ^ 2)) := by
  let t := (y - 1) / (y + 1)
  have hd : 0 < y + 1 := by linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy) hd.le
  have ht' : t < 1 := (div_lt_iff₀ hd).mpr (by linarith)
  have hratio : (1 + t) / (1 - t) = y := by
    apply (div_eq_iff (sub_pos.mpr ht').ne').mpr
    dsimp [t]
    field_simp
    ring
  have hsum : (∑ i ∈ Finset.range 7, t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) =
      series t / 2 := by
    norm_num [Finset.sum_range_succ, series]
  have hlo := Real.sum_range_le_log_div ht ht' 7
  have hhi := Real.log_div_le_sum_range_add ht ht' 7
  rw [hratio, hsum] at hlo hhi
  norm_num at hhi
  change series t ≤ log y ∧ log y ≤ series t + 2 * (t ^ 15 / (1 - t ^ 2))
  exact ⟨by linarith, by linarith⟩

/-- An integer power of two contributes the same absolute error for either sign of `k`. -/
theorem log_bounds (k : ℤ) {x : ℝ} (hx : (2 : ℝ) ^ k ≤ x) :
    lower x k ≤ log x ∧ log x ≤ upper x k := by
  have hk : 0 < (2 : ℝ) ^ k := by positivity
  have herr : |log 2 - 0.6931471805| ≤ 0.0000000003 :=
    abs_le.mpr ⟨by linarith only [log_two_gt_d9], by linarith only [log_two_lt_d9]⟩
  have hscaled := mul_le_mul_of_nonneg_left herr (abs_nonneg (k : ℝ))
  rw [← abs_mul, abs_le] at hscaled
  have hs := series_bounds ((one_le_div hk).2 hx)
  dsimp only at hs
  rw [Real.log_div (hk.trans_le hx).ne' hk.ne', Real.log_zpow] at hs
  unfold lower upper
  dsimp only
  constructor <;> linarith

/-- Compare a rational number with the logarithm from below. -/
theorem log_lower (k : ℤ) {x a : ℝ} (hx : (2 : ℝ) ^ k ≤ x)
    (h : a < lower x k) : a < log x :=
  h.trans_le (log_bounds k hx).1

/-- Compare a rational number with the logarithm from above. -/
theorem log_upper (k : ℤ) {x a : ℝ} (hx : (2 : ℝ) ^ k ≤ x)
    (h : upper x k < a) : log x < a :=
  (log_bounds k hx).2.trans_lt h

/-- A check for a lower bound on an exponential. -/
theorem exp_lower (k : ℤ) {x a : ℝ} (hx : (2 : ℝ) ^ k ≤ x)
    (h : upper x k < a) : x < exp a :=
  (Real.log_lt_iff_lt_exp ((by positivity : 0 < (2 : ℝ) ^ k).trans_le hx)).mp
    (log_upper k hx h)

/-- A check for an upper bound on an exponential. -/
theorem exp_upper (k : ℤ) {x a : ℝ} (hx : (2 : ℝ) ^ k ≤ x)
    (h : a < lower x k) : exp a < x := by
  apply Real.exp_lt_exp.mpr (log_lower k hx h) |>.trans_eq
  exact Real.exp_log ((by positivity : 0 < (2 : ℝ) ^ k).trans_le hx)

end RealPowers.Numerics
