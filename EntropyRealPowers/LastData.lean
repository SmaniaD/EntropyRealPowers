import EntropyRealPowers.LastHyperbolic
import EntropyRealPowers.ScalarDefinitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantities measured at the meeting with the partner

We keep the nine real numbers supplied by the two inverse branches
separate from their consequences. For example, `m`, `s`, `E` and `F` are
defined expressions, so the identity `s = m * τ` is preserved throughout
the argument. The variables `cNeg` and `barΛ` denote the two quantities
called `c₋` and `bar λ` in the proof of the three lengths.
-/

noncomputable section

namespace RealPowers.Last

open Real

/-- The values used in the two length and displacement estimates. -/
structure Data where
  α : ℝ
  U : ℝ
  p : ℝ
  c : ℝ
  cNeg : ℝ
  ν : ℝ
  L : ℝ
  barΛ : ℝ
  τ : ℝ

/-- The tangent integral `I_c(t)` in the variable `U = log t`. -/
def tangent (α U c : ℝ) : ℝ := 2 / (d α U - c)

namespace Data

variable (v : Data)

/-- The ordinary derivative of the increasing inverse at one. -/
def Λ : ℝ := v.L * v.barΛ

/-- The product of the absolute values of the two derivatives at one. -/
def m : ℝ := v.p * v.Λ

/-- The total displacement `1 - x`. -/
def s : ℝ := v.m * v.τ

/-- The logarithmic derivative at the beginning of the increasing inverse. -/
def a₁ : ℝ := v.cNeg - (1 - v.ν) * v.barΛ

/-- The denominator in the first length estimate, before multiplication by `U`. -/
def C : ℝ := v.c + v.p + v.α

/-- The division of the two remaining lengths. -/
def h : ℝ := (v.cNeg + v.α - v.barΛ) / (d v.α v.U + v.α)

/-- Lower bound for the displacement of the decreasing branch. -/
def E : ℝ := v.p * tangent v.α v.U v.c

/-- Lower bound for the displacement of the increasing branch divided by `m`. -/
def F : ℝ := tangent v.α v.U v.a₁ / v.p

/-- The part of the total displacement accounted for by the increasing branch. -/
def X : ℝ := v.F / v.τ

/-- The ratio between the upper bound on the sum of the two lengths
and the contribution of the first length. -/
def J : ℝ := v.U * v.C / (2 * v.p * R₀ v.U)

/-- The factor recording the change in the derivative of the prefix. -/
def correction : ℝ := 1 + v.ν * v.m * v.F / (2 * v.L)

/-- Effective derivative of the prefix for the weight `r`. -/
def L₁ (r : ℝ) : ℝ := v.L * v.correction ^ (-(1 - r) / r)

/-- The first inequality of the three lengths lemma. -/
def Widths : Prop :=
  2 * v.p / (v.U * v.C) + v.barΛ / (Q v.α v.U * v.h * (1 - v.h)) ≤ 1 / R₀ v.U

/-- The two displacement estimates after addition. -/
def Areas : Prop := v.F + v.E / v.m ≤ v.τ

end Data

/-- Bounds at the common endpoint before using the lengths of the three
pieces. All are scalar hypotheses, so the analytic estimates can be used
independently of the construction of the inverse branches. -/
structure Bounds (v : Data) : Prop where
  α_pos : 0 < v.α
  α_lt : v.α < 1
  U_pos : 0 < v.U
  U_le : v.U ≤ 1.28
  p_pos : 0 < v.p
  p_le : 2 * v.p ≤ v.U
  L_pos : 0 < v.L
  bar_pos : 0 < v.barΛ
  τ_pos : 0 < v.τ
  ν_pos : 0 < v.ν
  ν_le : v.ν ≤ 1
  c_ge : v.α ^ 2 ≤ v.c
  a_ge : v.α ^ 2 ≤ v.a₁
  c_lt : v.c < d v.α v.U
  neg_lt : v.cNeg < d v.α v.U
  neg_ge : 2 * v.barΛ < v.cNeg

variable {v : Data}

/-- Lower bound on a tangent integral when `c ≥ α²`. -/
theorem tangent_ge {α U c : ℝ} (hα : 0 < α) (hU : 0 < U) (hU' : U ≤ 1.28)
    (hc : α ^ 2 ≤ c) (hd : c < d α U) : U ≤ tangent α U c := by
  have ht : α ^ 2 * U / 6 ≤ α ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hU' (sq_nonneg α), sq_nonneg α]
  have hm : d α U - c ≤ 2 / U := by linarith only [d_upper hα hU, ht, hc]
  rw [tangent, le_div_iff₀ (sub_pos.mpr hd), mul_comm]
  exact (le_div_iff₀ hU).mp hm

namespace Bounds

variable (h : Bounds v)

include h

theorem Λ_pos : 0 < v.Λ := mul_pos h.L_pos h.bar_pos

theorem m_pos : 0 < v.m := mul_pos h.p_pos h.Λ_pos

theorem s_pos : 0 < v.s := mul_pos h.m_pos h.τ_pos

theorem C_pos : 0 < v.C := by
  unfold Data.C
  exact add_pos (add_pos_of_nonneg_of_pos ((sq_nonneg _).trans h.c_ge) h.p_pos) h.α_pos

theorem R_pos : 0 < R₀ v.U := zero_lt_one.trans_le (R₀_one h.U_pos)

theorem Q_pos : 0 < Q v.α v.U := Last.Q_pos h.α_pos h.U_pos

/-- The correction to the coefficient at the negative endpoint is
nonnegative and is subtracted. The original strict upper bound therefore
also makes the denominator for the corrected tangent positive. -/
theorem a_lt : v.a₁ < d v.α v.U := by
  have hl := mul_nonneg (sub_nonneg.mpr h.ν_le) h.bar_pos.le
  exact (sub_le_self v.cNeg hl).trans_lt h.neg_lt

theorem h_pos : 0 < v.h := by
  apply div_pos _ (add_pos (d_pos h.α_pos h.U_pos) h.α_pos)
  linarith only [h.neg_ge, h.α_pos, h.bar_pos]

theorem h_lt : v.h < 1 := by
  apply (div_lt_iff₀ (add_pos (d_pos h.α_pos h.U_pos) h.α_pos)).mpr
  linarith only [h.neg_lt, h.bar_pos]

theorem h_sub_pos : 0 < 1 - v.h := sub_pos.mpr h.h_lt

/-- The tangent estimate applies at both endpoints. The first length
carries a factor p, while the second carries the reciprocal factor. -/
theorem E_ge : v.p * v.U ≤ v.E :=
  mul_le_mul_of_nonneg_left (tangent_ge h.α_pos h.U_pos h.U_le h.c_ge h.c_lt) h.p_pos.le

theorem E_pos : 0 < v.E := (mul_pos h.p_pos h.U_pos).trans_le h.E_ge

theorem F_ge : v.U / v.p ≤ v.F :=
  div_le_div_of_nonneg_right (tangent_ge h.α_pos h.U_pos h.U_le h.a_ge h.a_lt) h.p_pos.le

theorem F_two : 2 ≤ v.F := ((le_div_iff₀ h.p_pos).mpr h.p_le).trans h.F_ge

theorem F_pos : 0 < v.F := (div_pos h.U_pos h.p_pos).trans_le h.F_ge

theorem X_pos : 0 < v.X := div_pos h.F_pos h.τ_pos

/-- The estimate for the two lengths leaves room for a strictly positive
term E/m. Dropping it gives F < τ, hence X < 1. -/
theorem X_lt (ha : v.Areas) : v.X < 1 := by
  apply (div_lt_one h.τ_pos).mpr
  exact (lt_add_of_pos_right _ (div_pos h.E_pos h.m_pos)).trans_le ha

theorem correction_ge : 1 ≤ v.correction :=
  le_add_of_nonneg_right (div_nonneg
    (mul_pos (mul_pos h.ν_pos h.m_pos) h.F_pos).le (mul_pos (by norm_num) h.L_pos).le)

theorem correction_pos : 0 < v.correction := zero_lt_one.trans_le h.correction_ge

theorem L₁_pos (r : ℝ) : 0 < v.L₁ r :=
  mul_pos h.L_pos (Real.rpow_pos_of_pos h.correction_pos _)

/-- Taking logarithms separates the original length from its correction.
The preceding positivity estimates justify both logarithms. -/
theorem log_L₁ (r : ℝ) :
    log (v.L₁ r) = log v.L - (1 - r) / r * log v.correction := by
  rw [Data.L₁, Real.log_mul h.L_pos.ne' (Real.rpow_pos_of_pos h.correction_pos _).ne',
    Real.log_rpow h.correction_pos]
  ring

/-- Replace F by the fraction X of τ. The product mτ is precisely the
quantity s used in the elimination of the inverse derivatives. -/
theorem mF_eq : v.m * v.F = v.s * v.X := by
  have hτ := h.τ_pos.ne'
  unfold Data.s Data.X
  field_simp

end Bounds

namespace Admissible

variable {q : Weights} (h : Admissible q)

include h

theorem r_pos : 0 < q.r := h.b_pos.trans h.br

theorem one_sub_r : 0 < 1 - q.r := by linarith only [h.half]

theorem one_add_e : 0 < 1 + q.e := by
  unfold Weights.e
  linarith only [h.c_pos, h.half]

theorem one_sub_η : 0 < 1 - q.η := h.total ▸ add_pos (add_pos h.a_pos h.b_pos) h.c_pos

theorem X₀_pos : 0 < q.X₀ := div_pos h.one_sub_r h.one_add_e

theorem X₀_lt : q.X₀ < 1 := by
  apply (div_lt_one h.one_add_e).mpr
  unfold Weights.e
  linarith only [h.c_pos]

end Admissible

end RealPowers.Last
