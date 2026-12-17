import EntropyRealPowers.LastLengths
import EntropyRealPowers.LastMeans

/-!
# Elimination of the inverse derivatives

The identity for `F` and the bound for the three lengths give two lower
bounds on `p Q`. A weighted mean keeps both of them. Multiplication by
`Q / p` then removes `p`. Another weighted mean removes the two
displacements and keeps track of the loss when their proportions are
different from the maximizing ones.
-/

noncomputable section

namespace RealPowers.Last

open Real

variable {v : Data} {q : Weights}

namespace Bounds

variable (h : Bounds v)

include h

theorem J_gt (hw : v.Widths) : 1 < v.J := by
  have hb := div_pos h.bar_pos (mul_pos (mul_pos h.Q_pos h.h_pos) h.h_sub_pos)
  have ha := lt_of_lt_of_le (lt_add_of_pos_right _ hb) hw
  rw [div_lt_div_iff₀ (mul_pos h.U_pos h.C_pos) h.R_pos, one_mul] at ha
  exact (one_lt_div (mul_pos (mul_pos (by norm_num) h.p_pos) h.R_pos)).mpr ha

theorem R_sub_pos : 0 < R₀ v.U - v.U / 2 := by
  linarith only [R₀_one h.U_pos, h.U_le]

/-- The first representation of the quotient, a sum of three positive
terms. The simplification uses `E = 2p / (d - c)`. -/
theorem Q_div_p_sum :
    Q v.α v.U / v.p =
      R₀ v.U - v.U / 2 + R₀ v.U * (v.J - 1) + v.U / v.E := by
  have hp := h.p_pos
  have hR := h.R_pos
  have hd := sub_pos.mpr h.c_lt
  unfold Q Data.J Data.C Data.E tangent
  field_simp
  ring

/-- This representation keeps `C = c + p + α`, with a small weight. -/
theorem Q_div_p_product :
    Q v.α v.U / v.p = 2 * Q v.α v.U * R₀ v.U * v.J / (v.U * v.C) := by
  have hp := h.p_pos
  have hR := h.R_pos
  have hU := h.U_pos
  have hC := h.C_pos
  unfold Data.J
  field_simp

/-- Clear the denominator of the tangent integral. -/
theorem F_identity :
    v.p * Q v.α v.U * v.F * (1 - v.h) = v.U * v.correction := by
  have hp := h.p_pos
  have hL := h.L_pos
  have hden : Q v.α v.U * (1 - v.h) - v.ν * v.barΛ * v.U / 2 =
      v.U * (d v.α v.U - v.a₁) / 2 := by
    rw [h.Q_eq_last, Data.a₁]
    ring
  have hd := div_pos (mul_pos h.U_pos (sub_pos.mpr h.a_lt)) (show (0 : ℝ) < 2 by norm_num)
  have ht : v.p * v.F * (Q v.α v.U * (1 - v.h) - v.ν * v.barΛ * v.U / 2) = v.U := by
    rw [Data.F, h.tangent_eq, mul_div_cancel₀ _ hp.ne', hden, div_mul_cancel₀ _ hd.ne']
  have hc : v.correction = 1 + v.ν * v.p * v.F * v.barΛ / 2 := by
    unfold Data.correction Data.m Data.Λ
    field_simp
  rw [hc]
  linarith only [ht]

/-- The first lower bound, here an equality, in logarithmic form. -/
theorem first_log :
    log v.p + log (Q v.α v.U) =
      log v.U - log v.F + log v.correction - log (1 - v.h) := by
  have ht := congrArg log h.F_identity
  rw [Real.log_mul (mul_pos (mul_pos h.p_pos h.Q_pos) h.F_pos).ne' h.h_sub_pos.ne',
    Real.log_mul (mul_pos h.p_pos h.Q_pos).ne' h.F_pos.ne',
    Real.log_mul h.p_pos.ne' h.Q_pos.ne', Real.log_mul h.U_pos.ne' h.correction_pos.ne'] at ht
  linarith only [ht]

/-- Multiply the unused fraction of the length by `p L`. This gives
a bound for the product `m` in which the factor `J - 1` is retained. -/
theorem m_bound (hw : v.Widths) :
    v.m * R₀ v.U * v.J ≤ v.L * v.p * Q v.α v.U * v.h * (1 - v.h) * (v.J - 1) := by
  have hJ := zero_lt_one.trans (h.J_gt hw)
  have hR := h.R_pos
  have hp := h.p_pos
  have hL := h.L_pos
  have hU := h.U_pos
  have hC := h.C_pos
  have ha : 2 * v.p / (v.U * v.C) = 1 / (R₀ v.U * v.J) := by
    unfold Data.J
    field_simp
  have hb : v.barΛ / (Q v.α v.U * v.h * (1 - v.h)) ≤ (v.J - 1) / (R₀ v.U * v.J) := by
    unfold Data.Widths at hw
    rw [ha] at hw
    apply le_trans (le_sub_iff_add_le'.mpr hw)
    exact le_of_eq (by field_simp)
  rw [div_le_div_iff₀ (mul_pos (mul_pos h.Q_pos h.h_pos) h.h_sub_pos) (mul_pos hR hJ)] at hb
  unfold Data.m Data.Λ
  linarith only [mul_le_mul_of_nonneg_left hb (mul_pos hp hL).le]

theorem second_log (hw : v.Widths) :
    log v.m + log (R₀ v.U) + log v.J - log v.L - log v.h - log (1 - v.h) - log (v.J - 1)
      ≤ log v.p + log (Q v.α v.U) := by
  have hj := h.J_gt hw
  have hm := h.m_pos
  have hR := h.R_pos
  have hJ := zero_lt_one.trans hj
  have hL := h.L_pos
  have hp := h.p_pos
  have hQ := h.Q_pos
  have hh := h.h_pos
  have hh' := h.h_sub_pos
  have hJ' := sub_pos.mpr hj
  have hl := Real.log_le_log (by positivity) (h.m_bound hw)
  simp (disch := positivity) only [Real.log_mul] at hl
  linarith only [hl]

end Bounds

/-- The geometric mean of the two lower bounds on `p Q`. The terms
containing `L` and the correction factor combine into `log L₁`. -/
theorem weighted_product (h : Bounds v) (hw : v.Widths) (hq : Admissible q) :
    (1 - q.r) * (log v.U - log v.F) + q.r * (log v.m + log (R₀ v.U) - log (v.L₁ q.r))
      - q.r * log v.h - log (1 - v.h) + q.r * (log v.J - log (v.J - 1))
      ≤ log v.p + log (Q v.α v.U) := by
  have hr := hq.r_pos
  have hL : q.r * log (v.L₁ q.r) = q.r * log v.L - (1 - q.r) * log v.correction := by
    rw [h.log_L₁]
    field_simp
  have h₁ := congrArg (fun z => (1 - q.r) * z) h.first_log
  have h₂ := mul_le_mul_of_nonneg_left (h.second_log hw) hr.le
  linarith only [h₁, h₂, hL]

/-- Apply the weighted inequality for the three summands before
inserting the second representation of `Q / p`. -/
theorem weighted_quotient (h : Bounds v) (hw : v.Widths) (hq : Admissible q) :
    (1 - q.η) * log (1 - q.η) + q.a * (log (R₀ v.U - v.U / 2) - log q.a)
      + q.b * (log (R₀ v.U) + log (v.J - 1) - log q.b)
      + q.c * (log v.U - log v.E - log q.c)
      + q.η * (log 2 + log (Q v.α v.U) + log (R₀ v.U) + log v.J - log v.U - log v.C)
      ≤ log (Q v.α v.U) - log v.p := by
  have hj := h.J_gt hw
  have hJ := zero_lt_one.trans hj
  have hJ' := sub_pos.mpr hj
  have hQ := h.Q_pos
  have hR := h.R_pos
  have hp := h.p_pos
  have hE := h.E_pos
  have hU := h.U_pos
  have hC := h.C_pos
  have hsum := mean_three hq.a_pos hq.b_pos hq.c_pos h.R_sub_pos
    (mul_pos hR hJ') (div_pos hU hE) h.Q_div_p_sum.symm hq.total
  have hprod := congrArg log h.Q_div_p_product
  simp (disch := positivity) only [Real.log_div, Real.log_mul] at hsum hprod
  linarith only [hsum, congrArg (fun z => q.η * z) hprod]

/-- The logarithm of the right side in the elimination lemma. -/
def logLower (v : Data) (q : Weights) : ℝ :=
  q.logC + q.a * log (R₀ v.U - v.U / 2) + (q.b + q.r + q.η) * log (R₀ v.U)
    + (1 + q.e - q.η) * log v.U - q.r * log (v.L₁ q.r)
    + 2 * (1 + q.e) * (v.X - q.X₀) ^ 2

/-- The logarithm of its left side. We use the identity
`m^e τ^(1+e) = s^e τ` before taking logarithms. -/
def logUpper (v : Data) (q : Weights) : ℝ :=
  (2 - q.η) * log (Q v.α v.U) + q.η * log v.C + q.e * log v.s + log v.τ

/-- **Elimination of the inverse derivatives** (Lemma 21.1) after taking
logarithms. Adding the two weighted bounds cancels `log p`. The maxima
for `h` and `J` and the loss for the proportions remove all remaining
variables except those in `logLower` and `logUpper`. -/
theorem eliminate_log (h : Bounds v) (hw : v.Widths) (ha : v.Areas) (hq : Admissible q) :
    logLower v q ≤ logUpper v q := by
  have h₁ := weighted_product h hw hq
  have h₂ := weighted_quotient h hw hq
  have h₃ := remove_h hq.r_pos h.h_pos h.h_lt
  have h₄ := remove_J hq.b_pos hq.br hq.η_nonneg (h.J_gt hw)
  have h₅ := remove_areas h ha hq
  unfold logLower logUpper Weights.logC
  rw [Data.s, Real.log_mul h.m_pos.ne' h.τ_pos.ne']
  unfold Weights.e at h₅ ⊢
  linarith only [h₁, h₂, h₃, h₄, h₅]

/-- The constant in multiplicative form. The factor `c^(2c)` contains
one copy from the three summands and one from the displacements. -/
def C₀ (q : Weights) : ℝ :=
  2 ^ q.η * (1 - q.η) ^ (1 - q.η) * (1 + q.r) ^ (1 + q.r) * (1 + q.e) ^ (1 + q.e) /
    (q.a ^ q.a * q.b ^ q.b * q.c ^ (2 * q.c) * q.r ^ q.r * (1 - q.r) ^ (1 - q.r)) *
    ((q.r + q.η) ^ (q.r + q.η) /
      ((q.b + q.η) ^ (q.b + q.η) * (q.r - q.b) ^ (q.r - q.b)))

theorem C₀_pos (hq : Admissible q) : 0 < C₀ q := by
  have ha := hq.a_pos
  have hb := hq.b_pos
  have hc := hq.c_pos
  have hr := hq.r_pos
  have he := hq.one_add_e
  have hη := hq.η_nonneg
  have hη' := hq.one_sub_η
  have hr' := hq.one_sub_r
  have hbr := sub_pos.mpr hq.br
  unfold C₀
  positivity

theorem log_C₀ (hq : Admissible q) : log (C₀ q) = q.logC := by
  have ha := hq.a_pos
  have hb := hq.b_pos
  have hc := hq.c_pos
  have hr := hq.r_pos
  have he := hq.one_add_e
  have hη := hq.η_nonneg
  have hη' := hq.one_sub_η
  have hr' := hq.one_sub_r
  have hbr := sub_pos.mpr hq.br
  unfold C₀ Weights.logC
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow]
  ring

/-- The original multiplicative form of the lemma, including the strict
bounds on the proportion. -/
theorem eliminate (h : Bounds v) (hw : v.Widths) (ha : v.Areas) (hq : Admissible q) :
    0 < v.X ∧ v.X < 1 ∧
    C₀ q * (R₀ v.U - v.U / 2) ^ q.a * R₀ v.U ^ (q.b + q.r + q.η)
      * v.U ^ (1 + q.e - q.η) / v.L₁ q.r ^ q.r * exp (2 * (1 + q.e) * (v.X - q.X₀) ^ 2)
      ≤ Q v.α v.U ^ (2 - q.η) * v.C ^ q.η * v.m ^ q.e * v.τ ^ (1 + q.e) := by
  refine ⟨h.X_pos, h.X_lt ha, ?_⟩
  have h₁ := C₀_pos hq
  have h₂ := h.R_sub_pos
  have hR := h.R_pos
  have hU := h.U_pos
  have hL := h.L₁_pos q.r
  have hQ := h.Q_pos
  have hC := h.C_pos
  have hm := h.m_pos
  have ht := h.τ_pos
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow,
    Real.log_exp, log_C₀ hq]
  have hg := eliminate_log h hw ha hq
  unfold logLower logUpper at hg
  rw [Data.s, Real.log_mul hm.ne' ht.ne'] at hg
  linarith only [hg]

end RealPowers.Last
