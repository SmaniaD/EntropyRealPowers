import EntropyRealPowers.LastLengths
import EntropyRealPowers.LastCoefficients

/-!
# Change of the derivative of the prefix

Each appended turn contributes its logarithmic derivative. The tangent
from the negative to the positive side makes the resulting logarithmic
derivative positive. We then compare the derivative at the two ends of
an interval using the derivative of `y P(y)`.
-/

noncomputable section

namespace RealPowers.Last

open Set Real

/-- The change of the logarithmic derivative under composition with
the last turn. Here `a` is `1 - δ H` for the old prefix and `b` is the
same quantity for the turn. -/
def appendDerivative (a b g p : ℝ → ℝ) (y : ℝ) : ℝ :=
  b y - y * p y / g y * (1 - a (g y))

/-- Conditions on a positive turn. The two endpoint functions are
`g(y) = G_C(-y^α)` and `f(y) = G_C(y^α)`. -/
structure Turn (t : ℝ) (b g f p : ℝ → ℝ) : Prop where
  maps : MapsTo g (Icc 1 t) (Icc 1 t)
  fixed : g t = t
  positive : ∀ y ∈ Icc 1 t, 0 < p y
  ordered : ∀ y ∈ Icc 1 t, 0 < f y ∧ f y < g y
  upper : ∀ y ∈ Icc 1 t, b y < 1
  chord : ∀ y ∈ Icc 1 t, 2 * y * p y / (g y - f y) ≤ b y

namespace Turn

variable {t : ℝ} {b g f p : ℝ → ℝ} (h : Turn t b g f p)

include h

theorem slope_lt {y : ℝ} (hy : y ∈ Icc 1 t) : y * p y / g y < b y := by
  have hy' := zero_lt_one.trans_le hy.1
  have hp := h.positive y hy
  have hf := (h.ordered y hy).1
  have hfg := (h.ordered y hy).2
  have hg := hf.trans hfg
  apply lt_of_lt_of_le _ (h.chord y hy)
  rw [div_lt_div_iff₀ hg (sub_pos.mpr hfg)]
  linarith only [mul_pos (mul_pos hy' hp) hf, mul_pos (mul_pos hy' hp) hg]

/-- One step in the proof of the derivative estimate for the prefix. -/
theorem append {a : ℝ → ℝ} (ha : ∀ y ∈ Icc 1 t, 0 < a y ∧ a y < 1) :
    ∀ y ∈ Icc 1 t, 0 < appendDerivative a b g p y ∧ appendDerivative a b g p y < 1 := by
  intro y hy
  have hg := h.maps hy
  have h₁ := div_pos (mul_pos (zero_lt_one.trans_le hy.1) (h.positive y hy))
    (zero_lt_one.trans_le hg.1)
  have h₂ := ha _ hg
  unfold appendDerivative
  constructor
  · exact sub_pos.mpr ((mul_le_of_le_one_right h₁.le (by linarith only [h₂.1])).trans_lt
      (h.slope_lt hy))
  · exact (sub_le_self _ (mul_nonneg h₁.le (sub_nonneg.mpr h₂.2.le))).trans_lt (h.upper y hy)

/-- Positivity and the strict upper bound hold after any number of
complete positive turns. -/
theorem all_prefixes {a : ℝ → ℝ} (ha : ∀ y ∈ Icc 1 t, 0 < a y ∧ a y < 1) (n : ℕ) :
    ∀ y ∈ Icc 1 t, 0 < ((fun u => appendDerivative u b g p)^[n] a) y ∧
      ((fun u => appendDerivative u b g p)^[n] a) y < 1 := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.append ih

/-- At the fixed endpoint a turn contracts by a factor smaller than one half. -/
theorem slope_half (ht : 1 ≤ t) : p t < 1 / 2 := by
  have he := right_mem_Icc.mpr ht
  have h₁ := (h.chord t he).trans_lt (h.upper t he)
  rw [div_lt_iff₀ (sub_pos.mpr (h.ordered t he).2), h.fixed] at h₁
  apply (mul_lt_mul_iff_right₀ (zero_lt_one.trans_le ht)).mp
  linarith only [h₁, (h.ordered t he).1]

/-- The chain rule gives a power of the endpoint slope for the derivative. -/
theorem product (P : ℝ → ℝ) (n : ℕ) :
    ((fun u : ℝ → ℝ => fun y => u (g y) * p y)^[n] P) t = P t * p t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', h.fixed, ih, pow_succ, mul_assoc]

end Turn

/-- Data at the prefix `B₀`. The number `turns` is `j-1`, the number of
copies of the turn retained after the last copy is removed. The symbol
`μ` denotes the derivative of the landing `B` at `t`, and `slope` the
derivative of one turn there. -/
structure Prefix where
  Y : ℝ
  Z : ℝ
  g : ℝ → ℝ
  P : ℝ → ℝ
  A : ℝ → ℝ
  μ : ℝ
  slope : ℝ
  turns : ℕ

/-- Hypotheses from the signed inverse, the prefix derivative and the
landing bounds. The derivative of the logarithm of `P` is written
without division by `P` in the field `derivP`. -/
structure PrefixBounds (v : Data) (p : Prefix) : Prop where
  tangents : ThreeTangents v p.Y p.Z
  left : p.g p.Y < 0
  middle : p.g p.Z = 1 - v.s
  z_pos : 0 < p.g (exp v.U)
  left_area : v.E ≤ 1 - p.g (exp v.U)
  right_area : v.m * v.F ≤ p.g (exp v.U) - p.g p.Z
  value_L : v.L = p.Z * p.P p.Z
  value_ν : v.ν = p.A p.Z
  deriv : ∀ y ∈ Icc p.Y (exp v.U), HasDerivAt p.g (p.P y) y
  derivP : ∀ y ∈ Icc p.Y (exp v.U),
    HasDerivAt p.P ((p.A y - 1) * p.P y / y) y
  P_pos : ∀ y ∈ Icc p.Y (exp v.U), 0 < p.P y
  A_pos : ∀ y ∈ Icc p.Y (exp v.U), 0 < p.A y
  endpoint : p.P (exp v.U) = p.μ * p.slope ^ p.turns
  slope_nonneg : 0 ≤ p.slope
  slope_half : p.slope ≤ 1 / 2
  μ_pos : 0 < p.μ
  landing : p.μ ≤ (exp 1 - p.g (exp v.U) / exp v.U) * (d v.α 1 - v.α ^ 2) / 2
  base : p.turns = 0 → ∀ y ∈ Icc p.Z (exp v.U), v.α ^ 2 ≤ p.A y
  strong : p.turns = 0 → v.α ^ 2 ≤ 9 / 16 → 1.85 ≤ p.μ →
    ∀ y ∈ Icc p.Z (exp v.U), bLow (v.α ^ 2) ≤ p.A y
  long : p.turns = 0 → v.α ^ 2 ≤ 9 / 16 → 1.85 ≤ p.μ →
    p.μ ≤ (exp 1 - p.g (exp v.U) / exp v.U) * (d v.α 1 - bLow (v.α ^ 2)) / 2

namespace PrefixBounds

variable {v : Data} {p : Prefix} (k : PrefixBounds v p) (h : Bounds v)

include k h

theorem areas : v.Areas := by
  apply Last.areas h k.left_area _ le_rfl
  rw [← k.middle]
  exact k.right_area

theorem widths : v.Widths := k.tangents.widths h

theorem left_right : p.Z ∈ Icc p.Y (exp v.U) :=
  ⟨(k.tangents.YZ h).le, (k.tangents.Z_lt h).le⟩

/-- Product differentiation in the ordinary coordinate gives the
derivative with respect to logarithmic length. -/
theorem product_deriv {x : ℝ} (hx : x ∈ Icc p.Y (exp v.U)) :
    HasDerivAt (fun y => y * p.P y) (p.A x * p.P x) x := by
  have hx' := (k.tangents.Y_pos h).trans_le hx.1
  apply ((hasDerivAt_id' x).mul (k.derivP x hx)).congr_deriv
  rw [mul_div_cancel₀ _ hx'.ne']
  ring

theorem product_mono : MonotoneOn (fun y => y * p.P y) (Icc p.Y (exp v.U)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun _ hx => (k.product_deriv h hx).continuousAt.continuousWithinAt)
    (fun _ hx => (k.product_deriv h (interior_subset hx)).hasDerivWithinAt)
  intro y hy
  exact (mul_pos (k.A_pos _ (interior_subset hy)) (k.P_pos _ (interior_subset hy))).le

/-- **The derivative of the prefix** (Lemma 20.1), the endpoint bound. -/
theorem L_endpoint : v.L ≤ exp v.U * p.μ * p.slope ^ p.turns := by
  have ht := k.left_right h
  rw [k.value_L, mul_assoc, ← k.endpoint]
  exact k.product_mono h ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2

theorem L_landing : v.L ≤ exp v.U * p.μ := by
  apply (k.L_endpoint h).trans
  exact mul_le_of_le_one_right (mul_pos (exp_pos v.U) k.μ_pos).le
    (pow_le_one₀ k.slope_nonneg (by linarith only [k.slope_half]))

/-- The displacement is bounded by integrating the derivative of
`y P(y)` on the same interval as the derivative of `g`. We compare the
two functions by subtracting them before applying the mean value theorem. -/
theorem change {b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ y ∈ Icc p.Z (exp v.U), b ≤ p.A y) :
    v.L + b * v.m * v.F ≤ exp v.U * p.P (exp v.U) := by
  have hsub : Icc p.Z (exp v.U) ⊆ Icc p.Y (exp v.U) :=
    Icc_subset_Icc (k.left_right h).1 le_rfl
  have hm := le_of_nonneg_deriv (f := fun y => y * p.P y - b * p.g y)
    (d := fun y => p.A y * p.P y - b * p.P y) (k.left_right h).2
    (fun x hx => (k.product_deriv h (hsub hx)).sub ((k.deriv _ (hsub hx)).const_mul b))
    (fun x hx => sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hA x hx)
      (k.P_pos _ (hsub hx)).le))
  rw [k.value_L]
  linarith only [hm, mul_le_mul_of_nonneg_left k.right_area hb]

/-- The position of the endpoint is retained in the landing estimate. -/
theorem z_lt : p.g (exp v.U) < M' v.U := by
  have hz : p.g (exp v.U) < 1 := by linarith only [k.left_area, h.E_pos]
  exact hz.trans (Real.one_lt_exp_iff.mpr (add_pos zero_lt_one h.U_pos))

theorem endpoint_factor {b : ℝ}
    (hl : p.μ ≤ (exp 1 - p.g (exp v.U) / exp v.U) * (d v.α 1 - b) / 2) :
    exp v.U * p.μ ≤ factor (v.α ^ 2) b * (M' v.U - p.g (exp v.U)) := by
  have hM : M' v.U = exp 1 * exp v.U := Real.exp_add _ _
  have he := exp_pos v.U
  have hz : exp v.U * (exp 1 - p.g (exp v.U) / exp v.U) =
      M' v.U - p.g (exp v.U) := by
    rw [hM, mul_sub, mul_div_cancel₀ _ he.ne', mul_comm]
  have hd : (d v.α 1 - b) / 2 ≤ factor (v.α ^ 2) b := by
    unfold factor
    linarith only [d_upper h.α_pos zero_lt_one]
  apply (mul_le_mul_of_nonneg_left hl he.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr (k.z_lt h).le))
  rw [← hz]
  exact le_of_eq (by ring)

theorem L_bound : v.L ≤ factor (v.α ^ 2) (v.α ^ 2) * (M' v.U - p.g (exp v.U)) :=
  (k.L_landing h).trans (k.endpoint_factor h k.landing)

theorem L_lt : v.L < M' v.U := by
  apply (k.L_bound h).trans_lt
  apply lt_of_le_of_lt (mul_le_of_le_one_left (sub_nonneg.mpr (k.z_lt h).le)
    (show factor (v.α ^ 2) (v.α ^ 2) ≤ 1 by rw [factor_self]; nlinarith))
  exact sub_lt_self _ k.z_pos

theorem L_half (hj : p.turns ≠ 0) :
    v.L ≤ factor (v.α ^ 2) (v.α ^ 2) * M' v.U / 2 := by
  have hα : v.α ^ 2 ≤ 1 := by nlinarith only [h.α_pos, h.α_lt]
  have h₁ : p.slope ^ p.turns ≤ 1 / 2 := by
    apply le_trans _ k.slope_half
    exact pow_le_of_le_one k.slope_nonneg (by linarith only [k.slope_half]) hj
  have h₃ := (k.endpoint_factor h k.landing).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ k.z_pos.le)
      (factor_pos (sq_nonneg v.α) hα).le)
  apply (k.L_endpoint h).trans
  linarith only [h₃, mul_le_mul_of_nonneg_left h₁ (mul_pos (exp_pos v.U) k.μ_pos).le]

end PrefixBounds

/-- The consequences of comparing the position and derivative along the
same interval. The parameter `z` is the endpoint of the landing. -/
structure LandingEstimate (v : Data) (b z : ℝ) : Prop where
  positive : 0 < z
  position : 1 - v.s + v.m * v.F ≤ z
  ν : b ≤ v.ν
  derivative : v.L + b * v.m * v.F ≤ factor (v.α ^ 2) b * (M' v.U - z)

namespace PrefixBounds

variable {v : Data} {p : Prefix} (k : PrefixBounds v p) (h : Bounds v)

include k h

theorem landing_estimate (hj : p.turns = 0) {b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ y ∈ Icc p.Z (exp v.U), b ≤ p.A y)
    (hl : p.μ ≤ (exp 1 - p.g (exp v.U) / exp v.U) * (d v.α 1 - b) / 2) :
    LandingEstimate v b (p.g (exp v.U)) := by
  refine ⟨k.z_pos, ?_, ?_, ?_⟩
  · rw [← k.middle]
    linarith only [k.right_area]
  · rw [k.value_ν]
    exact hA p.Z (left_mem_Icc.mpr (k.left_right h).2)
  · apply (k.change h hb hA).trans
    rw [k.endpoint, hj, pow_zero, mul_one]
    exact k.endpoint_factor h hl

theorem landing_high (hj : p.turns = 0) :
    LandingEstimate v (v.α ^ 2) (p.g (exp v.U)) :=
  k.landing_estimate h hj (sq_nonneg _) (k.base hj) k.landing

theorem landing_low (hj : p.turns = 0) (hw : v.α ^ 2 ≤ 9 / 16) (hμ : 1.85 ≤ p.μ) :
    LandingEstimate v (bLow (v.α ^ 2)) (p.g (exp v.U)) :=
  k.landing_estimate h hj ((sq_nonneg _).trans (bLow_ge (sq_nonneg _) (by linarith)))
    (k.strong hj hw hμ) (k.long hj hw hμ)

/-- On the left of `Z` the logarithmic derivative is bounded above by
`L`. At `Y` the value of the prefix is negative. -/
theorem log_left : 1 - v.s < v.L * (log p.Z - log p.Y) := by
  have hZ := k.left_right h
  have hsub : Icc p.Y p.Z ⊆ Icc p.Y (exp v.U) := Icc_subset_Icc le_rfl hZ.2
  have hm := le_of_nonneg_deriv (f := fun y => v.L * log y - p.g y)
    (d := fun y => v.L * (1 / y) - p.P y) hZ.1 (by
      intro y hy
      have hy' := (k.tangents.Y_pos h).trans_le hy.1
      exact (((hasDerivAt_id' y).log hy'.ne').const_mul v.L).sub (k.deriv y (hsub hy))) (by
      intro y hy
      have hy' := (k.tangents.Y_pos h).trans_le hy.1
      rw [sub_nonneg, ← mul_div_assoc, mul_one, le_div_iff₀ hy', mul_comm, k.value_L]
      exact k.product_mono h (hsub hy) hZ hy.2)
  linarith only [k.left, k.middle, hm]

/-- On the right of `Z` the same bound holds in the opposite direction. -/
theorem log_right : v.L * log (exp v.U / p.Z) ≤ p.g (exp v.U) - (1 - v.s) := by
  have hZ := k.left_right h
  have hsub : Icc p.Z (exp v.U) ⊆ Icc p.Y (exp v.U) := Icc_subset_Icc hZ.1 le_rfl
  have hm := le_of_nonneg_deriv (f := fun y => p.g y - v.L * log y)
    (d := fun y => p.P y - v.L * (1 / y)) hZ.2 (by
      intro y hy
      have hy' := k.tangents.Z_pos.trans_le hy.1
      exact (k.deriv y (hsub hy)).sub (((hasDerivAt_id' y).log hy'.ne').const_mul v.L)) (by
      intro y hy
      have hy' := k.tangents.Z_pos.trans_le hy.1
      rw [sub_nonneg, ← mul_div_assoc, mul_one, div_le_iff₀ hy', mul_comm, k.value_L]
      exact k.product_mono h hZ (hsub hy) hy.1)
  rw [Real.log_div (exp_pos _).ne' k.tangents.Z_pos.ne']
  linarith only [hm, k.middle]

end PrefixBounds

end RealPowers.Last
