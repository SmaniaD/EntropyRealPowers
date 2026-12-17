import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The family and its two coordinates

We always use a real exponent. The definitions are total, but every dynamical
statement is made under the assumption `1 < ℓ`. Keeping this assumption explicit
lets us also state facts about the inverse exponent `α = 1 / ℓ`.

In the original coordinate the critical point is zero. We subtract the critical
value, rather than the critical point, to obtain the coordinate of (1.4).
Thus a point called `s` in the translated coordinate is the point `c + s` for
the original map. Iterations are Mathlib's `Function.iterate`, including time zero.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The original family. -/
def family (ℓ c x : ℝ) := |x| ^ ℓ + c

/-- The map after translating the critical value to the origin. -/
def T (ℓ c z : ℝ) := |z + c| ^ ℓ

/-- The exponent of the local inverse. -/
def alpha (ℓ : ℝ) := ℓ⁻¹

/-- The exponent in the absolute value of the inverse derivative. -/
def delta (ℓ : ℝ) := 1 - alpha ℓ

/-- The exponent simultaneously allowed by Proposition 7.1 and the final
differential inequality in the proof of Theorem 5.1. -/
def eta (ℓ : ℝ) := min (alpha ℓ) (delta ℓ) / 2

/-- The left endpoint of the connectedness interval is `-aStar ℓ`. -/
def aStar (ℓ : ℝ) := (2 : ℝ) ^ (ℓ - 1)⁻¹

/-- The critical point of the function `x ↦ x - x ^ ℓ` on the positive axis. -/
def cusp (ℓ : ℝ) := ℓ ^ (-(ℓ - 1)⁻¹)

/-- The right endpoint of the parameter interval with bounded critical orbit. -/
def cPlus (ℓ : ℝ) := delta ℓ * cusp ℓ

/-- The right endpoint in the translated coordinate for negative parameters. -/
def M (ℓ c : ℝ) := (-c) ^ ℓ

/-- The set on which we take topological entropy. -/
def K (ℓ c : ℝ) : Set ℝ := {x | ∃ R, ∀ n : ℕ, |(family ℓ c)^[n] x| ≤ R}

/-- The nontrivial open parameter interval in Theorem 1.4. -/
def InteriorParam (ℓ c : ℝ) : Prop := -aStar ℓ < c ∧ c < -1

variable {ℓ c x z : ℝ}

theorem order_pos (hℓ : 1 < ℓ) : 0 < ℓ := zero_lt_one.trans hℓ

theorem alpha_pos (hℓ : 1 < ℓ) : 0 < alpha ℓ := inv_pos.mpr (order_pos hℓ)

theorem alpha_lt_one (hℓ : 1 < ℓ) : alpha ℓ < 1 := inv_lt_one_of_one_lt₀ hℓ

theorem delta_pos (hℓ : 1 < ℓ) : 0 < delta ℓ := sub_pos.mpr (alpha_lt_one hℓ)

theorem delta_lt_one (hℓ : 1 < ℓ) : delta ℓ < 1 := sub_lt_self 1 (alpha_pos hℓ)

theorem eta_pos (hℓ : 1 < ℓ) : 0 < eta ℓ :=
  half_pos (lt_min (alpha_pos hℓ) (delta_pos hℓ))

theorem two_eta_le_alpha (ℓ : ℝ) : 2 * eta ℓ ≤ alpha ℓ := by
  rw [eta, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  exact min_le_left _ _

theorem two_eta_le_delta (ℓ : ℝ) : 2 * eta ℓ ≤ delta ℓ := by
  rw [eta, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  exact min_le_right _ _

theorem aStar_gt_one (hℓ : 1 < ℓ) : 1 < aStar ℓ :=
  Real.one_lt_rpow (by norm_num) (inv_pos.mpr (sub_pos.mpr hℓ))

theorem aStar_pos (hℓ : 1 < ℓ) : 0 < aStar ℓ := zero_lt_one.trans (aStar_gt_one hℓ)

theorem cusp_pos (hℓ : 1 < ℓ) : 0 < cusp ℓ :=
  Real.rpow_pos_of_pos (order_pos hℓ) _

theorem cPlus_pos (hℓ : 1 < ℓ) : 0 < cPlus ℓ := mul_pos (delta_pos hℓ) (cusp_pos hℓ)

theorem aStar_pow_sub (hℓ : 1 < ℓ) : aStar ℓ ^ (ℓ - 1) = 2 :=
  Real.rpow_inv_rpow (by norm_num) (sub_pos.mpr hℓ).ne'

theorem aStar_pow (hℓ : 1 < ℓ) : aStar ℓ ^ ℓ = 2 * aStar ℓ := by
  have h := aStar_pow_sub hℓ
  rw [Real.rpow_sub_one (aStar_pos hℓ).ne'] at h
  exact (div_eq_iff (aStar_pos hℓ).ne').mp h

theorem cusp_pow_sub (hℓ : 1 < ℓ) : cusp ℓ ^ (ℓ - 1) = ℓ⁻¹ := by
  rw [cusp, ← Real.rpow_mul (order_pos hℓ).le, neg_mul,
    inv_mul_cancel₀ (sub_pos.mpr hℓ).ne', Real.rpow_neg_one]

theorem cusp_pow (hℓ : 1 < ℓ) : cusp ℓ ^ ℓ = alpha ℓ * cusp ℓ := by
  have h := cusp_pow_sub hℓ
  rw [Real.rpow_sub_one (cusp_pos hℓ).ne'] at h
  exact (div_eq_iff (cusp_pos hℓ).ne').mp h

theorem cusp_sub_pow (hℓ : 1 < ℓ) : cusp ℓ - cusp ℓ ^ ℓ = cPlus ℓ := by
  rw [cusp_pow hℓ, cPlus, delta, sub_mul, one_mul]

theorem root_pow (hℓ : 1 < ℓ) (hx : 0 ≤ x) : (x ^ alpha ℓ) ^ ℓ = x :=
  Real.rpow_inv_rpow hx (order_pos hℓ).ne'

theorem pow_root (hℓ : 1 < ℓ) (hx : 0 ≤ x) : (x ^ ℓ) ^ alpha ℓ = x :=
  Real.rpow_rpow_inv hx (order_pos hℓ).ne'

theorem family_zero (hℓ : 1 < ℓ) (c : ℝ) : family ℓ c 0 = c := by
  simp [family, Real.zero_rpow (order_pos hℓ).ne']

theorem family_even (ℓ c x : ℝ) : family ℓ c (-x) = family ℓ c x := by
  rw [family, abs_neg, family]

theorem family_lower (ℓ c x : ℝ) : c ≤ family ℓ c x :=
  le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem T_nonneg (ℓ c z : ℝ) : 0 ≤ T ℓ c z := Real.rpow_nonneg (abs_nonneg _) _

theorem T_eq_zero_iff (hℓ : 1 < ℓ) : T ℓ c z = 0 ↔ z + c = 0 := by
  constructor
  · intro hz
    by_contra hn
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hn) ℓ).ne' hz
  · intro hz
    simp [T, hz, Real.zero_rpow (order_pos hℓ).ne']

theorem T_critical (hℓ : 1 < ℓ) (c : ℝ) : T ℓ c (-c) = 0 :=
  (T_eq_zero_iff hℓ).mpr (neg_add_cancel c)

theorem T_zero (ℓ : ℝ) (hc : c ≤ 0) : T ℓ c 0 = M ℓ c := by
  rw [T, zero_add, abs_of_nonpos hc, M]

theorem family_translate (ℓ c z : ℝ) : family ℓ c (z + c) = T ℓ c z + c := rfl

/-- Translation conjugates all iterates. We keep the shift on the right to
make the formulas for the parameter derivative easier to use. -/
theorem family_iterate_translate (ℓ c z : ℝ) (n : ℕ) :
    (family ℓ c)^[n] (z + c) = (T ℓ c)^[n] z + c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, iterate_succ_apply', family_translate]

theorem T_iterate (ℓ c z : ℝ) (n : ℕ) :
    (T ℓ c)^[n] z = (family ℓ c)^[n] (z + c) - c := by
  rw [family_iterate_translate, add_sub_cancel_right]

theorem T_critical_orbit (hℓ : 1 < ℓ) (c : ℝ) (n : ℕ) :
    (T ℓ c)^[n] 0 + c = (family ℓ c)^[n + 1] 0 := by
  rw [iterate_succ_apply, family_zero hℓ, ← family_iterate_translate, zero_add]

theorem continuous_family (hℓ : 1 < ℓ) (c : ℝ) : Continuous (family ℓ c) :=
  (continuous_abs.rpow_const (fun _ ↦ Or.inr (order_pos hℓ).le)).add continuous_const

theorem continuous_T (hℓ : 1 < ℓ) (c : ℝ) : Continuous (T ℓ c) :=
  (continuous_id.add continuous_const).abs.rpow_const (fun _ ↦ Or.inr (order_pos hℓ).le)

theorem continuous_orbit {X : Type*} [TopologicalSpace X] (hℓ : 1 < ℓ)
    {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) (n : ℕ) :
    Continuous fun t ↦ (family ℓ (u t))^[n] (v t) := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    simp only [iterate_succ_apply', family]
    exact (ih.abs.rpow_const (fun _ ↦ Or.inr (order_pos hℓ).le)).add hu

/-- The derivative at the critical point also exists for nonintegral orders
between one and two. The factor `x` is essential here. -/
theorem family_hasDerivAt (hℓ : 1 < ℓ) (c x : ℝ) :
    HasDerivAt (family ℓ c) (ℓ * |x| ^ (ℓ - 2) * x) x :=
  (hasDerivAt_abs_rpow x hℓ).add_const c

theorem family_deriv (hℓ : 1 < ℓ) (c x : ℝ) :
    deriv (family ℓ c) x = ℓ * |x| ^ (ℓ - 2) * x :=
  (family_hasDerivAt hℓ c x).deriv

theorem family_deriv_zero (hℓ : 1 < ℓ) (c : ℝ) : deriv (family ℓ c) 0 = 0 := by
  rw [family_deriv hℓ, mul_zero]

theorem family_deriv_ne (hℓ : 1 < ℓ) (c : ℝ) (hx : x ≠ 0) :
    deriv (family ℓ c) x ≠ 0 := by
  rw [family_deriv hℓ]
  exact mul_ne_zero (mul_ne_zero (order_pos hℓ).ne'
    (Real.rpow_pos_of_pos (abs_pos.mpr hx) _).ne') hx

theorem family_differentiable (hℓ : 1 < ℓ) (c : ℝ) : Differentiable ℝ (family ℓ c) :=
  fun x ↦ (family_hasDerivAt hℓ c x).differentiableAt

theorem family_smooth_one (hℓ : 1 < ℓ) (c : ℝ) : ContDiff ℝ 1 (family ℓ c) := by
  simpa [Real.norm_eq_abs] using!
    (contDiff_norm_rpow (E := ℝ) hℓ).add (contDiff_const (c := c))

theorem T_differentiable (hℓ : 1 < ℓ) (c : ℝ) : Differentiable ℝ (T ℓ c) :=
  fun z ↦ ((hasDerivAt_abs_rpow (z+c) hℓ).comp_of_eq z
    ((hasDerivAt_id' z).add_const c) rfl).differentiableAt

end RealPowers
