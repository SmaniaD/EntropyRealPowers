import EntropyRealPowers.CutInequalities
import EntropyRealPowers.ComparisonPower

/-!
# Varying the tangent factor in one step of the comparison

The expression on the right of (11.5) has to be estimated from
above when only a lower bound on the tangent factor `L` is known.
We give an algebraic proof of the monotonicity. The identity
`L²/z = (L - L/z) / ((p/α)(1+t))` reduces it to the increase
of two elementary fractions. This will also allow a nonconstant
induction bound in the small multiplier case.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

/-- Upper bound for the next orbit point. -/
def Z (α p t L : ℝ) := 1 + (p/α)*(1+t)*L

/-- The right side of the step estimate with incoming upper bound H. -/
def step (α p t L H : ℝ) :=
  1 + γ α*t*(1-L)/(1+t) + p*t*L^2/Z α p t L*H

/-- Tangent denominator at a lower bound B for the cycle quantity. -/
def U (α B t : ℝ) := 1 + σ α*(1-B)*(1+t)

/-- The variable induction bound for the small multiplier case. -/
def J (α t : ℝ) := 1 + t / (1 + σ α*(1+t))

variable {α p t L l H B : ℝ}

theorem Z_ge (hα : 0 < α) (hp : 0 < p) (ht : 0 < t) (hL : 0 < L) :
    1 ≤ Z α p t L := le_add_of_nonneg_right (by positivity)

theorem Z_pos (hα : 0 < α) (hp : 0 < p) (ht : 0 < t) (hL : 0 < L) :
    0 < Z α p t L := zero_lt_one.trans_le (Z_ge hα hp ht hL)

theorem U_pos (hα : 0 < α) (hα' : α < 1) (hB : B ≤ 1) (ht : 0 < t) :
    0 < U α B t := by
  have hs := σ_pos hα hα'
  have h := sub_nonneg.mpr hB
  unfold U
  positivity

theorem J_pos (hα : 0 < α) (hα' : α < 1) (ht : 0 < t) : 0 < J α t := by
  have hs := σ_pos hα hα'
  unfold J
  positivity

theorem J_mono (hα : 0 < α) (hα' : α < 1) : MonotoneOn (J α) (Ioi 0) := by
  intro x hx y _ hxy
  have hs := σ_pos hα hα'
  unfold J
  rw [mul_add, mul_add (σ α) 1 y, mul_one, ← add_assoc, ← add_assoc 1 (σ α)]
  exact add_le_add_right (fraction_mono (by positivity) hs.le (show 0 < x from hx).le hxy) _

theorem J_one (hα : 0 < α) : J α 1 = 1 + α := by
  have h : 1 + σ α * (1+1) = 1/α := by unfold σ; field_simp; ring
  rw [J, h, one_div_one_div]

theorem step_mono_last (hα : 0 < α) (hp : 0 < p) (ht : 0 < t) (hL : 0 < L) :
    Monotone (step α p t L) := by
  intro x y h
  have hz := Z_pos hα hp ht hL
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity)) _

/-- The only L-dependent terms now have increasing factors. -/
theorem step_eq (hα : 0 < α) (hp : 0 < p) (ht : 0 < t) (hL : 0 < L) (H : ℝ) :
    step α p t L H = 1 + γ α*t/(1+t) -
      t/(1+t) * ((γ α - α*H)*L + α*H*(L/Z α p t L)) := by
  have hz := Z_pos hα hp ht hL
  unfold step
  field_simp
  unfold Z
  field_simp
  ring

theorem step_antitone (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (ht : 0 < t) (hH : 0 ≤ H) (hH' : (1-α)*H ≤ 2)
    (hl : 0 < l) (hle : l ≤ L) :
    step α p t L H ≤ step α p t l H := by
  have hL := hl.trans_le hle
  have hf : 0 ≤ γ α - α*H := by
    apply (mul_nonneg_iff_of_pos_left (sub_pos.mpr hα')).mp
    rw [mul_sub, δ_mul_γ hα hα']
    linarith only [mul_le_mul_of_nonneg_left hH' hα.le]
  have hr : l/Z α p t l ≤ L/Z α p t L :=
    fraction_mono zero_lt_one (by positivity : 0 ≤ (p/α)*(1+t)) hl.le hle
  rw [step_eq hα hp ht hL, step_eq hα hp ht hl]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hle hf)
    (mul_le_mul_of_nonneg_left hr (mul_nonneg hα.le hH))) (by positivity)) _

/-- The concavity estimate replaces `Z^α` in the incoming bound by
an affine function of L. -/
theorem J_Z_le (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (ht : 0 < t) (hL : 0 < L) :
    J α (Z α p t L ^ α) ≤ J α (1+p*(1+t)*L) := by
  have hz := Z_pos hα hp ht hL
  apply J_mono hα hα' (Real.rpow_pos_of_pos hz _) (by rw [mem_Ioi]; positivity)
  have h := power_upper hα hα'.le (Z_ge hα hp ht hL)
  have he : α*(Z α p t L - 1) = p*(1+t)*L := by
    rw [Z, add_sub_cancel_left]
    field_simp
  exact sub_le_iff_le_add'.mp (h.trans_eq he)

/-- Expanding the incoming J gives a constant contribution and a
nonnegative correction. Both can now be compared at two values of L. -/
theorem step_J_eq (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (ht : 0 < t) (hL : 0 < L) :
    step α p t L (J α (1+p*(1+t)*L)) =
      step α p t L (1+γ α) -
        p*t*γ α*(1+σ α) * (L/Z α p t L) *
          (L / (1+2*σ α+σ α*p*(1+t)*L)) := by
  have hs := σ_pos hα hα'
  have hz := Z_pos hα hp ht hL
  unfold step J
  rw [show 1 + σ α * (1+(1+p*(1+t)*L)) = 1+2*σ α+σ α*p*(1+t)*L by ring]
  unfold γ
  field_simp
  ring

theorem step_J_antitone (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (ht : 0 < t) (hl : 0 < l) (hle : l ≤ L) :
    step α p t L (J α (Z α p t L ^ α)) ≤ step α p t l (J α (1+p*(1+t)*l)) := by
  have hL := hl.trans_le hle
  have hs := σ_pos hα hα'
  have hg := γ_pos hα hα'
  have hz := Z_pos hα hp ht hL
  have hz' := Z_pos hα hp ht hl
  have hc : (1-α)*(1+γ α) ≤ 2 := by
    rw [mul_add, δ_mul_γ hα hα']
    linarith
  have h₁ : l/Z α p t l ≤ L/Z α p t L :=
    fraction_mono zero_lt_one (by positivity : 0 ≤ (p/α)*(1+t)) hl.le hle
  have h₂ := fraction_mono (show 0 < 1+2*σ α by positivity)
    (by positivity : 0 ≤ σ α*p*(1+t)) hl.le hle
  apply (step_mono_last hα hp ht hL (J_Z_le hα hα' hp ht hL)).trans
  rw [step_J_eq hα hα' hp ht hL, step_J_eq hα hα' hp ht hl]
  exact sub_le_sub (step_antitone hα hα' hp ht (by positivity) hc hl hle)
    (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂
      (by positivity) (by positivity))

/-- Substitution of the lower bound `1/U` for the tangent factor. -/
theorem step_at_reciprocal (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (ht : 0 < t) (hu : 0 < U α B t) (H : ℝ) :
    step α p t (1/U α B t) H =
      1 + t*(1-B)/U α B t + p*t/(U α B t*(U α B t+p*(1+t)/α))*H := by
  have he : 1 - 1/U α B t = σ α*(1-B)*(1+t)/U α B t := by
    field_simp
    unfold U
    ring
  have hz : Z α p t (1/U α B t) = (U α B t+p*(1+t)/α)/U α B t := by
    unfold Z
    field_simp
  unfold step
  rw [he, hz]
  congr 1
  · have hs := γ_mul_σ hα hα'
    field_simp
    linear_combination t*(1-B) * hs
  · congr 1
    field_simp

end Comparison

end RealPowers
