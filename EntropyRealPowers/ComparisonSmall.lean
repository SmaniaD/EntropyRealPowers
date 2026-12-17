import EntropyRealPowers.ComparisonStep

/-!
# Small inverse multipliers

We prove the induction inequality for the function `J` of Lemma 13.1.
The affine majorant of the power in `step_J_antitone` is enough. In
the remaining fraction write `d = p(1+t)`. Subtracting `J(1)` leaves
a denominator `U₀ - σd`. The bound `(1+α)p ≤ 1` controls the loss
from this subtraction.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

variable {α p t L b H : ℝ}

/-- The difference from `J(1)` after replacing the power by its
affine upper bound. -/
private theorem J_difference (hα : 0 < α) (hα' : α < 1)
    {u d : ℝ} (hu : 0 < u) (hd : 0 < d) :
    J α (1+d/u) = 1+α + (1+α)/2 * (α*d/(u+α*σ α*d)) := by
  have hs := σ_pos hα hα'
  have hden : 1 + σ α * (1+(1+d/u)) = (u+α*σ α*d)/(α*u) := by
    field_simp
    linear_combination u * (two_mul_σ hα)
  rw [J, hden]
  field_simp
  linear_combination -(α*d) * (two_mul_σ hα)

private theorem J_affine_bound (hα : 0 < α) (hα' : α < 1)
    (hp : 0 < p) (hp' : (1+α)*p ≤ 1) (ht : 0 < t) :
    let u := U α ((1+α)*p) t
    let u₀ := U α 0 t
    let d := p*(1+t)
    J α (1+d/u) ≤ (1+α)*(u+d/α)/u₀ := by
  intro u u₀ d
  have hd : 0 < d := mul_pos hp (by positivity)
  have hs := σ_pos hα hα'
  have hu : 0 < u := U_pos hα hα' hp' ht
  have hu' : 0 < u₀ := U_pos hα hα' zero_le_one ht
  have he : u = u₀ - σ α*(1+α)*d := by
    unfold u u₀ d U
    ring
  have hσ : σ α*d ≤ p*u₀ := by
    unfold d u₀ U
    linarith
  have h₁ : (1+α^2)*σ α*d ≤ u₀ := by
    have hpp : (1+α^2)*p ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by nlinarith : 1+α^2 ≤ 1+α) hp.le) hp'
    linarith only [mul_le_mul_of_nonneg_left hσ (show 0 ≤ 1+α^2 by positivity),
      mul_le_mul_of_nonneg_right hpp hu'.le]
  have h₂ : α*d/(u+α*σ α*d) ≤ (1+α^2)*d/(α*u₀) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), he]
    linarith only [mul_le_mul_of_nonneg_right h₁ hd.le]
  rw [J_difference hα hα' hu hd]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ (1+α)/2)) (1+α)).trans_eq
  rw [he]
  field_simp
  linear_combination (1+α)*d * (two_mul_σ hα)

/-- Lemma 13.1, the step of the induction. -/
theorem small_step (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (hp' : (1+α)*p ≤ 1) (ht : 0 < t)
    (hl : 1 / U α ((1+α)*p) t ≤ L) :
    step α p t L (J α (Z α p t L ^ α)) ≤ J α t := by
  let B := (1+α)*p
  let u := U α B t
  let u₀ := U α 0 t
  have hu : 0 < u := U_pos hα hα' hp' ht
  have hu' : 0 < u₀ := U_pos hα hα' zero_le_one ht
  have hstep := step_J_antitone hα hα' hp ht (one_div_pos.mpr hu) hl
  apply hstep.trans
  rw [mul_one_div]
  have h := J_affine_bound hα hα' hp hp' ht
  dsimp only at h
  apply (step_mono_last hα hp ht (one_div_pos.mpr hu) h).trans_eq
  rw [step_at_reciprocal hα hα' hp ht hu]
  have he : u = (1-B)*u₀ + B := by
    unfold u u₀ U
    ring
  have hJ : J α t = 1+t/u₀ := by simp [J, u₀, U]
  rw [hJ]
  change 1+t*(1-B)/u + p*t/(u*(u+p*(1+t)/α))*((1+α)*(u+p*(1+t)/α)/u₀) = _
  field_simp
  unfold B at *
  linear_combination -t * he

/-- Lower bounds on the cycle quantity improve the lower bound on
the tangent factor at the start of the return block. -/
theorem lower_reciprocal_U (hα : 0 < α) (hα' : α < 1)
    (ht : 0 < t) (hL : 0 < L) {C B : ℝ} (hB : B ≤ C)
    (hp : 1 ≤ L * (1+(1+t)*(σ α*(1-C)))) :
    1 / U α B t ≤ L := by
  have hs := σ_pos hα hα'
  have h₁ : 1 ≤ L * U α B t := by
    apply hp.trans
    apply mul_le_mul_of_nonneg_left _ hL.le
    rw [U, mul_comm (1+t)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hB _) hs.le) (by positivity)) _
  have hu := pos_of_mul_pos_right (zero_lt_one.trans_le h₁) hL.le
  exact (div_le_iff₀ hu).mpr h₁

/-- The initial estimate for the backwards induction is stronger
than `J(t)` because the partner argument b is at least one. -/
theorem entry_le_J (hα : 0 < α) (hα' : α < 1) (ht : 0 < t) (hb : 1 ≤ b) :
    1 + t / ((1+σ α)*b + σ α*t) ≤ J α t := by
  have hs := σ_pos hα hα'
  apply add_le_add_right
  apply div_le_div_of_nonneg_left ht.le (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+σ α by positivity)]

/-- At the last visit in the backwards list we actually have the
constant bound `1+α` because the argument is smaller than b. -/
theorem entry_le_one_add (hα : 0 < α) (hα' : α < 1) (ht : 0 < t) (htb : t ≤ b) :
    1 + t / ((1+σ α)*b + σ α*t) ≤ 1+α := by
  have hs := σ_pos hα hα'
  have hb := ht.trans_le htb
  apply add_le_add_right
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left htb (show 0 ≤ α*(1+σ α) by positivity),
    congrArg (· * t) (two_mul_σ hα)]

end Comparison

end RealPowers
