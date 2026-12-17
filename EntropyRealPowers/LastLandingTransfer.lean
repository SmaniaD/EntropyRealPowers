import EntropyRealPowers.LastLandingNumerics

/-!
# Transferring the bound from the opposite end of a landing

Write `X` for the absolute value of the opposite signed argument and
`u` for a positive argument at most one. Positivity of `H` at `-X`
says that the coefficient there is at most one. The signed tangent
transfers this to a lower bound on the coefficient at `u`.
-/

noncomputable section

namespace RealPowers.Last.Landing

open Real

variable {α X u U V : ℝ} {G : ℝ → ℝ}

/-- Transfer the information about the opposite coefficient to a lower
bound on half the nonlinearity at the positive argument. -/
theorem halfN_transfer (hα : 0 < α) (hα' : α < 1) (hX : 0 < X) (hu : 0 < u)
    (ht : TangentBounds G (-X) u) (hc : coefficient α G (-X) ≤ 1) :
    -(1 - α) / ((1 + α) * X + (1 - α) * u) ≤ halfN G u := by
  have h₁ := sub_pos.mpr hα'
  have h₂ := ht.halfN_le (show -X < u by linarith)
  apply le_trans _ h₂
  rw [div_le_div_iff₀ (by positivity) ht.pos]
  unfold tangentFactor
  unfold coefficient at hc
  linarith only [hc]

/-- The smallest value of the rational bound is attained at `u = 1`. -/
theorem transfer (hα : 0 < α) (hα' : α < 1) (hX : 0 < X) (hu : 0 < u) (hu' : u ≤ 1)
    (ht : TangentBounds G (-X) u) (hc : coefficient α G (-X) ≤ 1) :
    α * ((1 + α) * X - (1 - α)) / ((1 + α) * X + (1 - α)) ≤ coefficient α G u := by
  have hδ := sub_pos.mpr hα'
  have h₁ := halfN_transfer hα hα' hX hu ht hc
  unfold coefficient
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 * u)) 1) hα.le)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hu' (show 0 ≤ (1 + α) * X * (1 - α) by positivity)]

/-- Taking `X = 1` gives the bound `α²` used for every positive landing. -/
theorem base_transfer (hα : 0 < α) (hα' : α < 1) (hu : 0 < u) (hu' : u ≤ 1)
    (ht : TangentBounds G (-1) u) (hc : coefficient α G (-1) ≤ 1) :
    α ^ 2 ≤ coefficient α G u := by
  apply le_trans _ (transfer hα hα' zero_lt_one hu hu' ht hc)
  rw [show (1 + α) * 1 + (1 - α) = 2 by ring]
  exact le_of_eq (by ring)

theorem d_antitone (hα : 0 < α) (hu : 0 < U) (huv : U ≤ V) : d α V ≤ d α U := by
  have hv := hu.trans_le huv
  have hx : power α U ≤ power α V :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hα.le)
  rw [d_power hα hu, d_power hα hv,
    div_le_div_iff₀ (sub_pos.mpr (power_gt hα hv)) (sub_pos.mpr (power_gt hα hu))]
  linarith only [mul_le_mul_of_nonneg_left hx hα.le]

/-- The improvement over `α²`, written in terms of the distance to
the opposite endpoint. -/
theorem transfer_identity (hα : 0 < α) (hα' : α < 1) (hu : 0 < U) :
    α * ((1 + α) * power α U - (1 - α)) / ((1 + α) * power α U + (1 - α)) =
      α ^ 2 + α ^ 2 * (1 - α ^ 2) / (d α U + α ^ 2) := by
  have hd := d_pos hα hu
  have hx := sub_pos.mpr (power_gt hα hu)
  have hp := zero_lt_one.trans (power_gt hα hu)
  have hδ := sub_pos.mpr hα'
  have he : d α U + α ^ 2 =
      α * ((1 + α) * power α U + (1 - α)) / (power α U - 1) := by
    rw [d_power hα hu]
    field_simp
    ring
  rw [he]
  field_simp
  ring

/-- The lower bound on the logarithm of the image of the cut makes
the improvement uniform on the low range. -/
theorem transfer_large (hα : 0 < α) (hα' : α < 1) (hw : α ^ 2 ≤ 9 / 16)
    (hv : 0.9 + 0.85 * α ^ 2 ≤ V)
    (hu : 0 < u) (hu' : u ≤ 1) (ht : TangentBounds G (-power α V) u)
    (hc : coefficient α G (-power α V) ≤ 1) :
    bLow (α ^ 2) ≤ coefficient α G u := by
  let L := 0.9 + 0.85 * α ^ 2
  have hl : 0 < L := by unfold L; positivity
  have hv' := hl.trans_le hv
  have hδ : 0 < 1 - α ^ 2 := by nlinarith
  have h₁ := (d_antitone hα hl hv).trans (d_upper hα hl)
  have h₂ : 0 < d α V + α ^ 2 := add_pos (d_pos hα hv') (sq_pos_of_pos hα)
  have h₃ : 0.45 + 0.025 * α ^ 2 ≤ 1 / (d α V + α ^ 2) := by
    apply (coefficient_fraction (sq_nonneg α) hw).trans
    change L / (2 + α ^ 2 * L * (1 + L / 6)) ≤ _
    rw [div_le_div_iff₀ (by positivity) h₂]
    have hm := mul_le_mul_of_nonneg_left h₁ hl.le
    rw [mul_add L, ← mul_div_assoc, mul_comm L 2, mul_div_cancel_right₀ _ hl.ne'] at hm
    linarith only [hm]
  apply le_trans _ (transfer hα hα' (show 0 < power α V from exp_pos _) hu hu' ht hc)
  rw [transfer_identity hα hα' hv', bLow, div_eq_mul_one_div]
  linarith only [mul_le_mul_of_nonneg_right h₃ (mul_pos (sq_pos_of_pos hα) hδ).le]

end RealPowers.Last.Landing
