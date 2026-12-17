import EntropyRealPowers.FirstCycle
import EntropyRealPowers.OrderBounds
import EntropyRealPowers.ChainDefs

/-!
# Only one negative turn

The meeting derivative is pʲ times the derivative of the prefix. The
gap is at least twice p times that same derivative. The upper bound on
the first displacement therefore rules out every odd j greater than
one. We then identify the quotient and its logarithmic derivative in
the coordinates used for the full chain.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

open Displacement Real

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

variable {C : Word} {j : ℕ}

/-- Three or more turns are already inconsistent with the measured
displacement. The cancellation is valid because p and the derivative
of the prefix are positive. -/
theorem odd_single {p : ℝ} (hj : Odd j) (hp : 0 < p) (hp' : p < 4/7)
    (hle : 2*p ≤ 5.48*p^j) : j = 1 := by
  by_contra hne
  have hj' : 3 ≤ j := by obtain ⟨k,hk⟩ := hj; omega
  have he : p^j ≤ p^3 := pow_le_pow_of_le_one hp.le (by linarith) hj'
  have hsq : p^2 < (4/7)^2 := by nlinarith
  have hmul := mul_lt_mul_of_pos_left hsq hp
  linarith only [he,hle,hmul,hp]

namespace BadCycle

variable (h : D.BadCycle W A C j x)
include h

theorem initial_bound :
    ∃ v ∈ Icc 0 (L₀ D.α/2), ρ D.α v ≤ 1-D.δ * D.Hval W 1 ∧
      (1-D.g A 1)/|D.Pval W 1| ≤ Last.ceiling (D.α^2) * E D.α v ^ 2 := by
  obtain ⟨v,hv,hr,he⟩ := h.first.2.2
  exact ⟨v,hv,hr,he.trans (mul_le_mul_of_nonneg_right (Ω_le D.α_pos D.α_lt) (sq_nonneg _))⟩

theorem initial_lt :
    (1-D.g A 1)/|D.Pval W 1| < 5.48 := by
  obtain ⟨v,hv,_,he⟩ := h.initial_bound
  have hf := pow_le_one₀ (E_pos D.α_pos hv.1).le (E_le D.α_pos D.α_lt v) (n := 2)
  exact (he.trans (mul_le_of_le_one_right (Last.ceiling_pos _).le hf)).trans_lt
    (Last.ceiling_upper (sq_nonneg _))

/-- The first conclusion of Proposition 16.4. -/
theorem single : j = 1 := by
  have ht := (div_lt_iff₀ (abs_pos.mpr h.meeting.domain.P_ne)).mp h.initial_lt
  rw [h.abs_at_meeting] at ht
  apply odd_single h.odd h.p_pos (h.comp.p_lt h.increasing)
  apply le_of_mul_le_mul_right _ h.prefix_pos
  exact (h.displacement_le.trans ht.le).trans_eq (by ring)

theorem split : W = A ++ C := by rw [h.parts.word,h.single,turns_one]

theorem meeting_product : |D.Pval W 1| = |D.Pval C 1| * D.Pval A 1 := by
  rw [h.abs_at_meeting,h.single,pow_one]

theorem coefficient_eq :
    1-D.δ * D.Hval W 1 = 1-D.δ*D.Hval C 1 + D.δ * |D.Pval C 1| * D.Hval A 1 := by
  rw [h.parts.H_eq,h.single,turns_one,pow_one,abs_of_neg h.cycle_neg]
  ring

theorem coeff_pos : 0 < 1-D.δ*D.Hval W 1 := by
  rw [h.coefficient_eq]
  exact h.comp.displacement_den_pos h.increasing

theorem tau_eq : D.chainTau A C 1 = (1-D.g A 1) / |D.Pval W 1| := by
  rw [chainTau, one_mul, h.meeting_product]

theorem tau_pos : 0 < D.chainTau A C 1 := by
  rw [h.tau_eq]
  exact div_pos (sub_pos.mpr h.parts.start_lt) (abs_pos.mpr h.meeting.domain.P_ne)

/-- Lower bound on the first quotient with the full coefficient.
In particular, the coefficient is strictly positive. -/
theorem two_le_product : 2 ≤ (1-D.δ * D.Hval W 1)*D.chainTau A C 1 := by
  rw [h.tau_eq,h.meeting_product,h.coefficient_eq, ← mul_div_assoc,
    le_div_iff₀ (mul_pos h.p_pos h.prefix_pos)]
  have ht := (h.position allComparisons).2.2.1
  rw [div_le_iff₀ (h.comp.displacement_den_pos h.increasing)] at ht
  linarith only [ht]

theorem tau_ge : 2 ≤ D.chainTau A C 1 :=
  h.two_le_product.trans (mul_le_of_le_one_left h.tau_pos.le h.meeting_coefficient_le)

/-- Proposition 16.4, including the coefficient and the quotient. -/
theorem single_turn : j = 1 ∧ W = A ++ C ∧
    1-D.δ * D.Hval W 1 = 1-D.δ * D.Hval C 1 + |D.Pval C 1| * (1-(1-D.δ*D.Hval A 1)) ∧
    2/(1-D.δ * D.Hval W 1) ≤ D.chainTau A C 1 := by
  refine ⟨h.single,h.split,?_,(div_le_iff₀ h.coeff_pos).mpr ?_⟩
  · rw [h.coefficient_eq]; ring
  · rw [mul_comm]; exact h.two_le_product

theorem chainCoeff_eq :
    D.chainCoeff A C = 1-D.δ*D.Hval W 1 +
      |D.Pval C 1| * (2/(1-D.g A 1) - (1-(1-D.δ*D.Hval A 1))) := by
  rw [chainCoeff, h.coefficient_eq]
  ring

/-- Bounds on 1−δH_A(1) needed at the next meeting. -/
theorem prefix_coefficient :
    D.α^2 ≤ 1-D.δ * D.Hval A 1 ∧ 1-D.δ * D.Hval A 1 < 1 := by
  have hp := h.comp.H_prefix_pos (h.sign.mono (Nat.sub_le _ 1))
  refine ⟨?_,sub_lt_self _ (mul_pos D.δ_pos hp)⟩
  have he := mul_le_mul_of_nonneg_left (h.prefix_bounds allComparisons).1 D.δ_pos.le
  rw [show D.δ = 1-D.α from rfl] at he ⊢
  linarith only [he]

theorem start_displacement : 1-D.g A 1 ≤
    (if D.α ^ 2 ≤ 9 / 16 then 0.931 else 1) +
      Last.κ (D.α ^ 2) * (|D.Pval C 1| * D.Pval A 1) := by
  have hh := h.first.2.1.trans (κ₀_le D.α_pos D.α_lt)
  rw [div_le_iff₀ (abs_pos.mpr h.meeting.domain.P_ne),h.meeting_product] at hh
  have hx : 1-x ≤ (if D.α ^ 2 ≤ 9 / 16 then 0.931 else 1) := by
    split
    · exact (sub_le_sub_left h.first.1.le _).trans (exp_floor D.α_pos D.α_lt (by assumption))
    · exact sub_le_self _ h.toPeriodData.x_pos.le
  linarith only [hx,hh]

theorem start_simple : 1-D.g A 1 ≤ 1+(7/6)*((1-D.g A 1)/D.chainTau A C 1) := by
  have he : (1-D.g A 1)/D.chainTau A C 1 = |D.Pval W 1| := by
    rw [h.tau_eq,div_div_eq_mul_div,mul_comm, mul_div_cancel_right₀ _ (sub_pos.mpr h.parts.start_lt).ne']
  have hh := h.first.2.1.trans (κ₀_upper D.α_pos D.α_lt)
  rw [div_le_iff₀ (abs_pos.mpr h.meeting.domain.P_ne)] at hh
  rw [he]
  linarith only [hh,h.toPeriodData.x_pos]

end BadCycle

end Model

end RealPowers
