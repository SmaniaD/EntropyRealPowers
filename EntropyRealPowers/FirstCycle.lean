import EntropyRealPowers.FirstDisplacement
import EntropyRealPowers.LogTangent
import EntropyRealPowers.PrefixPosition
import EntropyRealPowers.ComparisonBounds

/-!
# The original negative cycle and the first meeting

The second derivative at the original minimum determines the argument
u in the comparison. The whole branch sends x to x and one to the
starting point of A at the meeting. This identifies the displacement
in the logarithmic tangent bounds with x − g_A(1).
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

open Displacement Real

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

variable {C : Word} {j : ℕ}

/-- Proposition 10.2 for all choices of units and all induction stages. -/
theorem allComparisons : AllComparisons := fun _ _ hs _ _ _ h ↦ h.bounds hs

theorem threshold_coefficient (D : Model) :
    1-D.δ*D.threshold = ρ₀ D.α := by
  have hp := d₀_pos D.α
  rw [D.threshold_eq]
  change 1-(1-D.α)*((1+D.α)/(1+d₀ D.α)) = (d₀ D.α + D.α^2)/(1+d₀ D.α)
  field_simp
  ring

namespace BadCycle

variable (h : D.BadCycle W A C j x)
include h

theorem coefficient_gt : ρ₀ D.α < 1-D.δ * D.Hval W x := by
  rw [← D.threshold_coefficient]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left h.below_threshold D.δ_pos) _

theorem coefficient_lt : 1-D.δ * D.Hval W x < 1 :=
  sub_lt_self _ (mul_pos D.δ_pos h.toPeriodData.H_pos)

theorem meeting_coefficient_le : 1-D.δ * D.Hval W 1 ≤ 1 :=
  sub_le_self _ (mul_nonneg D.δ_pos.le (h.toPeriodData.meeting_nonneg h.shorter allComparisons))

theorem derivative_floor : (1-(1-D.δ*D.Hval W x))/(1-D.α^2) ≤ |D.Pval W x| := by
  have hα := D.α_pos
  have ha := D.α_lt
  rw [div_le_iff₀ (by nlinarith : 0 < 1-D.α^2)]
  have he := mul_le_mul_of_nonneg_left h.below_multiplier.le D.δ_pos.le
  rw [show D.δ = 1-D.α from rfl] at he ⊢
  linarith only [he]

theorem first_tangents {l : ℝ} (hl : 0 < l) (he : x*exp (2*l) = 1) :
    LogBounds D.α l (1-D.δ*D.Hval W x) (1-D.δ*D.Hval W 1)
      (x*|D.Pval W x|) |D.Pval W 1| (x-D.g A 1) := by
  have ht := two_tangents h.cycle.domain h.meeting.domain h.cycle.nonempty hl he.symm
  rwa [one_mul,h.cycle.start,h.parts.segment.start,abs_of_neg (sub_neg.mpr h.below_x),
    neg_sub] at ht

/-- Lemma 16.2. The derivative in both quotients is that of the whole
inverse at one, which may differ greatly from the derivative at x. -/
theorem first :
    exp (-(L₀ D.α)) < x ∧ (x-D.g A 1)/|D.Pval W 1| ≤ κ₀ D.α ∧
    ∃ v ∈ Icc 0 (L₀ D.α/2), ρ D.α v ≤ 1-D.δ * D.Hval W 1 ∧
      (1-D.g A 1)/|D.Pval W 1| ≤ Ω D.α * E D.α v ^ 2 := by
  have hx := h.toPeriodData.x_pos
  let l := -(log x)/2
  have hl : 0 < l := half_pos (neg_pos.mpr (log_neg hx h.toPeriodData.x_lt))
  have he : x*exp (2*l) = 1 := by
    rw [show 2*l = -(log x) by unfold l; ring, exp_neg, exp_log hx, mul_inv_cancel₀ hx.ne']
  exact first_displacement D.α_pos D.α_lt hl hx he (abs_pos.mpr h.meeting.domain.P_ne)
    h.coefficient_gt h.coefficient_lt h.meeting_coefficient_le h.derivative_floor
    (h.first_tangents hl he)

theorem zero_negative : D.G A 0 < 0 := (h.position allComparisons).2.1

theorem displacement_le : 2 * |D.Pval C 1| * D.Pval A 1 ≤ 1-D.g A 1 :=
  (h.position allComparisons).2.2.2.trans (h.position allComparisons).2.2.1

end BadCycle

end Model

end RealPowers
