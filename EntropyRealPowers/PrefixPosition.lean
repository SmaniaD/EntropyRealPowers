import EntropyRealPowers.PrefixTangent
import EntropyRealPowers.PrefixQuadratic
import EntropyRealPowers.PositiveTransfer
import EntropyRealPowers.Space

/-!
# Position and derivative of the positive prefix

Proposition 15.1 uses both sides of the signed inverse of the cycle.
We first show that all turns of the final word can be taken at the
opposite argument. The first turn gives the partner. The other turns
keep the value in the return interval. This puts the inverse of the
whole word below the left endpoint, which is the input needed for
the scalar estimate.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

variable {C : Word} {j : ℕ}

namespace NegativeCycle

variable (h : D.NegativeCycle C 1)
include h

/-- The ordinary decreasing branch sends the return interval into itself
when the left endpoint S is positive. -/
theorem inverse_preserves (hs : 0 < D.G C ((D.partner C 1)^D.α))
    (ht : t ∈ Icc (D.G C ((D.partner C 1)^D.α)) (D.partner C 1)) :
    D.Domain C t ∧ D.g C t ∈ Icc (D.G C ((D.partner C 1)^D.α)) (D.partner C 1) := by
  have hp := hs.trans_le ht.1
  have hd := (h.domain_pair hp ht.2).1
  refine ⟨hd,?_,?_⟩
  · rw [D.G_root h.nonempty]
    exact h.g_decreases.antitoneOn hd h.partner_domain ht.2
  · rw [← D.G_root h.nonempty]
    exact (h.G_decreases h.signed_opposite (hd.signed h.nonempty)
      ((neg_neg_of_pos h.argument_pos).trans (Real.rpow_pos_of_pos hp _))).le.trans_eq
        h.partner_left

theorem opposite_turns (hs : 0 < D.G C ((D.partner C 1)^D.α)) (hj : 0 < j) :
    D.SignedDomain (turns C j) (-((D.partner C 1)^D.α)) ∧
    D.G (turns C j) (-((D.partner C 1)^D.α)) ∈
      Icc (D.G C ((D.partner C 1)^D.α)) (D.partner C 1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj' : j = 0
    · rw [hj',Nat.zero_add,turns_one,h.partner_left]
      exact ⟨h.signed_opposite,h.left_lt.le.trans h.lt_partner.le,le_rfl⟩
    have hj₀ : 0 < j := Nat.pos_of_ne_zero hj'
    obtain ⟨hd,hr⟩ := ih hj₀
    have hne := turns_ne_nil h.nonempty hj₀
    rw [turns_succ, D.signedDomain_append C hne, D.G_append C hne]
    exact ⟨⟨hd,(h.inverse_preserves hs hr).1⟩,(h.inverse_preserves hs hr).2⟩

end NegativeCycle

namespace BadCycle

variable (h : D.BadCycle W A C j x)
include h

theorem at_partner : D.SignedDomain W (-((D.partner C 1)^D.α)) ∧
    D.G W (-((D.partner C 1)^D.α)) ≤ D.G C ((D.partner C 1)^D.α) := by
  have hs := h.comp.S_pos h.increasing
  obtain ⟨hd,ht⟩ := h.comp.negCycle.opposite_turns hs h.parts.copies
  have hz := hs.trans_le ht.1
  have hr := Real.rpow_le_rpow hz.le ht.2 D.α_pos.le
  have ha := h.comp.signed_A h.increasing
  have harg := Real.rpow_pos_of_pos hz D.α
  have hi := h.signed_zero.interval ha (Icc_subset_uIcc (show _ ∈ Icc _ _ from ⟨harg.le,hr⟩))
  rw [h.parts.word, D.signedDomain_append A h.parts.tail_nonempty,
    D.G_append A h.parts.tail_nonempty, ← D.G_root h.parts.nonempty]
  refine ⟨⟨hd,(D.signedDomain_root h.parts.nonempty hz).mp hi⟩,?_⟩
  exact (D.G_strictMono h.increasing).monotoneOn hi ha hr |>.trans (h.comp.G_le h.increasing)

theorem transferred (he : AllComparisons) :
    (1-x^D.α)/(1-D.δ/(1+D.α)*x^D.α) ≤ D.Hval W x :=
  h.cycle.domain.transfer_lower h.meeting.domain h.cycle.nonempty
    h.toPeriodData.x_lt (h.toPeriodData.meeting_nonneg h.shorter he)

theorem linear (he : AllComparisons) : (1+D.α)/2*(1-x) ≤ D.Hval W x :=
  (transfer_linear D h.toPeriodData.x_pos h.toPeriodData.x_lt).trans (h.transferred he)

theorem multiplier_linear (he : AllComparisons) : (1-x)/2 < |D.Pval W x| := by
  apply lt_of_mul_lt_mul_left _ (add_pos one_pos D.α_pos).le
  linarith only [h.linear he, h.below_multiplier]

theorem prefix_deriv_gt (he : AllComparisons) : x < D.Pval A 1 := by
  have hs := h.comp.x_lt h.increasing
  rw [h.toPeriodData.prefix_segment.start] at hs
  obtain ⟨hd,hz⟩ := h.at_partner
  have hm := Prefix.multiplier_gt D.α_pos D.α_lt rfl h.toPeriodData.x_pos h.toPeriodData.x_lt
    h.comp.b_gt.le hs h.p_pos h.p_lt (h.comp.p_le_H h.increasing) h.comp.gap_pos h.comp.gap
    (h.transferred he) h.below_multiplier (h.toPeriodData.whole h.comp.negCycle.argument_pos hd hz)
  exact lt_of_not_ge fun hle ↦ (h.multiplier_upper hle).not_ge hm

end BadCycle

namespace Comparison

variable (h : D.Comparison m C A v)
include h

theorem prefix_nonempty : A ≠ [] := by
  rintro rfl
  exact (lt_irrefl (1 : ℝ)) h.start

/-- The witness is the second realization. First use its own return
bound at v, then compare K at one and v. -/
theorem H_prefix_pos (hs : D.SignThrough m) : 0 < D.Hval A 1 := by
  have hp := hs.self h.other.toSegment h.prefix_nonempty h.length h.other_nonneg
    (h.other_lt.le.trans h.terminal.le) h.high_v
  rw [h.other.H_eq h.prefix_nonempty] at hp
  rw [h.domain.H_eq h.prefix_nonempty,one_mul]
  exact (pos_of_mul_pos_right hp (one_pos.trans h.terminal).le).trans
    (h.domain.Kval_strictAnti h.other h.prefix_nonempty h.terminal)

/-- The displacement of the prefix is bounded below by the product
of derivatives. We keep the additional denominator since it enters the
initial estimate for a chain. -/
theorem displacement (ho : orientation A = 1) :
    2 * |D.Pval C 1| * D.Pval A 1 ≤
      (1-D.δ * D.Hval C 1 + D.δ * |D.Pval C 1| * D.Hval A 1) *
      (D.G A ((D.partner C 1)^D.α) - D.g A 1) := by
  have hp := h.domain.orientation_pos.mpr ho
  have hbp := h.signed_A ho
  have hr := h.domain.prefix_chord h.prefix_nonempty hp hbp h.b_gt
  have ht : D.g A 1 < D.G A ((D.partner C 1)^D.α) := by
    rw [← D.G_one h.prefix_nonempty]
    exact D.G_strictMono ho (h.domain.signed_one h.prefix_nonempty) hbp h.b_gt
  have hu := growth_ratio (T := D.Hval A 1) D.α_pos h.negCycle.p_pos h.b_gt h.grow_pos h.grow
  have he := hr.trans (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.le))
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) h.negCycle.p_pos)] at he
  change D.Pval A 1 * _ ≤ _ * (1-D.δ * D.Hval C 1 + D.δ * |D.Pval C 1| * D.Hval A 1) at he
  linarith only [he]

theorem displacement_den_pos (ho : orientation A = 1) :
    0 < 1-D.δ * D.Hval C 1 + D.δ * |D.Pval C 1| * D.Hval A 1 := by
  have hp := h.domain.orientation_pos.mpr ho
  have hm := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) h.negCycle.p_pos) hp
  apply pos_of_mul_pos_left (hm.trans_le (h.displacement ho))
  rw [← D.G_one h.prefix_nonempty,sub_nonneg]
  exact (D.G_strictMono ho (h.domain.signed_one h.prefix_nonempty)
    (h.signed_A ho) h.b_gt).le

theorem displacement_bounds (ho : orientation A = 1)
    (hc : |D.Pval C 1| * D.Hval A 1 ≤ D.Hval C 1) :
    2*|D.Pval C 1| * D.Pval A 1 /
        (1-D.δ * D.Hval C 1 + D.δ * |D.Pval C 1| * D.Hval A 1) ≤ 1-D.g A 1 ∧
    2*|D.Pval C 1| * D.Pval A 1 ≤ 2*|D.Pval C 1| * D.Pval A 1 /
        (1-D.δ * D.Hval C 1 + D.δ * |D.Pval C 1| * D.Hval A 1) := by
  have hd := h.displacement_den_pos ho
  constructor
  · refine le_trans ?_ (sub_le_sub_right ((h.G_le ho).trans h.negCycle.left_lt.le) (D.g A 1))
    rw [div_le_iff₀ hd, mul_comm _ (1-D.δ*D.Hval C 1 + D.δ*|D.Pval C 1| * D.Hval A 1)]
    exact h.displacement ho
  · rw [le_div_iff₀ hd]
    exact mul_le_of_le_one_right (mul_pos (mul_pos (by norm_num : (0:ℝ)<2)
      h.negCycle.p_pos) (h.domain.orientation_pos.mpr ho)).le
      (by linarith only [mul_le_mul_of_nonneg_left hc D.δ_pos.le])

end Comparison

/-- Proposition 15.1. We state all three consequences together to
mark the point where the argument passes to the first displacement. -/
theorem BadCycle.position (h : D.BadCycle W A C j x) (he : AllComparisons) :
    x < D.Pval A 1 ∧ D.G A 0 < 0 ∧
    2 * |D.Pval C 1| * D.Pval A 1 /
        (1-D.δ * D.Hval C 1 + D.δ * |D.Pval C 1| * D.Hval A 1) ≤ 1-D.g A 1 ∧
    2 * |D.Pval C 1| * D.Pval A 1 ≤ 2 * |D.Pval C 1| * D.Pval A 1 /
        (1-D.δ * D.Hval C 1 + D.δ * |D.Pval C 1| * D.Hval A 1) := by
  have hp := h.prefix_deriv_gt he
  have hh := h.comp.H_prefix_pos (h.sign.mono (Nat.sub_le _ 1))
  exact ⟨hp,h.zero_neg hh hp,h.comp.displacement_bounds h.increasing (h.prefix_bounds he).2⟩

end Model

end RealPowers
