import EntropyRealPowers.LastJunction
import EntropyRealPowers.PartnerPeriod

/-!
# The positive suffix is a repetition of the opposite word

The earlier meeting has been shown to occur at the partner. The two
period alternatives at the partner now tell us how to read the positive
turns in the original alphabet. We then remove the last complete turn
and keep the remaining copies in the prefix.
-/

noncomputable section

namespace RealPowers.LastCase

open Real Set Model Last

variable {D : Model} {W C B N : Word} {m j : ℕ} {v t : ℝ}
variable (h : LastCase D m C W B N v t j)
include h

theorem active : D.Cycle N (D.partner C 1) := h.partner_eq.symm ▸ h.pieces.cycle

theorem turn_fixed : D.Segment (flipLast C) t t := h.partner_eq ▸ h.negativeCycle.partner_segment

theorem turn_high : D.High (D.g C t) C.length t := by
  rw [← h.partner_eq]
  exact h.negativeCycle.g_high h.negativeCycle.partner_pos le_rfl

/-- If the period at the partner is negative, the number of copies
has to be even. In either case the number of copies *after removing
the last one* is allowed to be zero. -/
theorem positive_turns : ∃ n, turns N j = turns (flipLast C) (n + 1) := by
  obtain ⟨M,hM,he⟩ := h.negativeCycle.partner_period
  have heq := hM.toSegment.unique h.active.toSegment (hM.least.symm.trans h.active.least)
  subst M
  rcases he with ⟨_,he⟩|⟨hn,he⟩
  · refine ⟨j-1,?_⟩
    rw [he,Nat.sub_add_cancel h.pieces.copies]
  have ho := h.positive_tail
  rw [orientation_turns,h.active.domain.orientation_neg.mp hn] at ho
  rcases Nat.even_or_odd j with ⟨k,hk⟩|hh
  · have hp := h.pieces.copies
    refine ⟨k-1,?_⟩
    rw [he,hk,doubled_turns,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  · rw [hh.neg_one_pow] at ho
    norm_num at ho

/-- Proposition 19.4. The prefix is nonempty and is a positive
landing from a strictly positive point. -/
theorem at_partner :
    D.partner C 1 = t ∧ D.Clear C t ∧ LandingAt D m B t ∧
      ∃ n, W = (B ++ turns (flipLast C) n) ++ flipLast C := by
  obtain ⟨n,he⟩ := h.positive_turns
  refine ⟨h.partner_eq,⟨h.common,h.t_pos,h.turn_high⟩,h.landing,n,?_⟩
  rw [h.pieces.word,he,turns_succ',List.append_assoc]

/-- Any first meeting of the negative cycle occurs strictly later. -/
theorem cycle_later {q : ℝ} (hq : D.Meeting C 1 q) : t < q := by
  by_contra! hle
  obtain ⟨i,hi,hic,he⟩ := hq.hit
  have hh := h.negativeCycle.g_high hq.pos (hle.trans h.partner_eq.ge) i hi hic
  rw [he,h.partner_eq] at hh
  exact hle.not_gt hh

end RealPowers.LastCase
