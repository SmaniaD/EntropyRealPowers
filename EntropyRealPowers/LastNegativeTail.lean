import EntropyRealPowers.LastPositiveTail
import EntropyRealPowers.LastOppositeReach
import EntropyRealPowers.LastJunction
import EntropyRealPowers.ScalarEarlier

/-!
# When the increasing word ends negatively

If the two starts at the meeting differ, the negative landing has
too little room for the required derivative. When the starts agree
there is a common landing. Its opposite endpoint forces the meeting
to coincide with the partner. We obtain the two-turn word in Section 18.
-/

noncomputable section

namespace RealPowers

open Real Set Model Last

variable {D : Model} {W C B N : Word} {m j : ℕ} {v t : ℝ}

namespace Last

theorem negative_turns (c : D.Cycle N t) (ho : orientation (turns N j) = -1) :
    D.Pval N t < 0 ∧ Odd j := by
  rw [orientation_turns] at ho
  rcases orientation_cases N with hp|hn
  · rw [hp,one_pow] at ho
    norm_num at ho
  refine ⟨c.domain.orientation_neg.mpr hn,?_⟩
  rw [hn] at ho
  rcases Nat.even_or_odd j with he|he
  · rw [he.neg_one_pow] at ho
    norm_num at ho
  exact he

theorem turn_abs_le (c : D.Cycle N t) (hj : 0 < j) :
    |D.Pval (turns N j) t| ≤ |D.Pval N t| := by
  rw [c.P_turns,abs_pow]
  exact pow_le_of_le_one (abs_nonneg _) c.P_lt.le hj.ne'

theorem negative_prefix (ho : orientation W = 1) (r : D.Pieces W B N j t)
    (he : orientation (turns N j) = -1) : orientation B = -1 := by
  rw [r.word,orientation_append,he,mul_neg_one] at ho
  linarith only [ho]

theorem positive_prefix (ho : orientation C = -1) (r : D.Pieces C B N j t)
    (he : orientation (turns N j) = -1) : orientation B = 1 := by
  rw [r.word,orientation_append,he,mul_neg_one,neg_inj] at ho
  exact ho

end Last

namespace LastWindow

variable (h : LastWindow D m C W v t)
include h

theorem s_upper : 1 - D.g W 1 ≤ 5.48 * |D.Pval C 1| * D.Pval W 1 := by
  have he := h.displacement
  have hh := mul_le_mul_of_nonneg_left h.tau_lt.le h.mass_pos.le
  unfold mass at he hh
  linarith only [he,hh]

/-- In a simultaneous meeting we stop the decreasing word at its
first visit, which must be the end of a positive prefix. -/
theorem C_landing :
    ∃ V, D.Landing V (D.g C t) t ∧ ((D.Clear C t ∧ V = C) ∨ orientation V = 1) := by
  rcases h.decreasing.end_case with hc|hc
  · exact ⟨C,⟨hc.domain.toSegment,h.comp.cycle.nonempty,h.C_pos.le,
      h.C_lt.trans h.t_gt,hc.high⟩,Or.inl ⟨hc,rfl⟩⟩
  obtain ⟨V,M,k,r⟩ := hc.split
  exact ⟨V,by rw [r.segment.start]; exact h.prefix_C r,
    Or.inr (positive_prefix h.negativeCycle.oriented r (h.decreasing_tail r))⟩

/-- At the split, the whole derivative is bounded by the product of
the derivative of the prefix with that of a single turn. -/
theorem W_prefix_bound (r : D.Pieces W B N j t) :
    D.Pval W 1 ≤ t * |D.Pval B t| * |D.Pval N t| := by
  have hs := h.endpoints.scaled_W
  rw [Last.Landing.product r] at hs
  apply hs.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.t_pos.le
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (turn_abs_le r.cycle r.copies) (abs_nonneg _)

theorem same_start (r : D.Pieces W B N j t) (hn : orientation (turns N j) = -1) :
    D.g W t = D.g C t := by
  apply h.ordered.eq_or_lt.resolve_right
  intro hlt
  obtain ⟨V,hv,_⟩ := h.C_landing
  have hb := h.prefix_W r
  have hg := negative_distinct hb r.cycle hv (r.segment.start.symm.trans_lt hlt)
    (negative_prefix h.orient r hn) h.sign (r.prefix_shorter.le.trans h.comp.length)
  rw [← r.segment.start] at hg
  have hu := (h.W_prefix_bound r).trans
    (mul_le_of_le_one_right (mul_nonneg h.t_pos.le (abs_nonneg _)) r.cycle.P_lt.le)
  exact distinct_impossible h.p_pos h.p_lt.le h.positive h.U_ge h.s_upper h.endpoints.gap
    (by linarith only [hu,hg])

theorem same_landing (r : D.Pieces W B N j t) (hn : orientation (turns N j) = -1) :
    B = C ∧ D.Clear C t := by
  obtain ⟨V,hv,he⟩ := h.C_landing
  have hb := h.prefix_W r
  have heq := r.segment.start.symm.trans (h.same_start r hn)
  rw [heq] at hb
  have hw := same_word hb.toSegment hv.toSegment hb.nonempty hv.nonempty hb.high hv.high
  rcases he with ⟨hc,he⟩|ho
  · exact ⟨hw.trans he,hc⟩
  have hm := negative_prefix h.orient r hn
  rw [hw,ho] at hm
  norm_num at hm

theorem earlier_chord (r : D.Pieces W C N j t) :
    (1 - 1/t) * D.Pval W 1 ≤ |D.Pval N t| * (1-D.g C t) := by
  have hb := h.prefix_W r
  have hh := h.sign.self hb.toSegment hb.nonempty h.comp.cycle_length hb.nonneg hb.lt.le hb.high
  have he := endpoint_chord hb.domain h.comp.cycle.domain hb.nonempty h.t_gt hh
  rw [h.comp.cycle.start,abs_of_pos (sub_pos.mpr h.C_lt)] at he
  have hi : 0 < 1 - 1/t := sub_pos.mpr ((div_lt_one h.t_pos).mpr h.t_gt)
  apply (mul_le_mul_of_nonneg_left (h.W_prefix_bound r) hi.le).trans
  rw [show (1 - 1/t) * (t * |D.Pval C t| * |D.Pval N t|) =
    |D.Pval N t| * ((t-1)*|D.Pval C t|) by have := h.t_pos; field_simp]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

/-- The opposite point of the common landing, if the partner were
earlier, provides the upper bound on the multiplier for the scalar
contradiction. -/
theorem negative_partner (r : D.Pieces W C N j t) (hn : orientation (turns N j) = -1) :
    D.partner C 1 = t := by
  apply h.partner_le.eq_or_lt.resolve_right
  intro ht
  have hc := h.negativeCycle
  have hr := (negative_turns r.cycle hn).1
  have hh := opposite_room hc (h.prefix_W r) r.cycle hr h.sign
    (r.cycle_shorter.le.trans h.comp.length) ht
  have he := r.segment.start
  exact earlier_impossible h.p_pos h.positive (abs_pos.mpr r.cycle.P_ne)
    h.t_gt h.endpoints.U_le.le hc.partner_pos h.log_beta ht h.s_upper hh (h.earlier_chord r)
    (by linarith only [he,h.endpoints.area_W])

/-- The only negative-suffix possibility before the double-turn
exclusion. The positive return at the partner consists of two
copies of the negative period. -/
theorem negative_alternative (r : D.Pieces W B N j t)
    (hn : orientation (turns N j) = -1) :
    B = C ∧ D.Clear C t ∧ D.partner C 1 = t ∧
      D.Pval N t < 0 ∧ Odd j ∧ C = N ++ flipLast N := by
  obtain ⟨hbc,hc⟩ := h.same_landing r hn
  subst B
  obtain ⟨hp,hj⟩ := negative_turns r.cycle hn
  have he := h.negative_partner r hn
  refine ⟨rfl,hc,he,hp,hj,?_⟩
  obtain ⟨M,hM,hp'⟩ := h.negativeCycle.partner_period
  rw [he] at hM hp'
  have heq := hM.toSegment.unique r.cycle.toSegment (hM.least.symm.trans r.cycle.least)
  subst M
  rcases hp' with ⟨hpos,_⟩|⟨_,hd⟩
  · exact (hp.not_ge hpos.le).elim
  have hm := congrArg flipLast hd
  rwa [flipLast_flipLast,flipLast_append N r.cycle.nonempty] at hm

end LastWindow

end RealPowers
