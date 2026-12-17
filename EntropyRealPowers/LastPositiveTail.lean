import EntropyRealPowers.LastFirst
import EntropyRealPowers.LastDistinct
import EntropyRealPowers.LastLandingMeet
import EntropyRealPowers.LastBeta
import EntropyRealPowers.ScalarFour

/-!
# The decreasing word cannot end positively

An increasing suffix in the decreasing word would have its junction
strictly between the partner and the meeting. The two opposite chords
then give a product bound on the inverse derivative, contradicting
the length of the common interval.
-/

noncomputable section

namespace RealPowers

open Real Set Model Last

variable {D : Model} {W C B N : Word} {m j : ℕ} {v t : ℝ}

namespace Last

/-- A convenient multiplication of the two chord bounds. -/
theorem four_bound {p z β r q : ℝ} (ht : 1 < t) (hβ : 0 < β)
    (hz : β < z) (hz' : z < t) (hq : 0 < q)
    (he : p = r * q) (hr : 2 * z * r ≤ t-1) (he' : 2 * q ≤ z-β) :
    4 * p ≤ (t-1)*(1-β/t) := by
  have h₁ := mul_le_mul_of_nonneg_right hr hq.le
  have h₂ := mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr ht.le)
  have hf := div_le_div_of_nonneg_left hβ.le (hβ.trans hz) hz'.le
  apply le_trans (b := (t-1) * (1-β/z))
  · rw [he]
    apply le_of_mul_le_mul_right _ (hβ.trans hz)
    rw [mul_assoc (t-1),sub_mul 1,one_mul,div_mul_cancel₀ _ (hβ.trans hz).ne']
    linarith only [h₁,h₂]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hf _) (sub_nonneg.mpr ht.le)

end Last

namespace LastWindow

variable (h : LastWindow D m C W v t)
include h

theorem U_ge : 2 * |D.Pval C 1| ≤ log t :=
  h.log_beta.trans (log_le_log h.negativeCycle.partner_pos h.partner_le)

theorem C_pos : 0 < D.g C t := h.pos.trans_le h.ordered

theorem prefix_C (r : D.Pieces C B N j t) : D.Landing B (D.g B t) t :=
  Last.Landing.prefix_landing r h.C_pos

theorem prefix_W (r : D.Pieces W B N j t) : D.Landing B (D.g B t) t :=
  Last.Landing.prefix_landing r h.pos

theorem opposite_ge (r : D.Pieces C B N j t) :
    D.SignedDomain (turns N j) (-(D.partner C 1 ^ D.α)) ∧
    D.partner C 1 ≤ D.G (turns N j) (-(D.partner C 1 ^ D.α)) := by
  have hn := h.negativeCycle
  have hd := hn.signed_opposite
  have hs := hn.partner_segment
  conv at hd => arg 2; rw [r.word]
  conv at hs => arg 2; rw [r.word,flipLast_append B r.tail_nonempty]
  rw [D.signedDomain_append B r.tail_nonempty] at hd
  refine ⟨hd.1,?_⟩
  rw [D.G_neg_root r.tail_nonempty,← hs.at_cut]
  exact hn.partner_minimum _

/-- The opposite point of the last part at one is an intermediate
point on the partner segment after moving to the larger argument.
This bounds it below by the partner. -/
theorem tail_order (r : D.Pieces C B N j t) (ho : orientation (turns N j) = 1) :
    D.Domain (turns N j) 1 ∧ D.partner C 1 < D.g (turns N j) 1 ∧
      D.g (turns N j) 1 < t ∧
      2 * D.Pval (turns N j) 1 ≤ D.g (turns N j) 1 - D.partner C 1 := by
  have hd := h.comp.cycle.domain
  rw [r.word,D.domain_append] at hd
  have he := r.cycle.turns_segment j
  have hw := r.tail_nonempty
  have hn := h.negativeCycle
  obtain ⟨hs,hb⟩ := h.opposite_ge r
  have h₁ := hd.1.signed_one hw
  have hlt := neg_lt_neg hn.b_gt
  have hu := hs.interval h₁ (t := -1) (by
    rw [uIcc_of_le (hlt.trans (by norm_num : (-1 : ℝ) < 1)).le]
    exact ⟨hlt.le,by norm_num⟩)
  have hz := hb.trans_lt (D.G_strictMono ho hs hu hlt)
  have hg := D.G_strictMono ho hu h₁ (by norm_num)
  rw [D.G_one hw] at hg
  have ht := (D.g_strictMono ho hd.1 he.domain h.t_gt).trans_eq he.start
  have hh := r.cycle.H_turns_pos h.sign (r.cycle_shorter.le.trans h.comp.cycle_length) r.copies
  have hh' := H_pos_before he.domain hd.1 hw h.t_gt hh.le
  have hp := twice_derivative hd.1 hu hh'
  rw [abs_of_pos (hd.1.orientation_pos.mpr ho),abs_of_neg (sub_neg.mpr hg),neg_sub] at hp
  exact ⟨hd.1,hz.trans hg,ht,hp.trans (sub_le_sub_left hz.le _)⟩

/-- Lemma on the last part of the decreasing inverse. -/
theorem decreasing_tail (r : D.Pieces C B N j t) : orientation (turns N j) = -1 := by
  rcases orientation_cases (turns N j) with ho|ho
  · obtain ⟨hd,hz,ht,hp⟩ := h.tail_order r ho
    have hb := h.negativeCycle.oriented
    rw [r.word,orientation_append,ho,mul_one] at hb
    have he := h.comp.cycle.start
    rw [r.word,D.g_append] at he
    have hh := negative_earlier (h.prefix_C r) r.cycle hb h.sign
      (r.prefix_shorter.le.trans h.comp.cycle_length)
      (h.negativeCycle.lt_partner.trans hz) ht he
    have hd' := h.comp.cycle.domain
    rw [r.word] at hd'
    have hf : |D.Pval C 1| =
        |D.Pval B (D.g (turns N j) 1)| * D.Pval (turns N j) 1 := by
      rw [r.word,hd'.P_append,abs_mul,abs_of_pos (hd.orientation_pos.mpr ho)]
    exact (four_impossible h.p_pos h.t_gt h.endpoints.U_le h.endpoints.U_p
      h.endpoints.U_quad h.beta
      (four_bound h.t_gt h.negativeCycle.partner_pos hz ht
        (hd.orientation_pos.mpr ho) hf hh hp)).elim
  · exact ho

end LastWindow

end RealPowers
