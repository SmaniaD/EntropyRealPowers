import EntropyRealPowers.LastCommon
import EntropyRealPowers.LastBeta
import EntropyRealPowers.LastLandingScale
import EntropyRealPowers.LastSeparation

/-!
# The two positions of the partner

Here we pass from the common interval to a meeting of the increasing
word with a positive suffix. The original word starts below the
diagonal on the entire interval below one. Its prefix at the new
minimum is a positive landing. We retain both statements, since the
small-length part of the proof uses the first and the estimates at
the junction use the second.
-/

noncomputable section

namespace RealPowers

open Real Set Model Last Filter Topology

variable {D : Model} {C W B N : Word} {m j : ℕ} {v t y : ℝ}

namespace LastPair

variable (h : LastPair D m C W v)
include h

theorem landing_of_pos (hx : 0 < D.g W 1) : Last.Landing.Positive D m W :=
  ⟨⟨h.comp.domain.toSegment,h.nonempty,hx.le,h.comp.start,h.comp.high⟩,
    hx,h.orient,⟨C,h.comp.cycle⟩,h.sign,h.comp.length⟩

/-- The signed value at zero is negative, and every possible
intersection with the diagonal would be an upward crossing of
`y - g(y)`. -/
theorem below_of_pos (hx : 0 < D.g W 1) (hy : 0 < y) (hy' : y ≤ 1) : D.g W y < y := by
  have ha := h.landing_of_pos hx
  have hg : D.g W 0 < 0 := by
    rw [← D.G_root h.nonempty,zero_rpow D.α_pos.ne']
    exact h.zero
  have hl := ((D.g_continuous W).continuousAt (x := 0)).tendsto.eventually_lt_const hg
  obtain ⟨z,hz,hz'⟩ := ((show ∀ᶠ z in 𝓝[>] 0, z ∈ Ioo 0 y from
    Ioo_mem_nhdsGT hy).and (hl.filter_mono nhdsWithin_le_nhds)).exists
  apply below_diagonal h.nonempty hz.2 (hz'.trans hz.1).le
  intro u hu
  have hp := hz.1.trans_le hu.1
  have hle := hu.2.trans hy'
  refine ⟨ha.domain hp hle,?_⟩
  rcases hle.eq_or_lt with he|hlt
  · rw [he]
    exact fun i hi hw => (h.comp.high i hi hw).le
  have hh := (Last.Landing.interior_high ha.landing h.comp.cycle (u := u ^ D.α) (by
    rw [abs_of_pos (rpow_pos_of_pos hp _)]
    exact rpow_lt_one hp.le hlt D.α_pos)).2
  rw [D.G_root h.nonempty] at hh
  exact fun i hi hw => hlt.le.trans (hh i hi hw).le

theorem below (hy : 0 < y) (hy' : y ≤ 1) (hd : D.Domain W y) : D.g W y < y := by
  rcases lt_or_ge 0 (D.g W 1) with hx|hx
  · exact h.below_of_pos hx hy hy'
  · exact (((D.g_strictMono h.orient).monotoneOn hd h.comp.domain hy').trans hx).trans_lt hy

theorem start_upper (hp : D.Pval W 1 < 1) :
    D.g W 1 < D.Pval W 1 - D.Pval W 1 * log (D.Pval W 1) := by
  rcases le_or_gt (D.g W 1) 0 with hx|hx
  · linarith only [hx,h.positive,
      mul_nonpos_of_nonneg_of_nonpos h.positive.le (log_nonpos h.positive.le hp.le)]
  have ha := h.landing_of_pos hx
  apply Before.start_upper (g := D.g W) (g' := D.Pval W) h.positive hp
    (h.below_of_pos hx h.positive hp.le)
  · exact fun _ hy => (ha.domain (h.positive.trans_le hy.1) hy.2).hasDerivAt
  · exact fun _ _ hy => ha.scaled_upper (h.positive.trans_le hy.1) hy.2

end LastPair

namespace LastCase

variable (h : LastCase D m C W B N v t j)
include h

theorem t_gt : 1 < t := h.negativeCycle.lt_partner.trans_le h.partner_le

theorem t_pos : 0 < t := h.pieces.cycle.pos

theorem endpoints : Interval D C W t :=
  h.interval h.t_gt h.pieces.segment.domain h.common h.ordered

theorem U_pos : 0 < log t := log_pos h.t_gt

theorem U_ge : 2 * |D.Pval C 1| ≤ log t :=
  h.log_beta.trans (log_le_log h.negativeCycle.partner_pos h.partner_le)

theorem prefix_orient : orientation B = 1 := by
  have ho := h.orient
  rwa [h.pieces.word,orientation_append,h.positive_tail,mul_one] at ho

theorem landing : LandingAt D m B t :=
  ⟨Last.Landing.prefix_landing h.pieces h.pos,h.pos.trans_eq h.pieces.segment.start,h.prefix_orient,
    ⟨N,h.pieces.cycle⟩,h.sign,h.pieces.prefix_shorter.le.trans h.comp.length⟩

theorem scaled_prefix :
    t * D.Pval B t ≤ exp 1 * t - D.g W t := by
  rw [h.pieces.segment.start]
  exact h.landing.endpoint

theorem tail_H : 0 < D.Hval (turns N j) t :=
  h.pieces.cycle.H_turns_pos h.sign (h.pieces.cycle_shorter.le.trans h.comp.length)
    h.pieces.copies

theorem tail_P : 0 < D.Pval (turns N j) t :=
  (h.pieces.cycle.turns_segment j).domain.orientation_pos.mpr h.positive_tail

theorem tail_scale : D.Pval W 1 ≤ t * (D.Pval B t * D.Pval (turns N j) t) := by
  rw [← Last.Landing.product h.pieces]
  exact h.endpoints.scaled_W

end LastCase

end RealPowers
