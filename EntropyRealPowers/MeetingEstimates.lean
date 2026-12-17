import EntropyRealPowers.SingleTurn
import EntropyRealPowers.Positive

/-!
# The gap at the partner and the decomposition of a failing cycle

First we give the three consecutive inequalities for the gap in Lemma 12.1.
Then we start with the induction hypotheses at the original minimum.
We construct the first meeting and prove that a failure of the cycle bound
would give exactly one negative turn. None of these deductions uses the
exclusion of the last meeting from Sections 18–21.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A C : Word} {x t : ℝ} {j : ℕ}

/-- The first two inequalities of (12.2) and the estimate for the
opposite displacement. With an upper bound on k the two tangent
estimates alone are available in `NegativeCycle.displacement_at`. -/
theorem NegativeCycle.two_displacements (h : D.NegativeCycle C 1)
    (ht : t ∈ Icc 1 ((D.partner C 1)^D.α)) :
    let p := |D.Pval C 1|
    let k := D.σ * (1-D.Hval C 1)
    let v := RealPowers.Comparison.nextArgument D.α p k t
    v ≤ D.G C (-t)^D.α ∧
    1+p*(1+t)/(1+D.σ*(1-D.Hval C 1+p)*(1+t)) ≤ v ∧
    (p/D.α)*(v-1)/(1-k*(v-1)) ≤ 1-D.G C (D.G C (-t)^D.α) := by
  have hd := h.displacement_at ht le_rfl
  exact ⟨hd.grow, hd.grow_linear D.α_pos D.α_lt h.p_pos (zero_lt_one.trans_le ht.1),
    hd.shrink⟩

/-- Lemma 12.1. The first argument t₁ lies between one and b, so
monotonicity on that interval compares its image with S. -/
theorem NegativeCycle.partner_gap (h : D.NegativeCycle C 1) (hH : 0 < D.Hval C 1) :
    let p := |D.Pval C 1|
    let b := (D.partner C 1)^D.α
    let t₁ := D.G C (-1)^D.α
    let q := 2*p^2 / (1-D.δ*D.Hval C 1*(1-p))
    2*p^2 ≤ q ∧ q ≤ 1-D.G C t₁ ∧ 1-D.G C t₁ ≤ 1-D.G C b := by
  obtain ⟨hl, hu⟩ := h.first_displacement.gap D.α_pos D.α_lt h.p_pos h.P_lt hH
  have hn := h.next_argument_mem (t := 1) ⟨le_rfl,h.b_gt.le⟩
  exact ⟨hl, hu, sub_le_sub_left (h.G_decreases.antitoneOn
    (h.signed_pair ⟨hn.1.le,hn.2⟩).1 h.signed_at_partner hn.2) _⟩

/-- After normalization, the sign of the suffix follows from the
positive case of the period step. This is the input to Section 15. -/
theorem PeriodData.negative_of_failure (h : D.PeriodData W A C j x)
    (hc : D.CyclesThrough (W.length-1)) (hf : ¬ D.CycleBound W x) :
    D.BadCycle W A C j x := by
  obtain ⟨ht,hm⟩ := lt_min_iff.mp (lt_of_not_ge hf)
  have hn := (pow_ne_zero j h.parts.cycle.P_ne).lt_or_gt.resolve_right
    (fun hp ↦ hf (positiveLastPart h hp))
  exact ⟨h,hc,hn,ht,hm⟩

/-- Proposition 16.4 starting at the original minimum. We give the
first meeting t, express the two words in units of t, and retain the
positive denominator occurring in the displacement estimate. -/
theorem Cycle.single_turn_of_failure (h : D.Cycle W x) (hn : D.Pval W x < 0)
    (hs : D.SignThrough W.length) (hc : D.CyclesThrough (W.length-1))
    (hf : ¬ D.CycleBound W x) :
    ∃ (t : ℝ) (hm : D.Meeting W x t) (A C : Word),
      let E := D.rescale t hm.pos
      let p := |E.Pval C 1|
      let a₁ := 1-E.δ*E.Hval A 1
      let d := 1-E.δ*E.Hval W 1
      E.Pieces W A C 1 1 ∧ W = A ++ C ∧ C.length < W.length ∧
      0 < E.Pval A 1 ∧ E.Pval C 1 < 0 ∧ 0 < d ∧
      d = 1-E.δ*E.Hval C 1 + p*(1-a₁) ∧ 2/d ≤ E.chainTau A C 1 := by
  have hlen : 2 ≤ W.length := by
    have hp := (word_ne_iff W).mp h.nonempty
    by_contra! hlt
    apply hf
    apply (min_le_left _ _).trans
    rw [Hval, show W.length = 1 by omega, H_one]
    exact D.threshold_lt_one.le
  have hcl : D.Clear W x := ⟨h.domain,h.pos,by rw [h.start]; exact h.high⟩
  obtain ⟨t,hm⟩ := first_meeting hlen hcl h.start.le
  obtain ⟨A,C,j,hp⟩ := hm.normalize.split
  have ht := hm.pos
  have hz : (D.rescale t ht).PeriodData W A C j (x/t) :=
    ⟨hs.rescale _ ht, h.rescale_div ht, by rwa [h.domain.P_div ht], hm.normalize, hp⟩
  have hb := hz.negative_of_failure (hc.rescale _ ht)
    (fun he ↦ hf ((h.domain.bound_div ht).mp he))
  obtain ⟨rfl,he,hd,hq⟩ := hb.single_turn
  exact ⟨t,hm,A,C,hp,he,hp.cycle_shorter,hb.prefix_pos,hb.cycle_neg,hb.coeff_pos,hd,hq⟩

end Model

end RealPowers
