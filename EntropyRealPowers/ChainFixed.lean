import EntropyRealPowers.ChainDistortion
import EntropyRealPowers.ChainDefs
import EntropyRealPowers.Partner

/-!
# The chain with terminal value fixed at one

Write s for the preimage of one under the current inverse, g for the
common increasing prefix, and n for the absolute derivative of the
current inverse at one. The distance to the preceding point is
`s-g(s)`. We follow two quantities as the chain is extended.

* The corrected coefficient `1-δH+2n/(s-g(s))` increases.
* For any common endpoint Y above s, the quotient
  `(Y-s)(s-g(s))/(n(g(Y)-g(s)))` decreases.

The second quantity incorporates the distortion from s to Y in the
induction. This removes all square roots from the calculation.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

open Real

variable {D : Model} {V C R N : Word} {a b c r s t u x y z : ℝ} {m : ℕ}

/-- Both comparisons for the last point of a chain. The common
endpoint in the second comparison can still be chosen later. -/
structure ChainFixed (D : Model) (V C N : Word) : Prop where
  inverse : D.Domain N 1
  prefixDomain : D.Domain V (D.g N 1)
  gap : D.g V (D.g N 1) < D.g N 1
  coefficient : D.chainCoeff V C ≤
    1-D.δ*D.Hval N 1 + 2*|D.Pval N 1|/(D.g N 1-D.g V (D.g N 1))
  quotient : ∀ Y, D.g N 1 < Y → D.Domain V Y →
    (Y-D.g N 1)*(D.g N 1-D.g V (D.g N 1))/(|D.Pval N 1| *(D.g V Y-D.g V (D.g N 1))) ≤
    (Y-1)*(1-D.g V 1)/(|D.Pval C 1| *(D.g V Y-D.g V 1))

namespace Chain

variable (h : D.Chain V C N t)
include h

theorem domain_one : D.Domain N 1 :=
  (h.cycle.domain_pair zero_lt_one (h.one_le.trans h.cycle.lt_partner.le)).1

/-- The new preimage lies at or above the current minimum, but
strictly below the partner. -/
theorem point_mem : D.g N 1 ∈ Ico t (D.partner N t) := by
  have hc := h.cycle
  have hd := h.domain_one
  constructor
  · exact hc.start.symm.trans_le (hc.g_decreases.antitoneOn hd hc.domain h.one_le)
  · rw [← D.G_one hc.nonempty]
    exact (hc.G_decreases hc.signed_opposite (hd.signed_one hc.nonempty)
      ((neg_neg_of_pos hc.argument_pos).trans zero_lt_one)).trans_eq hc.partner_left

theorem inverse_negative : D.Pval N 1 < 0 :=
  h.domain_one.orientation_neg.mpr h.cycle.oriented

theorem n_pos : 0 < |D.Pval N 1| := abs_pos.mpr h.inverse_negative.ne

end Chain

/-- The logarithmic derivative of the composite. We use the split
formula for H so that no second differentiation is needed here. -/
theorem coefficient_append (h : D.Domain (V ++ N) 1)
    (hv : V ≠ []) (hn : N ≠ []) (hneg : D.Pval N 1 < 0) :
    1-D.δ*D.Hval N 1 = 1-D.δ*D.Hval (V ++ N) 1 +
      2*|D.Pval N 1| * halfN (D.g V) (D.g N 1) := by
  have hd := h.toSegment.split.1.domain
  have hp := hd.pos hv
  rw [h.H_append hv hn, hd.H_eq hv,halfN,hd.N_eq,abs_of_neg hneg]
  field_simp
  ring

namespace Chain

/-- The two invariants are propagated by a single tangent estimate
and the cross-ratio comparison on the two adjacent intervals. -/
theorem fixed (h : D.Chain V C N t) (hd : D.Domain V 1)
    (hp : 0 < D.Pval V 1) (hx : D.g V 1 < 1) : D.ChainFixed V C N := by
  have ho := hd.orientation_pos.mp hp
  induction h with
  | initial hc =>
    refine ⟨hc.domain,?_,?_,?_,?_⟩
    · rwa [hc.start]
    · rwa [hc.start]
    · rw [hc.start,chainCoeff]
    · intro Y _ _
      rw [hc.start]
  | @next R N y t prev meeting parts beyond pos negative ih =>
    have h := Chain.next prev meeting parts beyond pos negative
    have hw : R = V ++ N := by simpa using parts.word
    have hR := prev.domain_one
    rw [hw] at hR
    have hV := hR.toSegment.split.1.domain
    have he : D.g R 1 = D.g V (D.g N 1) := by rw [hw,g_append]
    have hlt : D.g R 1 < D.g N 1 :=
      (prev.point_mem.2.trans beyond).trans_le h.point_mem.1
    have hpos := hV.orientation_pos.mpr ho
    have hn : |D.Pval R 1| = D.Pval V (D.g N 1) * |D.Pval N 1| := by
      rw [hw,hR.P_append,abs_mul,abs_of_pos hpos]
    refine ⟨h.domain_one,hV,he.symm.trans_lt hlt,?_,?_⟩
    · apply ih.coefficient.trans
      have he' := coefficient_append hR parts.nonempty parts.cycle.nonempty h.inverse_negative
      rw [← hw] at he'
      have hcorr := corrected_coefficient ih.prefixDomain hV ho hlt h.n_pos
      rw [hn,he',he]
      rw [he] at hcorr
      linarith only [hcorr]
    · intro Y hY hdY
      apply le_trans _ (ih.quotient Y (hlt.trans hY) hdY)
      have hq := adjacent_quotients ih.prefixDomain hV hdY ho hlt hY h.n_pos
      rw [he] at hq
      rwa [hn,he]

end Chain

end Model

end RealPowers
