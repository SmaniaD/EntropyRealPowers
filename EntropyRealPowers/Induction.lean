import EntropyRealPowers.ChainEnd
import EntropyRealPowers.Positive
import EntropyRealPowers.LastExtend

/-!
# Closing the simultaneous induction

A failure of the estimate on a negative cycle gives a pair of inverse
branches at the end of each chain. The order of their first meetings
would extend any such chain, including one with the smallest possible
last period. This contradiction proves the period step. We can now
alternate the period step with the sign step at every length.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

/-- The decreasing suffix case. Both the initial and the subsequent
prefixes have the required comparison, even if the inverse starts below
zero at the first meeting. -/
theorem excludeBadCycles : ExcludeBadCycles := by
  intro D W A C j x h
  apply h.comp.negCycle.no_infinite_extension A
  intro N t hc
  obtain ⟨v,hpair⟩ := h.pair hc
  exact hpair.extend (h.shorter.rescale t hc.cycle.pos) allComparisons

/-- Proposition 10.4. The witness sign through a given length and the
cycle estimate at all shorter lengths imply the estimate at that length. -/
theorem cycle_step {D : Model} {W : Word} {x : ℝ}
    (hs : D.SignThrough W.length) (hc : D.CyclesThrough (W.length-1))
    (hw : D.Cycle W x) (hn : D.Pval W x < 0) : D.CycleBound W x :=
  period_step positiveLastPart excludeBadCycles hs hc hw hn

/-- The witness sign and the quantitative cycle estimate at every stage. -/
theorem sign_and_cycles (D : Model) (m : ℕ) :
    D.SignThrough (m+1) ∧ D.CyclesThrough m :=
  D.joint_induction allComparisons positiveLastPart excludeBadCycles m

/-- Proposition 5.3 in any positive unit of length. -/
theorem sign_through (D : Model) (m : ℕ) : D.SignThrough m :=
  (D.sign_and_cycles m).1.mono (Nat.le_succ _)

/-- Theorem 10.1 in units of D. -/
theorem cycle_bound {D : Model} {W : Word} {x : ℝ} (hw : D.Cycle W x)
    (hn : D.Pval W x < 0) :
    min D.threshold ((1+D.α)*|D.Pval W x|) ≤ D.Hval W x :=
  (D.sign_and_cycles W.length).2 W x le_rfl hw hn

end Model

end RealPowers
