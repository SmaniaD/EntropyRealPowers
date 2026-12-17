import EntropyRealPowers.PartnerRecursion
import EntropyRealPowers.Meeting

/-!
# A finite sequence of first meetings with the same prefix

All minima use the original unit of the first cycle C. The index of
the relation records only the last cycle and its minimum. Induction on
the proof keeps every intermediate cycle available without having to
extend a finite sequence by arbitrary values.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

variable {C : Word} {j : ℕ}

/-- Each new minimum lies beyond the previous partner. The suffix is a
single negative turn and the prefix lands from a positive point. -/
inductive Chain (D : Model) (A C : Word) : Word → ℝ → Prop
  | initial (hc : D.NegativeCycle C 1) : D.Chain A C C 1
  | next {R N : Word} {y t : ℝ} (prev : D.Chain A C R y)
      (meeting : D.Meeting R y t) (parts : D.Pieces R A N 1 t)
      (beyond : D.partner R y < t) (pos : 0 < D.g A t) (negative : D.Pval N t < 0) :
      D.Chain A C N t

/-- Quotient of the displacement by the logarithmic speed at the
last minimum of the chain. -/
def chainTau (D : Model) (A N : Word) (t : ℝ) :=
  (t-D.g A t)/(t * |D.Pval N t| * D.Pval A t)

/-- The logarithmic derivative with the correction from the first
interval. This is the constant c_* in the comparison along the chain. -/
def chainCoeff (D : Model) (A C : Word) :=
  1-D.δ*D.Hval C 1 + 2 * |D.Pval C 1| / (1-D.g A 1)

namespace Chain

variable {N : Word}

theorem cycle (h : D.Chain A C N t) : D.NegativeCycle N t := by
  cases h with
  | initial hc => exact hc
  | next _ _ parts _ _ hn => exact ⟨parts.cycle,hn⟩

theorem initial_cycle (h : D.Chain A C N t) : D.NegativeCycle C 1 := by
  induction h with
  | initial hc => exact hc
  | next _ _ _ _ _ _ ih => exact ih

theorem one_le (h : D.Chain A C N t) : 1 ≤ t := by
  induction h with
  | initial _ => exact le_rfl
  | next _ hm _ _ _ _ ih => exact ih.trans hm.lt.le

theorem length (h : D.Chain A C N t) : N.length ≤ C.length := by
  induction h with
  | initial _ => exact le_rfl
  | next _ _ parts _ _ _ ih => exact parts.cycle_shorter.le.trans ih

theorem first (h : D.Chain A C N t) (ht : t = 1) : N = C := by
  cases h with
  | initial _ => rfl
  | next prev hm _ _ _ _ => exact False.elim ((prev.one_le.trans_lt hm.lt).ne ht.symm)

theorem landing (h : D.Chain A C N t) (ht : 1 < t) :
    0 < D.g A t ∧ D.Landing A (D.g A t) t := by
  cases h with
  | initial _ => exact False.elim (lt_irrefl _ ht)
  | next _ _ parts _ hp _ =>
    exact ⟨hp,parts.domain.toSegment,parts.nonempty,hp.le,parts.start_lt,parts.high⟩

end Chain

end Model

end RealPowers
