import EntropyRealPowers.SpaceModel
import EntropyRealPowers.SpacePositive

/-!
# A positive prefix at a comparison

Here we collect the consequences needed after the comparison, in
particular at the meeting of the two realizations of a word. The
improved bound on intermediate points and the displacement at the
partner do not depend on the orientation of the prefix.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

open RealPowers.Comparison

namespace Model

variable {D : Model} {C A B : Word} {t u v x : ℝ} {i j m : ℕ}

namespace Comparison

variable (h : D.Comparison m C A v)
include h

theorem negCycle : D.NegativeCycle C 1 := ⟨h.cycle,h.negative⟩

theorem b_gt : 1 < (D.partner C 1)^D.α := h.negCycle.b_gt

theorem signed_C : D.SignedDomain C ((D.partner C 1)^D.α) :=
  h.negCycle.signed_at_partner

theorem v_mem : v ∈ Ico 1 (D.partner C 1) :=
  ⟨h.terminal.le,h.terminal_lt.trans h.negCycle.Z_lt⟩

theorem high_v : D.High (D.g A v) A.length v :=
  h.negCycle.high_terminal h.v_mem h.other_high h.other.iterate

theorem x_lt (ho : orientation A = 1) :
    D.g A v < D.G C ((D.partner C 1)^D.α) :=
  h.negCycle.positive_lt h.other.toSegment ho h.other_lt h.v_mem h.other_high

theorem G_le (ho : orientation A = 1) :
    D.G A ((D.partner C 1)^D.α) ≤ D.G C ((D.partner C 1)^D.α) :=
  (h.negCycle.positive_space h.other.toSegment ho h.other_lt h.v_mem h.other_high).2

theorem signed_A (ho : orientation A = 1) :
    D.SignedDomain A ((D.partner C 1)^D.α) :=
  (h.negCycle.positive_space h.other.toSegment ho h.other_lt h.v_mem h.other_high).1

theorem S_pos (ho : orientation A = 1) : 0 < D.G C ((D.partner C 1)^D.α) :=
  h.other_nonneg.trans_lt (h.x_lt ho)

theorem p_small (ho : orientation A = 1) :
    |D.Pval C 1| < max (13/23) (D.threshold/(1+D.α)) :=
  h.negCycle.p_small h.bound (h.S_pos ho).le

theorem p_lt (ho : orientation A = 1) : |D.Pval C 1| < 4/7 :=
  h.negCycle.p_lt h.bound (h.S_pos ho).le

theorem p_le_H (ho : orientation A = 1) : |D.Pval C 1| ≤ D.Hval C 1 :=
  h.negCycle.p_le_H h.bound (h.S_pos ho).le

theorem H_pos : 0 < D.Hval C 1 := by
  apply lt_of_lt_of_le _ h.bound
  rw [D.threshold_eq_h₀]
  exact lt_min (h₀_pos D.α_pos) (mul_pos (add_pos zero_lt_one D.α_pos) h.negCycle.p_pos)

theorem gap_pos :
    0 < 1-D.δ*D.Hval C 1*(1-|D.Pval C 1|) :=
  h.negCycle.gap_pos h.H_pos

theorem gap :
    2*|D.Pval C 1|^2/(1-D.δ*D.Hval C 1*(1-|D.Pval C 1|)) ≤
      1-D.G C ((D.partner C 1)^D.α) :=
  h.negCycle.gap h.H_pos

theorem grow_pos :
    0 < 1+D.σ*(1-D.Hval C 1+|D.Pval C 1|)*(1+(D.partner C 1)^D.α) :=
  h.negCycle.grow_pos

theorem grow :
    1+|D.Pval C 1| *(1+(D.partner C 1)^D.α)/
      (1+D.σ*(1-D.Hval C 1+|D.Pval C 1|)*(1+(D.partner C 1)^D.α)) ≤
        (D.partner C 1)^D.α :=
  h.negCycle.grow

end Comparison

end Model

end RealPowers
