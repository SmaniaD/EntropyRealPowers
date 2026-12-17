import EntropyRealPowers.ChainControl
import EntropyRealPowers.ChainComparison

/-!
# Uniform displacement at the last meeting

The chain comparison bounds the change in the quotient. Its factor
depending on the distance to the last minimum is paid for by the
factor retained at the first minimum. Since the final bound is
independent of the number of copies, it applies to a maximal chain.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

open Displacement Real

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

variable {C : Word} {j : ℕ}

variable {N : Word}

namespace BadCycle

variable (h : D.BadCycle W A C j x)
include h

/-- Proposition 17.5. The proof distinguishes the initial cycle from
all later cycles. The same bound holds in both cases. -/
theorem uniform_tau (hc : D.Chain A C N t) :
    D.chainTau A N t ≤ Last.ceiling (D.α^2) := by
  obtain ⟨v,hv,hr,he⟩ := h.initial_bound
  rw [← h.tau_eq] at he
  rcases hc.one_le.eq_or_lt with ht | ht
  · have hN := hc.first ht.symm
    rw [← ht,hN]
    exact uniform_start D.α_pos D.α_lt hv.1 he
  · let u := Real.log t / 2
    have hu : 0 < u := half_pos (log_pos ht)
    have ht' : t = exp (2*u) := by
      rw [show 2*u = log t by unfold u; ring, exp_log hc.cycle.pos]
    obtain ⟨hpos,hbound⟩ := hc.comparison h.shorter_sign h.shorter
      h.toPeriodData.shorter_period h.prefix_short h.parts.domain h.prefix_pos
      h.parts.start_lt hu ht'
    exact Displacement.uniform D.α_pos D.α_lt hu hv hr h.meeting_coefficient_le
      h.p_pos (h.comp.p_lt h.increasing) (sub_pos.mpr h.parts.start_lt)
      h.prefix_coefficient.1 h.prefix_coefficient.2 h.tau_pos (h.chain_positive hc)
      h.chainCoeff_eq h.start_simple h.two_le_product he hpos hbound

theorem pair (hc : D.Chain A C N t) :
    ∃ v, LastPair (D.rescale t hc.cycle.pos) (W.length-1) N A v :=
  h.last_pair hc (h.uniform_tau hc)

end BadCycle

end Model

end RealPowers
