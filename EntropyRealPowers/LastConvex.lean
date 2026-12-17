import EntropyRealPowers.LastFirst

/-!
# Convexity on the common interval

The sign theorem applies at every interior terminal value. Indeed,
the starting point lies between its strictly positive value at the
meeting and its initial value one. Thus the decreasing inverse is
convex. Continuity includes the endpoint even if there is a meeting
there, so no new comparison is needed to prove convexity.
-/

noncomputable section

namespace RealPowers.LastWindow

open Real Set Model Last

variable {D : Model} {W C : Word} {m : ℕ} {v t y : ℝ}
variable (h : LastWindow D m C W v t)
include h

theorem C_domain (hy : y ∈ Icc 1 t) : D.Domain C y := by
  apply h.comp.cycle.domain.interval h.decreasing.domain
  rwa [uIcc_of_le h.t_gt.le]

/-- The derivative is negative and increases throughout the common
interval. The sign of the curvature is only needed in the interior. -/
theorem C_convex : MonotoneOn (D.Pval C) (Icc 1 t) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro y hy
    exact (h.C_domain hy).Pval_hasDerivAt.continuousAt.continuousWithinAt
  · intro y hy
    exact (h.C_domain (interior_subset hy)).Pval_hasDerivAt.differentiableAt.differentiableWithinAt
  intro y hy
  rw [interior_Icc] at hy
  have hc := h.decreasing.before y ⟨hy.1.le,hy.2⟩
  have hn := h.negativeCycle
  have hp := (h.pos.trans_le h.ordered).trans (hn.g_decreases hc.domain h.decreasing.domain hy.2)
  have hl := (hn.g_decreases hn.domain hc.domain hy.1).trans_eq hn.start
  have hH := h.sign.self hc.domain.toSegment hn.nonempty h.comp.cycle_length hp.le
    (hl.trans hy.1).le hc.high
  rw [hc.domain.H_eq hn.nonempty] at hH
  have hk := pos_of_mul_pos_right hH hc.pos.le
  have hd := hc.domain.orientation_neg.mpr hn.oriented
  rw [hc.domain.Pval_hasDerivAt.deriv]
  exact mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr D.δ_pos.le) hk.le) hd.le

/-- Integrate the derivative against its lower bound at one. -/
theorem C_chord : t - D.g C t ≤ (1 + |D.Pval C 1|) * (t-1) := by
  have hc := le_of_nonneg_deriv (f := fun y => D.g C y - D.Pval C 1 * y)
    (d := fun y => D.Pval C y - D.Pval C 1) h.t_gt.le (by
      intro y hy
      simpa using! (h.C_domain hy).hasDerivAt.sub ((hasDerivAt_id' y).const_mul (D.Pval C 1)))
    (fun y hy => sub_nonneg.mpr (h.C_convex ⟨le_rfl,h.t_gt.le⟩ hy hy.1))
  rw [abs_of_neg h.comp.negative]
  linarith only [hc,h.comp.cycle.start]

end RealPowers.LastWindow
