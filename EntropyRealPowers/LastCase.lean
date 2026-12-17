import EntropyRealPowers.LastRealization
import EntropyRealPowers.LastMeeting

/-!
# Exclusion of the positive last part at the last minimum

We now use all three signed tangents, the displacement estimates and
the prefix induction at the actual endpoints. In particular, the value
at signed argument zero and the value at terminal point one are read
on the same prefix. This is where the strict negativity at zero enters
the final length estimate.

The theorem `LastCase.impossible` takes only the pair of words and
the meeting alternative of Section 18. All numerical inequalities and
all dynamical steps of Sections 19–21 are derived in its proof.
-/

noncomputable section

namespace RealPowers.LastCase

open Real Set Model Last

variable {D : Model} {W C B N V : Word} {m j n : ℕ} {v t : ℝ}
variable (h : LastCase D m C W B N v t j)
include h

/-- A change of sign at zero leaves the signed argument unchanged. -/
theorem left_value (he : W = V ++ flipLast C) : D.g V (D.G C 0) < 0 := by
  have hz := h.zero
  rw [he,D.G_append V (flipLast_ne_nil.mpr h.comp.cycle.nonempty),
    D.G_flipLast h.comp.cycle.nonempty,neg_zero] at hz
  exact hz

theorem middle_value (he : W = V ++ flipLast C) : D.g V (D.G C (-1)) = D.g W 1 := by
  rw [he,D.g_append,h.Z_eq]

theorem end_value (n : ℕ) : D.g (B ++ turns (flipLast C) n) t = D.g W t :=
  (h.prefix_end n).1.trans h.pieces.segment.start.symm

/-- Displacement on the positive word, in the normalization used
when eliminating the derivative factors. -/
theorem right_area (he : W = V ++ flipLast C) (hv : V ≠ []) :
    (measured D C W V t).m * (measured D C W V t).F ≤ D.g W t - D.g W 1 := by
  rw [h.measured_mass he,Data.F,h.measured_a he hv]
  change (|D.Pval C 1| * D.Pval W 1) *
    (tangent D.α (log t) (A D W 1) / |D.Pval C 1|) ≤ _
  rw [mul_comm |D.Pval C 1|,mul_assoc,mul_div_cancel₀ _ h.p_pos.ne']
  exact h.endpoints.tangent_W.2

/-- Verify the analytic hypotheses with the actual prefix and its
endpoint values. For zero additional turns the stronger landing
estimate applies to this prefix itself. -/
theorem measured_prefix (he : W = (B ++ turns (flipLast C) n) ++ flipLast C) :
    PrefixBounds (measured D C W (B ++ turns (flipLast C) n) t) (measuredPrefix D C B n t) := by
  let V := B ++ turns (flipLast C) n
  have hs := h.signed_values V
  have hp := h.prefix_on n
  have hY : Icc (D.G C 0) (exp (log t)) ⊆ Icc 1 t := by
    rw [exp_log h.t_pos]
    exact Icc_subset_Icc_left h.Y_mem.1
  have hZ : Icc (D.G C (-1)) (exp (log t)) ⊆ Icc 1 t := by
    rw [exp_log h.t_pos]
    exact Icc_subset_Icc_left h.Z_mem.1
  have ht := h.landing.P_pos h.t_pos le_rfl
  have hμ := h.turn_pos (right_mem_Icc.mpr h.t_gt.le)
  refine ⟨hs.three,h.left_value he,?_,?_,?_,?_,rfl,rfl,?_,?_,?_,?_,?_,
    hμ.le,h.slope_half.le,ht,?_,?_,?_,?_⟩
  · rw [h.measured_s he,sub_sub_cancel]
    exact h.middle_value he
  · change 0 < D.g V (exp (log t))
    rw [exp_log h.t_pos]
    exact h.pos.trans_eq (h.end_value n).symm
  · change (measured D C W V t).E ≤ 1 - D.g (B ++ turns (flipLast C) n) (exp (log t))
    rw [exp_log h.t_pos,h.end_value n]
    exact h.endpoints.tangent_C.2.trans (sub_le_sub_left h.ordered 1)
  · change (measured D C W V t).m * (measured D C W V t).F ≤
      D.g (B ++ turns (flipLast C) n) (exp (log t)) - D.g V (D.G C (-1))
    rw [exp_log h.t_pos,h.end_value n,h.middle_value he]
    exact h.right_area he hp.nonempty
  · exact fun _ hy => (hp.domain _ (hY hy)).hasDerivAt
  · exact fun _ hy => derivative_P (hp.domain _ (hY hy)) hp.nonempty
  · exact fun _ hy => hp.P_pos (hY hy)
  · exact fun _ hy => (hp.coeff _ (hY hy)).1
  · change D.Pval (B ++ turns (flipLast C) n) (exp (log t)) = _
    rw [exp_log h.t_pos]
    exact (h.prefix_end n).2
  · dsimp only [measuredPrefix,measured]
    rw [exp_log h.t_pos,(h.prefix_end n).1]
    exact h.landing.basic_diagonal
  · change n = 0 → _
    rintro rfl y hy
    have hy' := hZ hy
    simpa only [measured,measuredPrefix,turns_zero,List.append_nil] using
      h.landing.coeff_lower (zero_lt_one.trans_le hy'.1) hy'.2
  · change n = 0 → _
    rintro rfl hw hμ' y hy
    have hy' := hZ hy
    simpa only [measured,measuredPrefix,turns_zero,List.append_nil] using
      h.landing.coeff_strong hw hμ' (zero_lt_one.trans_le hy'.1) hy'.2
  · intro _ hw hμ'
    dsimp only [measuredPrefix,measured]
    rw [exp_log h.t_pos,(h.prefix_end n).1]
    exact h.landing.strong_diagonal hw hμ'

/-- Short intervals are already impossible by Section 20. -/
theorem length_lower : 0.48 < log t := by
  obtain ⟨n,he⟩ := h.at_partner.2.2.2
  exact Short.length_lower (h.measured_bounds he) (h.measured_chain he) (h.measured_cycle he)
    (h.measured_prefix he)

/-- The last alternative of Proposition 18.7 cannot occur. -/
theorem impossible : False := by
  obtain ⟨n,he⟩ := h.at_partner.2.2.2
  exact exclude_partner (h.measured_bounds he) (h.measured_chain he)
    (h.measured_cycle he) (h.measured_prefix he)

end RealPowers.LastCase
