import EntropyRealPowers.LastNegativeTail
import EntropyRealPowers.LastDoubleTransfer
import EntropyRealPowers.LastDoubleBounds

/-!
# Exclusion of a double turn

At a double turn the derivative of the opposite word at the partner
is the square of the derivative of the shorter cycle. We estimate
the displacement on the opposite branch using this square. For the
original word we start the tangent at the other end, where the
curvature estimate of `LastDoubleTransfer` applies.
-/

noncomputable section

namespace RealPowers.LastWindow

open Real Set Model Last

variable {D : Model} {W C B N : Word} {m j : ℕ} {v t : ℝ}
variable (h : LastWindow D m C W v t)
include h

/-- Chords at the two endpoints of the increasing opposite word. -/
theorem double_chords (c : D.Cycle N t) (ht : D.partner C 1 = t) (he : C = N ++ flipLast N) :
    (t - 1) * |D.Pval N t| ^ 2 ≤ t - D.G C (-1) ∧
      2 * |D.Pval C 1| ≤ (D.G C (-1) - 1) * A D C 1 := by
  have hn := h.negativeCycle
  have hw := flipLast_ne_nil.mpr hn.nonempty
  have hd := (hn.domain_pair one_pos hn.lt_partner.le).2
  have hs : D.Segment (flipLast C) t t := ht ▸ hn.partner_segment
  have hh := h.cycle_opp_H
  rw [ht] at hh
  have hp : D.Pval (flipLast C) t = D.Pval N t ^ 2 := by
    rw [he,flipLast_append N (flipLast_ne_nil.mpr c.nonempty),flipLast_flipLast,
      (c.toSegment.append c.toSegment).domain.P_append,c.start,sq]
  have hz : D.G C (-1) = D.g (flipLast C) 1 := by simpa using D.G_neg_root hn.nonempty 1
  have hl := endpoint_chord hs.domain hd hw h.t_gt hh
  have hZ := hn.Z_lt.trans_eq ht
  rw [hp,abs_pow,hs.start,← hz,abs_of_neg (sub_neg.mpr hZ),neg_sub] at hl
  refine ⟨hl,?_⟩
  have hv : D.SignedDomain C (-1) := by
    simpa using (D.signedDomain_neg_root hn.nonempty one_pos).mpr hd
  have hg := signed_opposite D.α_pos (s := 1) (by norm_num)
    ((hn.domain.signed_one hn.nonempty).tangent hv)
  rw [coefficient_one hn.domain hn.nonempty,speed_one hn.domain hn.nonempty,
    D.G_one hn.nonempty,hn.start,abs_of_pos (sub_pos.mpr hn.Z_gt)] at hg
  exact (div_le_iff₀ hg.1).mp hg.2

/-- Keep the exact derivative factor on the increasing word. The
number of negative turns is at least one. -/
theorem double_speed (r : D.Pieces W C N j t) :
    D.Pval W 1 * scale (D.α ^ 2) (tangent D.α (log t) (D.α ^ 2)) ≤
      t * |D.Pval C t| * |D.Pval N t| := by
  have hs := ordinary_scale h.comp.domain h.increasing.domain h.nonempty h.t_gt h.coeff
  rw [abs_of_pos h.positive,Last.Landing.product r,abs_mul,← mul_assoc] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (turn_abs_le r.cycle r.copies)
    (mul_nonneg h.t_pos.le (abs_nonneg _)))

/-- The double turn contradicts the two scalar displacement estimates. -/
theorem no_double (hc : D.CyclesThrough m) (r : D.Pieces W C N j t) (hs : D.Clear C t)
    (ht : D.partner C 1 = t) (hn : D.Pval N t < 0) (he : C = N ++ flipLast N) : False := by
  let J := tangent D.α (log t) (D.α ^ 2)
  have hJ : 0 < J := h.U_pos.trans_le h.endpoints.I_ge
  have hJ' : J ≤ 1.28 := h.endpoints.I_lt.le
  have hr := abs_pos.mpr r.cycle.P_ne
  have hw := sq_nonneg D.α
  have hw' := pow_le_one₀ D.α_pos.le D.α_lt.le (n := 2)
  apply Double.impossible hr r.cycle.P_lt hJ hJ' hw hw' h.p_pos h.tau_lt.le
  · have hd : (d D.α (log t) - D.α ^ 2) * J = 2 := by
      exact mul_div_cancel₀ _ (sub_pos.mpr (h.coeff.trans_lt h.endpoints.tangent_W.1)).ne'
    have hC : A D C t ≤
        1 - (1-D.α^2)*min |D.Pval N t| (1/2) / (1+min |D.Pval N t| (1/2)) := by
      have hp := h.C_pos
      have hx := h.C_lt.trans h.t_gt
      rw [he] at hs hp hx ⊢
      exact double_coeff ⟨r.cycle,hn⟩ h.sign hc
        (r.cycle_shorter.le.trans h.comp.length) hs hp hx
    have hrev := (reverse_area h.comp.cycle.domain h.decreasing.domain h.comp.cycle.nonempty
      h.t_gt).2
    rw [h.comp.cycle.start,abs_of_pos (sub_pos.mpr h.C_lt),mul_assoc] at hrev
    apply Double.needed hw hr hJ hJ' hd hC h.positive h.C_lt (h.double_speed r) hrev
    have ha : D.Pval W 1 * J ≤ D.g W t - D.g W 1 :=
      (mul_le_mul_of_nonneg_left (tangent_mono h.coeff h.endpoints.tangent_W.1)
        h.positive.le).trans h.endpoints.tangent_W.2
    have hm := h.displacement
    unfold mass at hm
    linarith only [ha,hm,h.ordered]
  · obtain ⟨h₁,h₂⟩ := h.double_chords r.cycle ht he
    apply Double.lower_bound D.α_pos D.α_lt h.t_gt h.endpoints.U_le.le hJ hJ' rfl h.p_pos
      hr r.cycle.P_lt ((sq_pos_of_pos D.α_pos).trans_le h.cycle_coeff) _ h₁ h₂
    rw [A,sub_sub_cancel]
    exact h.hc_estimate

/-- If the increasing word meets first its last part must be positive. -/
theorem increasing_tail (hc : D.CyclesThrough m) (r : D.Pieces W B N j t) :
    orientation (turns N j) = 1 := by
  rcases orientation_cases (turns N j) with hp|hn
  · exact hp
  obtain ⟨he,hs,ht,hp,_,hw⟩ := h.negative_alternative r hn
  subst B
  exact (h.no_double hc r hs ht hp hw).elim

end RealPowers.LastWindow
