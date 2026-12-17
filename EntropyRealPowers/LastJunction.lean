import EntropyRealPowers.LastOrder

/-!
# The meeting cannot be above the partner

The tangent to the last turns is taken at the endpoint one towards
the opposite sign of the partner. It estimates the coefficient at one.
A second tangent, at the meeting itself, bounds the distance from the
junction to that meeting. These are the two inputs to the calculation
in `LastPartnerStep`.
-/

noncomputable section

namespace RealPowers

open Real Set Model Last

variable {D : Model} {W C B N E : Word} {m j : ℕ} {v t y : ℝ}

namespace Last

/-- At a positive value of H, the tangent based at the right endpoint
gives the ordinary concavity estimate, with either orientation. -/
theorem endpoint_chord (hd : D.Domain E t) (hy : D.Domain E y) (he : E ≠ [])
    (hyt : y < t) (hh : 0 < D.Hval E t) :
    (t - y) * |D.Pval E t| ≤ |D.g E y - D.g E t| := by
  have ht := hd.tangent hy
  rw [hd.H_eq he] at hh
  have hk := pos_of_mul_pos_right hh (hd.pos he).le
  have hle : tangentFactor (D.g E) t y ≤ 1 := by
    rw [tangentFactor,halfN,hd.N_eq]
    exact sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hyt.le)
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr D.δ_pos.le)
        hk.le) two_pos.le))
  have hc := ht.chord_lower
  rw [hd.deriv_g,abs_sub_comm,abs_of_pos (sub_pos.mpr hyt),mul_comm] at hc
  exact (le_div_self (mul_nonneg (sub_nonneg.mpr hyt.le) (abs_nonneg _)) ht.pos hle).trans hc

/-- The ordinary chain rule written for the coefficient. -/
theorem A_append (hd : D.Domain (B ++ E) y) (hb : B ≠ []) (he : E ≠ []) :
    A D (B ++ E) y =
      A D E y - y * D.Pval E y / D.g E y * (1 - A D B (D.g E y)) := by
  rw [A,A,A,hd.H_append hb he]
  ring

end Last

namespace LastCase

variable (h : LastCase D m C W B N v t j)
include h

theorem tail_at_one : D.Domain (turns N j) 1 := by
  have hd := h.comp.domain
  rw [h.pieces.word,D.domain_append] at hd
  exact hd.1

theorem tail_chord (hy : D.g (turns N j) 1 < t) :
    (t-1) * D.Pval (turns N j) t ≤ t - D.g (turns N j) 1 := by
  have hd := h.pieces.cycle.turns_segment j
  have hh := endpoint_chord hd.domain h.tail_at_one h.pieces.tail_nonempty h.t_gt h.tail_H
  rwa [hd.start,abs_of_pos h.tail_P,abs_of_neg (sub_neg.mpr hy),neg_sub] at hh

theorem tail_product :
    D.Pval W 1 = D.Pval B (D.g (turns N j) 1) * D.Pval (turns N j) 1 := by
  have hd := h.comp.domain
  rw [h.pieces.word] at hd ⊢
  exact hd.P_append

theorem tail_coeff :
    A D W 1 = A D (turns N j) 1 - D.Pval (turns N j) 1 / D.g (turns N j) 1 *
      (1 - A D B (D.g (turns N j) 1)) := by
  have hd := h.comp.domain
  rw [h.pieces.word] at hd ⊢
  rw [A_append hd h.pieces.nonempty h.pieces.tail_nonempty,one_mul]

theorem room_pos : 0 < exp 1 * t - D.g W t :=
  (mul_pos h.t_pos (h.landing.P_pos h.t_pos le_rfl)).trans_le h.scaled_prefix

/-- Separation of the minima supplies the opposite endpoint needed
by the tangent. The estimate on the scaled prefix converts the
derivative of the junction to the derivative of the whole word. -/
theorem lower_coefficient (hb : D.partner C 1 < t) :
    D.partner C 1 < D.g (turns N j) 1 ∧ D.g (turns N j) 1 < t ∧
      D.α ^ 2 * log t / 6 +
        2 * (D.Pval W 1 / (exp 1 * t - D.g W t)) /
          log (D.g (turns N j) 1 / D.partner C 1) ≤ A D W 1 := by
  have hn := h.negativeCycle
  obtain ⟨M,_,hc,_⟩ := hn.partner_cycle
  obtain ⟨hs,hd,hl,hr,ht⟩ := separation_at h.pieces.cycle h.pieces.copies h.positive_tail
    hc hn.lt_partner hb
  have hy := hl.trans_lt hr
  have hp := hn.partner_pos.trans hy
  have hw := h.pieces.tail_nonempty
  have he := hd.orientation_pos.mpr h.positive_tail
  have hx := Before.partner_chord D.α_pos hn.partner_pos
    ((hd.signed_one hw).tangent hs) hl (hr.le.trans_eq (D.G_one hw).symm)
  rw [speed_one hd hw,abs_of_pos he,coefficient_one hd hw,D.G_one hw] at hx
  refine ⟨hy,ht,?_⟩
  exact Before.coefficient_lower D.α_pos D.α_lt.le h.U_pos h.endpoints.U_le.le
    h.endpoints.U_p hn.partner_pos h.log_beta hy he h.room_pos h.tail_product
    ((h.landing.scaled hp ht.le).trans h.scaled_prefix) hx
    (sub_le_self _ ((sq_nonneg _).trans (h.landing.coeff_lower hp ht.le))) h.tail_coeff

theorem partner_eq : D.partner C 1 = t := by
  apply h.partner_le.eq_or_lt.resolve_right
  intro hb
  obtain ⟨hy,ht,ha⟩ := h.lower_coefficient hb
  have hp := h.negativeCycle.partner_pos.trans hy
  have ht' := exp_log h.t_pos
  have h₁ := Before.junction_lower h.U_pos hp h.tail_P h.room_pos
    (by rw [ht']; exact h.tail_chord ht)
    (B := D.Pval B t) (L := D.Pval W 1)
    (by rw [ht']; exact h.tail_scale) (by rw [ht']; exact h.scaled_prefix)
  have he : M' (log t) = exp 1 * t := by rw [M',exp_add,ht']
  have hs : tau D C W * |D.Pval C 1| * D.Pval W 1 = 1 - D.g W 1 := by
    rw [← h.displacement]
    unfold mass
    ring
  let a : Before.Values :=
    ⟨D.α,log t,|D.Pval C 1|,D.Pval W 1,tau D C W,D.partner C 1,
      D.g (turns N j) 1,D.g W t,A D W 1⟩
  have hE : a.E = exp 1 * t - D.g W t := by
    change M' (log t) - D.g W t = _
    rw [he]
  apply Before.Separation.impossible (v := a)
  refine ⟨D.α_pos,h.U_pos,h.endpoints.U_le.le,h.p_pos,h.positive,?_,h.tau_lt.le,
    h.negativeCycle.partner_pos,h.log_beta,hy,?_,h.endpoints.tangent_W.1,?_,?_,?_,?_⟩
  · rw [hE]
    exact h.room_pos
  · rw [Before.Values.R,hE]
    exact h₁
  · rw [Before.Values.R,hE]
    exact ha
  · dsimp [a]
    rw [hs]
    linarith only [h.endpoints.area_C,h.endpoints.tangent_W.2,h.ordered]
  · dsimp [a]
    rw [hs]
    linarith only [h.endpoints.area_W]
  · dsimp [a]
    rw [hs,sub_sub_cancel]
    exact h.start_upper

end LastCase

end RealPowers
