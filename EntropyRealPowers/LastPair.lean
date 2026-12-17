import EntropyRealPowers.LastJet
import EntropyRealPowers.Partner
import EntropyRealPowers.SignStep

/-!
# The two words at the last minimum

The quantities below are measured in the unit of the negative cycle
`C`. We use `W` for the increasing word denoted by `A` in the paper,
reserving the letter `A` in the namespace `Last` for the coefficient
`1 - δ H`.

`LastPair` collects the data before comparing the two meetings. In
particular, no common interval or choice of the earlier meeting is
part of this definition. `LastCase` adds precisely the positive
suffix and the common endpoint obtained in Proposition 18.7.
-/

noncomputable section

namespace RealPowers

open Real Set Model

namespace Last

/-- The product of the absolute inverse derivatives at one. -/
def mass (D : Model) (C W : Word) := |D.Pval C 1| * D.Pval W 1

/-- The quotient at the last minimum of the chain. -/
def tau (D : Model) (C W : Word) := (1 - D.g W 1) / mass D C W

end Last

/-- Input from the chain, the comparison and the exceptional first
step. The two estimates for the displacement are alternatives. -/
structure LastPair (D : Model) (m : ℕ) (C W : Word) (v : ℝ) : Prop where
  comp : D.Comparison m C W v
  sign : D.SignThrough m
  positive : 0 < D.Pval W 1
  zero : D.G W 0 < 0
  other_pos : 0 < D.g W v
  H_upper : D.Hval W 1 ≤ 1 + D.α
  p_small : |D.Pval C 1| < max (13 / 23) (D.threshold / (1 + D.α))
  chain : Last.tau D C W ≤ Last.ceiling (D.α ^ 2)
  start : 1 - D.g W 1 ≤ 1 ∨
    1 - D.g W 1 ≤ (if D.α ^ 2 ≤ 9 / 16 then 0.931 else 1) +
      Last.κ (D.α ^ 2) * Last.mass D C W
  tau_ge : 2 ≤ Last.tau D C W

/-- The alternative after excluding the other possible orders and
signs of the first meetings. Here `B` is the prefix and `N` is the
cycle at the new minimum `t`. -/
structure LastCase (D : Model) (m : ℕ) (C W B N : Word) (v t : ℝ) (j : ℕ) : Prop
    extends LastPair D m C W v where
  pieces : D.Pieces W B N j t
  positive_tail : orientation (turns N j) = 1
  pos : 0 < D.g W t
  common : D.Domain C t
  ordered : D.g W t ≤ D.g C t
  partner_le : D.partner C 1 ≤ t

namespace LastPair

open Last

variable {D : Model} {m : ℕ} {C W : Word} {v : ℝ} (h : LastPair D m C W v)
include h

theorem negativeCycle : D.NegativeCycle C 1 := ⟨h.comp.cycle,h.comp.negative⟩

theorem orient : orientation W = 1 := h.comp.domain.orientation_pos.mp h.positive

theorem nonempty : W ≠ [] := by
  have ht := h.comp.start
  rintro rfl
  exact lt_irrefl _ ht

theorem p_pos : 0 < |D.Pval C 1| := abs_pos.mpr h.comp.cycle.P_ne

theorem mass_pos : 0 < mass D C W := mul_pos h.p_pos h.positive

theorem tau_pos : 0 < tau D C W := div_pos (sub_pos.mpr h.comp.start) h.mass_pos

theorem tau_lt : tau D C W < 5.48 := h.chain.trans_lt (ceiling_upper (sq_nonneg _))

theorem displacement : mass D C W * tau D C W = 1 - D.g W 1 :=
  mul_div_cancel₀ _ h.mass_pos.ne'

theorem coeff : D.α ^ 2 ≤ A D W 1 := by
  have hδ : D.δ = 1 - D.α := rfl
  unfold A
  linarith only [mul_le_mul_of_nonneg_left h.H_upper D.δ_pos.le,
    congrArg (fun x => x * (1 + D.α)) hδ]

omit h in
theorem threshold (D : Model) : D.threshold / (1 + D.α) = max (1 / 2) (36 / (63 + 16 * D.α ^ 2)) := by
  have hp := D.α_pos
  rw [Model.threshold,← max_div_div_right (by positivity : 0 ≤ 1 + D.α)]
  congr 1 <;> field_simp

theorem p_lt : |D.Pval C 1| < 4 / 7 := by
  apply h.p_small.trans_le
  rw [threshold D]
  refine max_le (by norm_num) (max_le (by norm_num) ?_)
  rw [div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg D.α]

theorem cycle_opp_H : 0 < D.Hval (flipLast C) (D.partner C 1) := by
  have hn := h.negativeCycle
  refine hn.partner_segment.H_pos_of_minimum (flipLast_ne_nil.mpr hn.nonempty)
    (fun i _ _ => hn.partner_minimum i) h.sign ?_
  rw [flipLast_length]
  exact h.comp.cycle_length

theorem cycle_opp_H_at {y : ℝ} (hy : 0 < y) (hy' : y ≤ D.partner C 1) :
    0 < D.Hval (flipLast C) y := by
  rcases hy'.eq_or_lt with he|hlt
  · rw [he]
    exact h.cycle_opp_H
  have hn := h.negativeCycle
  have hw := flipLast_ne_nil.mpr hn.nonempty
  have hd := (hn.domain_pair hy hlt.le).2
  have hh := h.cycle_opp_H
  rw [hn.partner_segment.domain.H_eq hw] at hh
  rw [hd.H_eq hw]
  exact mul_pos hy ((pos_of_mul_pos_right hh hn.partner_pos.le).trans
    (hd.Kval_strictAnti hn.partner_segment.domain hw hlt))

/-- The opposite branch has positive H at one since it fixes the
larger minimum. Transfer along the signed inverse as at a landing. -/
theorem cycle_coeff : D.α ^ 2 ≤ A D C 1 := by
  have hn := h.negativeCycle
  have hd := (hn.domain_pair one_pos hn.lt_partner.le).2
  have hs : D.SignedDomain C (-1) := by
    simpa using (D.signedDomain_neg_root hn.nonempty one_pos).mpr hd
  rw [← coefficient_one hn.domain hn.nonempty]
  apply Landing.base_transfer D.α_pos D.α_lt one_pos le_rfl
    (hs.tangent (hn.domain.signed_one hn.nonempty))
  rw [coefficient_neg_one hd hn.nonempty,A]
  exact sub_le_self _ (mul_pos D.δ_pos (h.cycle_opp_H_at one_pos hn.lt_partner.le)).le

theorem displacement_le : 1 - D.g W 1 ≤ 1 + 7/6 * mass D C W := by
  have hm := h.mass_pos
  have hk := mul_le_mul_of_nonneg_right (κ_le (sq_nonneg D.α)) hm.le
  rcases h.start with hs|hs
  · exact hs.trans (le_add_of_nonneg_right (by positivity))
  · exact hs.trans (add_le_add (by split <;> norm_num) hk)

/-- The dynamical product bound of (18.3). After clearing the
denominator the estimate follows from a quadratic on `[2,T]`. -/
theorem product_le : (1 - D.g W 1) * tau D C W ≤ 6.5 := by
  have ht := h.tau_pos
  have he := h.displacement
  rcases h.start with hs|hs
  · linarith only [mul_le_mul_of_nonneg_right hs ht.le,h.tau_lt]
  by_cases hw : D.α ^ 2 ≤ 9 / 16
  · rw [ite_eq_left hw] at hs
    have hk := κ_le (sq_nonneg D.α)
    have hd : 0 < tau D C W - κ (D.α ^ 2) := by linarith only [h.tau_ge,hk]
    have h₁ : (1 - D.g W 1) * (tau D C W - κ (D.α ^ 2)) ≤ 0.931 * tau D C W := by
      linarith only [mul_le_mul_of_nonneg_right hs ht.le,
        congrArg (fun x => κ (D.α ^ 2) * x) he]
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_right h₁ ht.le,hk,h.tau_ge,h.tau_lt,
      mul_nonneg (sub_nonneg.mpr h.tau_ge) (sub_nonneg.mpr h.tau_lt.le)]
  · simp only [κ,ite_eq_right hw,one_mul] at hs
    have hb := h.chain.trans_lt (ceiling_high (lt_of_not_ge hw))
    have hd : 0 < tau D C W - 1 := by linarith only [h.tau_ge]
    have h₁ : (1 - D.g W 1) * (tau D C W - 1) ≤ tau D C W := by
      linarith only [mul_le_mul_of_nonneg_right hs ht.le,he]
    apply le_of_mul_le_mul_right _ hd
    linarith only [mul_le_mul_of_nonneg_right h₁ ht.le,h.tau_ge,hb,
      mul_nonneg (sub_nonneg.mpr h.tau_ge) (sub_nonneg.mpr hb.le)]

theorem lower_H : (1 + D.α) * min |D.Pval C 1| (1/2) ≤ D.Hval C 1 := by
  apply le_trans _ h.comp.bound
  have hp := add_pos zero_lt_one D.α_pos
  refine le_min ?_ (mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le)
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le).trans
    (by rw [mul_one_div]; exact le_max_left _ _)

/-- This is the estimate (18.8) at the cycle minimum. The quadratic
in the last case has positive minimum, as is seen by completing
the square at `w = 1/2`. -/
theorem hc_estimate : 1 - D.α ^ 2 - 1/18 ≤ D.δ * D.Hval C 1 / |D.Pval C 1| := by
  rw [le_div_iff₀ h.p_pos]
  have ha := D.α_pos
  have hd : D.δ * (1 + D.α) = 1 - D.α ^ 2 := by
    rw [show D.δ = 1 - D.α from rfl]
    ring
  rcases le_or_gt ((1 + D.α) * |D.Pval C 1|) D.threshold with hl|hl
  · have hH := h.comp.bound
    unfold Model.CycleBound at hH
    rw [min_eq_right hl] at hH
    have h₁ := mul_le_mul_of_nonneg_left hH D.δ_pos.le
    rw [← mul_assoc,hd] at h₁
    linarith only [h₁,h.p_pos]
  have hH := h.comp.bound
  unfold Model.CycleBound at hH
  rw [min_eq_left hl.le] at hH
  have h₁ : D.threshold / (1 + D.α) < |D.Pval C 1| := by
    rw [div_lt_iff₀ (by positivity)]
    exact hl.trans_eq (mul_comm _ _)
  have hp := (lt_max_iff.mp h.p_small).resolve_right h₁.not_gt
  have h₂ := mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans hH) D.δ_pos.le
  rw [← mul_div_assoc,show D.δ * (36 * (1 + D.α)) = 36 * (1-D.α^2) by
    rw [← hd]; ring] at h₂
  apply le_trans _ h₂
  by_cases hpos : 0 ≤ 1 - D.α ^ 2 - 1/18
  · apply (mul_le_mul_of_nonneg_left hp.le hpos).trans
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (D.α ^ 2 - 1/2), sq_nonneg D.α]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) h.p_pos.le).trans
      (div_nonneg (mul_nonneg (by norm_num) (hd ▸ (mul_pos D.δ_pos (add_pos one_pos ha)).le))
        (by positivity))

end LastPair

end RealPowers
