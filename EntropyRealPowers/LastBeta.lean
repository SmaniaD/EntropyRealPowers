import EntropyRealPowers.LastPair
import EntropyRealPowers.LastPartnerBounds

/-!
# Distance to the partner

The signed tangent joins the point one with the opposite preimage
of the partner. Writing the resulting inequality in terms of
`r = (β - 1)/(β + 1)` first bounds `r` below. We retain the correction
to the cycle estimate when `p > 1/2` to prove `2p ≤ log β`.
-/

noncomputable section

namespace RealPowers

open Real Set Model

namespace Last

variable {α p β r H : ℝ} {G : ℝ → ℝ}

theorem tanh_scale (hα : 0 < α) (hα' : α < 1) {x : ℝ} (hx : 0 ≤ x) :
    α * tanh x ≤ tanh (α * x) := by
  have hc := tanh_concave.2 (mem_Ici.mpr hx) (mem_Ici.mpr (le_refl (0 : ℝ))) hα.le
    (sub_nonneg.mpr hα'.le) (by ring)
  simpa using hc

/-- A cubic upper bound on the small interval required for the
estimate of the distance. -/
theorem tanh_cubic (hp : 0 < p) (hp' : p ≤ 3/5) : tanh p ≤ p - p ^ 3 / 4 := by
  let d := 1 + p ^ 2 / 3 - p ^ 4 / 45
  have hs : p ^ 2 ≤ 9/25 := by
    linarith only [pow_le_pow_left₀ hp.le hp' 2]
  have hd : 0 < d := by
    unfold d
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg p),sq_nonneg p]
  have h₁ : d * tanh p ≤ p := by
    rw [tanh_eq_sinh_div_cosh,← mul_div_assoc,div_le_iff₀ (cosh_pos p)]
    exact coth_lower_mul hp.le
  apply le_of_mul_le_mul_left _ hd
  apply h₁.trans
  unfold d
  linarith only [mul_le_mul_of_nonneg_right hs (pow_pos hp 3).le,
    pow_pos hp 3,pow_pos hp 7]

/-- The signed tangent yields an inequality with no denominators
in the derivative, order or curvature. -/
theorem partner_tangent (hα : 0 < α) (hα' : α < 1) (hβ : 1 < β)
    (ht : TangentBounds G 1 (-(β ^ α))) (hg : G 1 = 1) (hf : G (-(β ^ α)) = β)
    (hp : speed α G 1 = p) (hc : coefficient α G 1 = 1 - H) :
    p * (1 - (β-1)/(β+1)) ≤ (β-1)/(β+1) * (1 - H - α ^ 2 * ((β-1)/(β+1))) := by
  have hb := zero_lt_one.trans hβ
  have hr := rpow_pos_of_pos hb α
  have hh := ht.chord_lower
  rw [hf,hg,abs_of_pos (sub_pos.mpr hβ),
    abs_of_neg (by linarith only [hr] : -(β ^ α) - 1 < 0),div_le_iff₀ ht.pos] at hh
  have he : tanh (α * (log β / 2)) = (β ^ α - 1) / (β ^ α + 1) := by
    rw [← tanh_half_log hr, Real.log_rpow hb]
    congr 1
    ring
  have h₁ : 2 * p ≤ (β - 1) * (1 - H - α * tanh (α * (log β / 2))) := by
    rw [← hp, ← hc, he, speed, coefficient]
    unfold tangentFactor at hh
    field_simp
    linarith only [hh]
  have h₂ := tanh_scale hα hα' (div_nonneg (log_pos hβ).le two_pos.le)
  rw [tanh_half_log hb] at h₂
  have h₃ : 2 * p ≤ (β - 1) * (1 - H - α ^ 2 * ((β-1)/(β+1))) := by
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (mul_pos (sub_pos.mpr hβ) hα).le]
  rw [show 1 - (β-1)/(β+1) = 2/(β+1) by field_simp; ring,← mul_div_assoc,
    div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  rwa [mul_comm p 2]

theorem ratio_lower (hα : 0 < α) (hα' : α < 1) (hr : 0 < r) (hr' : r < 1)
    (hH : (1 - α ^ 2) * min p (1/2) ≤ H)
    (ht : p * (1 - r) ≤ r * (1 - H - α ^ 2 * r)) : min p (1/2) ≤ r := by
  have h₁ : 0 < 1 - α ^ 2 * r := by
    have hs := pow_lt_one₀ hα.le hα' (by decide : 2 ≠ 0)
    exact sub_pos.mpr ((mul_lt_of_lt_one_left hr hs).trans hr')
  apply le_of_mul_le_mul_right _ h₁
  linarith only [ht,mul_le_mul_of_nonneg_left hH hr.le,
    mul_le_mul_of_nonneg_right (min_le_left p (1/2)) (sub_nonneg.mpr hr'.le)]

theorem ratio_log (hα : 0 < α) (hα' : α < 1) (hp : 0 < p) (hp' : p < 4/7)
    (hb : 0 < β) (hr : 0 < r) (he : r = (β-1)/(β+1))
    (hl : min p (1/2) ≤ r) (hH : 1 - α ^ 2 - 1/18 ≤ H / p)
    (ht : p * (1 - r) ≤ r * (1 - H - α ^ 2 * r)) : 2 * p ≤ log β := by
  have hlog := tanh_half_log hb
  rw [← he] at hlog
  have hb' : 1 < β := by
    rw [he] at hr
    exact sub_pos.mp ((div_pos_iff_of_pos_right (by positivity : 0 < β + 1)).mp hr)
  rcases le_or_gt p (1/2) with hs|hs
  · rw [min_eq_left hs] at hl
    linarith only [hl,hlog,tanh_le (div_nonneg (log_pos hb').le two_pos.le)]
  by_contra! hu
  have h₁ : r ≤ p - p ^ 3 / 4 := by
    rw [← hlog]
    exact (Before.tanh_mono (show log β / 2 ≤ p by linarith only [hu])).trans
      (tanh_cubic hp (by linarith only [hp']))
  have hr' : r < 0.55 := by
    linarith only [h₁,hp',pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hs.le 3]
  have h₂ : 0.45 < 1 - α ^ 2 * r := by
    have hs' := pow_lt_one₀ hα.le hα' (by decide : 2 ≠ 0)
    linarith only [mul_lt_of_lt_one_left hr hs',hr']
  have h₃ : (p - r) * (1 - α ^ 2 * r) ≤ p * r / 18 := by
    linarith only [ht,mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hH) hr.le]
  have h₄ : r < p := by linarith only [h₁,pow_pos hp 3]
  linarith only [h₁,h₃,mul_lt_mul_of_pos_left h₂ (sub_pos.mpr h₄),
    mul_lt_mul_of_pos_right hs (sq_pos_of_pos hp),
    mul_lt_mul_of_pos_left h₄ hp,sq_pos_of_pos hp]

end Last

namespace Model.NegativeCycle

open Last

variable {D : Model} {C : Word} (hn : D.NegativeCycle C 1)
include hn

theorem ratio_tangent :
    |D.Pval C 1| * (1 - (D.partner C 1 - 1)/(D.partner C 1 + 1)) ≤
      (D.partner C 1 - 1)/(D.partner C 1 + 1) *
        (1 - D.δ * D.Hval C 1 - D.α ^ 2 * ((D.partner C 1 - 1)/(D.partner C 1 + 1))) := by
  apply partner_tangent D.α_pos D.α_lt hn.lt_partner
    ((hn.domain.signed_one hn.nonempty).tangent hn.signed_opposite)
    ((D.G_one hn.nonempty).trans hn.start) hn.partner_left (speed_one hn.domain hn.nonempty)
  exact coefficient_one hn.domain hn.nonempty

theorem ratio_ge (hH : (1 + D.α) * min |D.Pval C 1| (1/2) ≤ D.Hval C 1) :
    min |D.Pval C 1| (1/2) ≤ (D.partner C 1 - 1)/(D.partner C 1 + 1) := by
  have hb := hn.partner_pos
  apply ratio_lower D.α_pos D.α_lt (div_pos (sub_pos.mpr hn.lt_partner) (by positivity))
    ((div_lt_one (by positivity)).mpr (by linarith)) _ hn.ratio_tangent
  have he := mul_le_mul_of_nonneg_left hH D.δ_pos.le
  rwa [← mul_assoc, show D.δ * (1 + D.α) = 1 - D.α ^ 2 by
    rw [show D.δ = 1 - D.α from rfl]; ring] at he

/-- This version needs only the lower bound at the cycle minimum.
It can also be applied to a cycle at a later meeting after rescaling. -/
theorem partner_lower (hH : (1 + D.α) * min |D.Pval C 1| (1/2) ≤ D.Hval C 1) :
    (1 + min |D.Pval C 1| (1/2)) / (1 - min |D.Pval C 1| (1/2)) ≤ D.partner C 1 := by
  have hb := hn.partner_pos
  have hr := (le_div_iff₀ (by positivity : 0 < D.partner C 1 + 1)).mp (hn.ratio_ge hH)
  have hp : min |D.Pval C 1| (1/2) < 1 :=
    (min_le_right _ _).trans_lt (by norm_num)
  rw [div_le_iff₀ (sub_pos.mpr hp)]
  linarith only [hr]

end Model.NegativeCycle

namespace LastPair

open Last

variable {D : Model} {C W : Word} {m : ℕ} {v : ℝ} (h : LastPair D m C W v)
include h

theorem beta :
    (1 + min |D.Pval C 1| (1/2)) / (1 - min |D.Pval C 1| (1/2)) ≤ D.partner C 1 :=
  h.negativeCycle.partner_lower h.lower_H

theorem log_beta : 2 * |D.Pval C 1| ≤ log (D.partner C 1) := by
  have hn := h.negativeCycle
  have hb := hn.partner_pos
  exact ratio_log D.α_pos D.α_lt h.p_pos h.p_lt hb
    (div_pos (sub_pos.mpr hn.lt_partner) (by positivity)) rfl
    (hn.ratio_ge h.lower_H) h.hc_estimate hn.ratio_tangent

end LastPair

end RealPowers
