import EntropyRealPowers.LastLandingScale
import EntropyRealPowers.PrefixTangent
import EntropyRealPowers.Space
import EntropyRealPowers.SignStep

/-!
# Room at the next negative cycle

A positive landing at a negative cycle has a second realization just
to the right of the minimum. This lets us apply the comparison theorem
at the new scale. We use the tangent only as far as the first point
of the opposite branch. Both inequalities obtained there will be used
in identifying the preceding word.
-/

noncomputable section

namespace RealPowers.Last

open Real Set Model Filter Topology

variable {D : Model} {W N : Word} {m : ℕ} {t v : ℝ}

/-- The first growth estimate and the comparison remove the denominator
from the tangent estimate for the prefix. -/
theorem first_ratio {α p H T z : ℝ} (ha' : α < 1) (hp : 0 < p)
    (hH : p*T ≤ H) (hR : 0 < 1-(1-α)*H) (hz : 1 < z)
    (hg : 1+2*α*p/(1-(1-α)*H+(1-α)*p) ≤ z) :
    2*p*(α/(z-1)+(1-α)/2*(T-1)) ≤ 1 := by
  have hd := sub_pos.mpr ha'
  have hg' : 2*α*p/(1-(1-α)*H+(1-α)*p) ≤ z-1 := by linarith only [hg]
  rw [div_le_iff₀ (by positivity)] at hg'
  have hf : 2*p*(α/(z-1)) ≤ 1-(1-α)*H+(1-α)*p := by
    rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr hz)]
    linarith only [hg']
  rw [mul_add]
  linarith only [hf,mul_le_mul_of_nonneg_left hH hd.le]

/-- Strict inequalities at the landing are the reason for introducing
a second realization in the comparison theorem. -/
theorem next_comparison (a : Landing.Positive D m W) (c : D.NegativeCycle N 1)
    (hc : D.CyclesThrough m) (hl : N.length ≤ m) :
    ∃ v, D.Comparison m N W v := by
  have hn := (D.g_continuous W).continuousAt (x := 1)
  have hs : ∀ᶠ y in 𝓝 1, D.Domain W y ∧ 0 < D.g W y ∧ D.g W y < 1 ∧
      D.High (D.g W y) W.length 1 := by
    exact a.landing.domain.eventually.and ((hn.tendsto.eventually_const_lt a.pos).and
      ((hn.tendsto.eventually_lt_const a.landing.lt).and
        ((D.high_open (D.g_continuous W) W.length 1).mem_nhds a.landing.high)))
  have hi : ∀ᶠ y in 𝓝[>] (1 : ℝ), y ∈ Ioo 1 (D.G N (-1)) := Ioo_mem_nhdsGT c.Z_gt
  obtain ⟨v,hv,hd,hp,hl',hh⟩ := (hi.and (hs.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨v,c.toCycle,c.negative,hc _ _ hl c.toCycle c.negative,hl,a.length,
    a.landing.domain,a.landing.lt,a.landing.high,hd,hv.1,hv.2,hp.le,hl',hh⟩

/-- A positive landing moves by at least twice the product of the
inverse derivatives when the terminal value goes to the first point
of the opposite branch. -/
theorem first_room (h : D.Comparison m N W v) (hw : W ≠ []) (ho : orientation W = 1)
    (he : |D.Pval N 1| * D.Hval W 1 ≤ D.Hval N 1) :
    D.Domain W (D.G N (-1)) ∧
    2 * |D.Pval N 1| * D.Pval W 1 ≤ D.g W (D.G N (-1)) - D.g W 1 ∧
    2 * |D.Pval N 1|^2 ≤ 1 - D.g W (D.G N (-1)) := by
  have c := h.negCycle
  have hz := c.Z_gt
  have hd := (D.signedDomain_root hw c.partner_pos).mp (h.signed_A ho)
  have hr := h.domain.interval hd (show D.G N (-1) ∈ uIcc 1 (D.partner N 1) by
    rw [uIcc_of_le c.lt_partner.le]
    exact ⟨hz.le,c.Z_lt.le⟩)
  refine ⟨hr,?_,?_⟩
  · have h₁ := one_lt_rpow hz D.α_pos
    have hp := c.p_pos
    have hn := c.first_displacement
    have hg := (hn.first_grow D.α_pos D.α_lt hp).trans hn.grow
    have hf := first_ratio D.α_lt hp he (hn.R_pos D.α_pos) h₁ hg
    have ht := h.domain.prefix_chord hw (h.domain.orientation_pos.mpr ho) (hr.signed hw) h₁
    rw [D.G_root hw] at ht
    have h₀ := sub_pos.mpr (D.g_strictMono ho h.domain hr hz)
    have hh := mul_le_mul_of_nonneg_left ht (mul_pos (by norm_num : (0:ℝ)<2) hp).le
    change 2*|D.Pval N 1| * (D.α / _ + D.δ / 2 * _) ≤ 1 at hf
    linarith only [hh,mul_le_mul_of_nonneg_left hf h₀.le]
  · have hl := D.g_strictMono ho hr hd c.Z_lt
    rw [← D.G_root hw (D.partner N 1)] at hl
    have hg := c.first_displacement.gap D.α_pos D.α_lt c.p_pos c.P_lt h.H_pos
    exact hg.1.trans (h.gap.trans (sub_le_sub_left (hl.le.trans (h.G_le ho)) _))

/-- At the original scale, the lower bound for the first displacement
and the distance to the new minimum both acquire the factor `t`. -/
theorem next_room (a : LandingAt D m W t) (c : D.NegativeCycle N t)
    (hc : D.CyclesThrough m) (hl : N.length ≤ m) (he : AllComparisons) :
    D.Domain W (D.g (flipLast N) t) ∧
    2 * |D.Pval N t| * (t * D.Pval W t) ≤ D.g W (D.g (flipLast N) t) - D.g W t ∧
    2 * t * |D.Pval N t|^2 ≤ t - D.g W (D.g (flipLast N) t) := by
  let E := D.rescale t c.pos
  have cn : E.NegativeCycle N 1 :=
    ⟨c.normalize,by rw [c.normalize_P]; exact c.negative⟩
  obtain ⟨v,hv⟩ := next_comparison a.unit cn (hc.rescale t c.pos) hl
  have hcomp := (he E m a.unit.sign N W v hv).2
  obtain ⟨hd,h₁,h₂⟩ := first_room hv a.word.nonempty a.orient hcomp
  have hz : t * E.G N (-1) = D.g (flipLast N) t := by
    have hf := (cn.domain_pair one_pos cn.lt_partner.le).2
    have hh := hf.rescale_g
    rw [← E.G_neg_root cn.nonempty,one_rpow,mul_one] at hh
    exact hh
  have h₁' := mul_le_mul_of_nonneg_left h₁ c.pos.le
  have h₂' := mul_le_mul_of_nonneg_left h₂ c.pos.le
  rw [mul_sub,hd.rescale_g,hz,hv.domain.rescale_g,mul_one,c.normalize_P,a.P_one] at h₁'
  rw [mul_sub,hd.rescale_g,hz,mul_one,c.normalize_P] at h₂'
  rw [rescale_domain,hz] at hd
  exact ⟨hd,by linarith only [h₁'],by linarith only [h₂']⟩

end RealPowers.Last
