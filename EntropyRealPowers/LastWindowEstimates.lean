import EntropyRealPowers.LastConvex
import EntropyRealPowers.LastLandingScale
import EntropyRealPowers.LastIntegral
import EntropyRealPowers.LastDistinct
import EntropyRealPowers.LastSeparation

/-!
# Estimates in the original coordinates

We collect the pointwise conclusions of Lemmas 17.1, 18.1 and 19.3.
These statements keep the endpoints, including the continuous
extension at a zero minimum, and use the units in which the two
words are compared.
-/

noncomputable section

namespace RealPowers

open Real Model Set Last Filter Topology

variable {D : Model} {W C : Word} {m j : ℕ} {v t y β : ℝ}

namespace Last

/-- Lemma 17.1. The signed inverse is regular throughout the closed
interval, and all three ordinary estimates hold up to the endpoint. -/
theorem LandingAt.estimates (h : LandingAt D m W t) :
    (∀ u, |u| ≤ t^D.α → D.SignedDomain W u) ∧
    (∀ y ∈ Ioc 0 t, D.Hval W y ≤ 1 + D.α ∧ y * D.Pval W y ≤ t * D.Pval W t) ∧
    0 ≤ D.Hval (flipLast W) t := by
  obtain ⟨C,hC⟩ := h.target
  exact ⟨fun _ hu => landing_signed h.word hC hu,
    fun _ hy => ⟨h.H_upper hy.1 hy.2,h.scaled hy.1 hy.2⟩,h.opposite_nonneg⟩

/-- At the critical value the last step need not be regular. The
change of unit there follows from the formula at positive points. -/
theorem rescale_zero (ht : 0 < t) (hw : W ≠ [])
    (hd : ∀ y ∈ Ioo 0 1, (D.rescale t ht).Domain W y) :
    t * (D.rescale t ht).G W 0 = D.G W 0 := by
  let E := D.rescale t ht
  have h₁ := (((E.g_continuous W).continuousAt (x := 0)).tendsto.const_mul t).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hc : Continuous (fun y => D.g W (t * y)) :=
    (D.g_continuous W).comp (continuous_const.mul continuous_id')
  have h₂ := (hc.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have he := tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
    exact (hd y hy).rescale_g)
  have hr := E.G_root hw 0
  have hr' := D.G_root hw 0
  rw [zero_rpow E.α_pos.ne'] at hr
  rw [zero_rpow D.α_pos.ne'] at hr'
  rw [hr,hr']
  simpa only [mul_zero] using he

/-- Lemma 19.3 with arbitrary terminal value and unit. We need only
that the smaller point is a minimum of its forward orbit. -/
theorem separation_scaled (hc : D.Cycle C t) (hj : 0 < j)
    (ho : orientation (turns C j) = 1) (hb : 0 ≤ β) (hb' : β < t)
    (hm : ∀ i, β ≤ D.f^[i] β) (hy : 0 < y) (hy' : y < t) :
    β ≤ D.G (turns C j) (-(β ^ D.α)) ∧
      D.G (turns C j) (-(β ^ D.α)) < D.G (turns C j) (y ^ D.α) ∧
      D.G (turns C j) (y ^ D.α) < t := by
  have ht := hc.pos
  let E := D.rescale t ht
  have hv : ∀ i, β/t ≤ E.f^[i] (β/t) := by
    intro i
    apply le_of_mul_le_mul_left _ ht
    rw [D.rescale_iterate,mul_div_cancel₀ _ ht.ne']
    exact hm i
  have hβ := div_nonneg hb ht.le
  have hβ' := (div_lt_one ht).mpr hb'
  obtain ⟨hl,hl',hl'',hd,hd'⟩ := separation hc.normalize hj ho hβ hβ' hv
    (div_pos hy ht) ((div_lt_one ht).mpr hy')
  have hw := turns_ne_nil hc.nonempty hj
  have hs : t * E.G (turns C j) (-((β/t)^E.α)) = D.G (turns C j) (-(β^D.α)) := by
    rcases hb.eq_or_lt with he|hp
    · subst β
      rw [zero_div,zero_rpow E.α_pos.ne',zero_rpow D.α_pos.ne',neg_zero]
      exact rescale_zero ht hw (fun u hu =>
        (separation hc.normalize hj ho hβ hβ' hv (y := u) hu.1 hu.2).2.2.2.1)
    rw [(hd' (div_pos hp ht)).rescale_G,show E.α = D.α from rfl,div_rpow hp.le ht.le,
      mul_neg,mul_div_cancel₀ _ (rpow_pos_of_pos ht D.α).ne']
  have hy₀ : t * E.G (turns C j) ((y/t)^E.α) = D.G (turns C j) (y^D.α) := by
    rw [E.G_root hw,D.G_root hw,hd.rescale_g,mul_div_cancel₀ _ ht.ne']
  have h₁ := mul_le_mul_of_nonneg_left hl ht.le
  have h₂ := mul_lt_mul_of_pos_left hl' ht
  have h₃ := mul_lt_mul_of_pos_left hl'' ht
  rw [mul_div_cancel₀ _ ht.ne',hs] at h₁
  rw [hs,hy₀] at h₂
  rw [hy₀,mul_one] at h₃
  exact ⟨h₁,h₂,h₃⟩

end Last

namespace LastWindow

variable (h : LastWindow D m C W v t)
include h

/-- All pointwise inequalities in Lemma 18.1. Here `integral` is I
and `scale` is the polynomial D of Section 18. -/
theorem common_derivatives (hy : y ∈ Icc 1 t) :
    D.Pval W 1 * deriv (integral D.α (D.α^2)) y ≤ deriv (D.g W) y ∧
    |D.Pval C 1| * deriv (integral D.α (D.α^2)) y ≤ |deriv (D.g C) y| ∧
    y * deriv (integral D.α (D.α^2)) y = scale (D.α^2) (integral D.α (D.α^2) y) ∧
    1 ≤ scale (D.α^2) (integral D.α (D.α^2) y) := by
  obtain ⟨hw,hc,_⟩ := h.ordered_left h.t_gt h.increasing.domain h.decreasing.domain h.ordered hy
  have hU : log t ≤ 4 := by linarith only [h.endpoints.U_le]
  obtain ⟨hi,h₁,h₂⟩ := pointwise h.comp.domain h.increasing.domain h.nonempty hU hy le_rfl h.coeff
  have h₃ := (pointwise h.comp.cycle.domain h.decreasing.domain h.comp.cycle.nonempty
    hU hy le_rfl h.cycle_coeff).2.1
  rw [abs_of_pos h.positive,abs_of_pos (hw.orientation_pos.mpr h.orient)] at h₁
  have hs : y * deriv (integral D.α (D.α^2)) y = scale (D.α^2) (integral D.α (D.α^2) y) := by
    rw [hi.deriv,scale_eq D.α_pos D.α_lt.le hy.1,
      mul_div_cancel₀ _ (zero_lt_one.trans_le hy.1).ne']
  rw [hw.deriv_g,hc.deriv_g]
  exact ⟨h₁,h₃,hs,h₂.trans_eq hs⟩

/-- The complete minimum in the bound for the common length. -/
theorem common_length :
    let p := |D.Pval C 1|
    let M := min (1.27*p/(p^2+0.23)) (min (5.48*p) (√6.5/2))
    log t ≤ integral D.α (D.α^2) t ∧
    integral D.α (D.α^2) t ≤ (1 - D.g W 1)/(p + D.Pval W 1) ∧
    (1 - D.g W 1)/(p + D.Pval W 1) ≤ M ∧ M < 1.28 := by
  dsimp only
  rw [integral_eq D.α_pos h.t_gt]
  obtain ⟨_,h₁,h₂,h₃⟩ := h.ratio
  refine ⟨h.endpoints.I_ge,h.endpoints.I_le,le_min h₂ (le_min h₁ h₃),?_⟩
  apply lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
  rw [div_lt_iff₀ (by norm_num)]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end LastWindow

end RealPowers
