import EntropyRealPowers.PartnerBranches

/-!
# Space for a positive segment

The return interval begins at the left inverse image of the partner.
Any segment starting in this interval, below the minimum, has negative
orientation by the description of the visits. For a positive segment
we continue its terminal value up to the partner. At each smaller
value the initial point is still to the left of the interval.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {C A : Word} {y t u v x : ℝ}

namespace NegativeCycle

variable (h : D.NegativeCycle C y)
include h

theorem positive_lt (hs : D.Segment A x t) (ho : orientation A = 1)
    (hx : x < y) (ht : t ∈ Ico y (D.partner C y)) (hh : D.High x A.length y) :
    x < D.G C ((D.partner C y)^D.α) := by
  by_contra! hl
  have hneg := h.starts_left_negative hs ⟨hl,hx⟩ ht hh
  linarith only [ho,hneg]

/-- In the open interval of terminal values, neither an intermediate
point nor the initial point can cross y. The proof also covers t = y,
by taking a small first increase of the terminal value. -/
theorem continue_prefix (hs : D.Segment A x t) (hx : x < y)
    (ht : t ∈ Ico y (D.partner C y)) (hh : D.High x A.length y)
    (hu : u ∈ Ioo (t^D.α) ((D.partner C y)^D.α)) :
    D.SignedDomain A u ∧ D.High (D.G A u) A.length y ∧ D.G A u < y := by
  have ha : A ≠ [] := by
    rintro rfl
    exact hx.not_ge (ht.1.trans_eq hs.start)
  have ht' := h.pos.trans_le ht.1
  have htp := Real.rpow_pos_of_pos ht' D.α
  have he : D.G A (t^D.α) = x := (D.G_root ha t).trans hs.start
  have hd := hs.domain.signed ha
  have hh' : D.High (D.G A (t^D.α)) A.length y := he.symm ▸ hh
  let J := Ioo (t^D.α) ((D.partner C y)^D.α)
  have hv (v : ℝ) (hv : v ∈ J) : |v|^D.ℓ ∈ Ioo y (D.partner C y) := by
    rw [abs_of_pos (htp.trans hv.1)]
    have h₁ := Real.rpow_lt_rpow htp.le hv.1 (order_pos D.order)
    have h₂ := Real.rpow_lt_rpow (htp.trans hv.1).le hv.2 (order_pos D.order)
    rw [root_pow D.order ht'.le] at h₁
    rw [root_pow D.order h.partner_pos.le] at h₂
    exact ⟨ht.1.trans_lt h₁,h₂⟩
  have hj : ∀ᶠ v in 𝓝[>] (t^D.α), v ∈ J :=
    Ioo_mem_nhdsGT (hu.1.trans hu.2)
  have hnear := hd.eventually.and
    ((D.high_open (D.G_continuous A) A.length y).mem_nhds hh')
  obtain ⟨v,hvj,hvd,hvh⟩ := (hj.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hbar (w : ℝ) (hw : w ∈ J) (j : ℕ) (_ : 0 < j) (_ : j < A.length) :
      D.f^[j] y ≠ |w|^D.ℓ := fun e ↦ h.cycle_avoids j (e.symm ▸ hv w hw)
  obtain ⟨hud,huh⟩ := signed_continue_on isPreconnected_Ioo hvj hvd hvh h.pos hbar hu
  refine ⟨hud,huh,?_⟩
  by_contra! hle
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hu.1.le (D.G_continuous A).continuousOn
    (show y ∈ Icc (D.G A (t^D.α)) (D.G A u) from ⟨he.trans_le hx.le,hle⟩)
  have hwj : w ∈ J := by
    refine ⟨hw.1.lt_of_ne ?_,hw.2.trans_lt hu.2⟩
    intro e
    exact hx.ne (he.symm.trans ((congrArg (D.G A) e).trans hw'))
  have hdw := hd.interval hud (show w ∈ uIcc (t^D.α) u by
    rw [uIcc_of_le hu.1.le]
    exact hw)
  have hwe := hdw.iterate
  rw [hw'] at hwe
  exact h.cycle_avoids A.length (hwe.symm ▸ hv _ hwj)

/-- At the limiting terminal value the left inequality becomes weak.
The intermediate points stay away from zero, so this is still in the
domain of the signed inverse. -/
theorem positive_space (hs : D.Segment A x t) (ho : orientation A = 1)
    (hx : x < y) (ht : t ∈ Ico y (D.partner C y)) (hh : D.High x A.length y) :
    D.SignedDomain A ((D.partner C y)^D.α) ∧
      D.G A ((D.partner C y)^D.α) ≤ D.G C ((D.partner C y)^D.α) := by
  have ht' := h.pos.trans_le ht.1
  have htp := Real.rpow_pos_of_pos ht' D.α
  have hlt := Real.rpow_lt_rpow ht'.le ht.2 D.α_pos
  let J := Ioo (t^D.α) ((D.partner C y)^D.α)
  have hc : (D.partner C y)^D.α ∈ closure J := by
    rw [show J = Ioo (t^D.α) ((D.partner C y)^D.α) from rfl, closure_Ioo hlt.ne]
    exact right_mem_Icc.mpr hlt.le
  constructor
  · apply (signed_domain_closure h.pos _).1
    apply closure_mono _ hc
    intro u hu
    obtain ⟨hd,hu',_⟩ := h.continue_prefix hs hx ht hh hu
    exact ⟨hd,hu'⟩
  · apply le_of_tendsto_of_frequently (D.G_continuous A).continuousAt.tendsto
    apply (mem_closure_iff_frequently.mp hc).mono
    intro u hu
    obtain ⟨hd,hhu,hx'⟩ := h.continue_prefix hs hx ht hh hu
    have hp := htp.trans hu.1
    have hl := Real.rpow_lt_rpow htp.le hu.1 (order_pos D.order)
    have hr := Real.rpow_lt_rpow hp.le hu.2 (order_pos D.order)
    rw [root_pow D.order ht'.le] at hl
    rw [root_pow D.order h.partner_pos.le] at hr
    have hs' : D.Segment A (D.G A u) (u^D.ℓ) := by
      refine ⟨?_,?_⟩
      · rw [← D.signedDomain_root hd.1 (Real.rpow_pos_of_pos hp _), pow_root D.order hp.le]
        exact hd
      · rw [← D.G_root hd.1, pow_root D.order hp.le]
    exact (h.positive_lt hs' ho hx' ⟨ht.1.trans hl.le,hr⟩ hhu).le

end NegativeCycle

end Model

end RealPowers
