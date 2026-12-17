import EntropyRealPowers.LowerBoundStep
import EntropyRealPowers.QuotientEstimates
import EntropyRealPowers.Speed

/-!
# A lower bound independent of the return time

We prove Theorem 5.1 using the sign and scale estimates. If a continuous
quotient ever falls below its value at the right endpoint, choose an
intermediate positive level outside the exceptional image. At the last
point of that level all values to the right are larger. Its return is
strict, so the derivative test of the previous file applies there. This
gives the contradiction. We pass to the two boundary weights only after
fixing a finite return.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace LowerBound

variable {ℓ c s e t b a v : ℝ} {d : ℕ} {F : ℝ → ℝ}

/-- A continuous function finishing strictly above a level has a last
point on it, if it started below. All later values exceed that level. -/
theorem last_level (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (ha : F a < v) (hb : v < F b) :
    ∃ s ∈ Ioo a b, F s = v ∧ ∀ y ∈ Ioc s b, F s < F y := by
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hab hF
    (show v ∈ Icc (F a) (F b) from ⟨ha.le, hb.le⟩)
  have hK : IsCompact (Icc a b ∩ F ⁻¹' {v}) := isCompact_Icc.of_isClosed_subset
    (hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s, ⟨hs, hsv⟩, hmax⟩ := hK.exists_isGreatest ⟨u, hu, he⟩
  change F s = v at hsv
  have h₁ := hs.1.lt_of_ne (fun h ↦ ha.ne (h.symm ▸ hsv))
  have h₂ := hs.2.lt_of_ne (fun h ↦ hb.ne' (h ▸ hsv))
  refine ⟨s, ⟨h₁, h₂⟩, hsv, fun y hy ↦ ?_⟩
  rw [hsv]
  by_contra! hle
  have hsub : Icc y b ⊆ Icc a b := Icc_subset_Icc_left (h₁.trans hy.1).le
  obtain ⟨z, hz, hzv⟩ := intermediate_value_Icc hy.2 (hF.mono hsub)
    (show v ∈ Icc (F y) (F b) from ⟨hle, hb.le⟩)
  exact (hy.1.trans_le hz.1).not_ge (hmax ⟨hsub hz, hzv⟩)

/-- At M the first return takes just one step. Its numerator is
`M^η`, and the denominator is less than `2M`. -/
theorem anchor (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : e ∈ Ioo 0 (M ℓ c))
    (ht : t ∈ Ioo (0 : ℝ) 1) (hF : ReturnQuotient ℓ c e t F) :
    1 / (2 * aStar ℓ ^ ℓ) ≤ F (M ℓ c) := by
  have h := hc.M_return hℓ
  have hL := L_bounds hℓ hc hr ⟨hc.M_pos hℓ, le_rfl⟩ h ⟨ht.1.le, ht.2.le⟩
  rw [hF.finite _ (right_mem_Icc.mpr he.2.le) _ h, quotientAt, C_one, mul_one]
  apply div_le_div₀ (Real.rpow_pos_of_pos (hc.M_pos hℓ) _).le
    (Real.one_lt_rpow (hc.one_lt_M hℓ) (eta_pos hℓ)).le hL.1
  exact hL.2.le.trans (mul_le_mul_of_nonneg_left (hc.M_lt_pow hℓ).le two_pos.le)

/-- A negative derivative forces strictly smaller values immediately
to the right. -/
theorem smaller_near (h : deriv F s < 0) :
    ∀ᶠ y in 𝓝[>] s, F y < F s := by
  have hd := (differentiableAt_of_deriv_ne_zero h.ne).hasDerivAt
  have hneg := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE s)).eventually_lt_const h
  filter_upwards [hneg, self_mem_nhdsWithin] with y hy hys
  rw [slope_def_field] at hy
  rw [div_lt_iff₀ (sub_pos.mpr hys), zero_mul] at hy
  exact sub_neg.mp hy

/-- At the last crossing the strict return makes the quotient locally
equal to its finite formula. Thus the negative derivative is impossible. -/
theorem endpoint_minimum (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hsgn : SignOn (T ℓ c)) (hscale : MinimumScale ℓ c)
    (he : e ∈ Ioo 0 (M ℓ c)) (ht : t ∈ Ioo (0 : ℝ) 1) (hF : ReturnQuotient ℓ c e t F)
    (hb : b ∈ Icc e (M ℓ c)) :
    F (M ℓ c) ≤ F b := by
  by_contra! hlt
  have hM : 0 < F (M ℓ c) := (one_div_pos.mpr
    (mul_pos two_pos (Real.rpow_pos_of_pos (aStar_pos hℓ) ℓ))).trans_le
      (anchor hℓ hc hr he ht hF)
  obtain ⟨v, hv, hv'⟩ := hF.omitted _ _ (max_lt hM hlt)
  obtain ⟨s, hs, hsv, hright⟩ := last_level hb.2
    (hF.continuous.mono (Icc_subset_Icc_left hb.1)) (max_lt_iff.mp hv.1).2 hv.2
  have hes := hb.1.trans hs.1.le
  have hsI : s ∈ Icc e (M ℓ c) := ⟨hes, hs.2.le⟩
  have hne : s ∉ NoStrictReturn ℓ c e := fun h ↦ hv' ⟨s, h, hsv⟩
  obtain ⟨d, h, hstrict⟩ := Avoidance.strict_return_of_not_mem hsI hne
  have hpos : 0 < F s := hsv.symm ▸ (max_lt_iff.mp hv.1).1
  have hneg := quotient_deriv_neg hℓ hc hr hsgn hscale ht hF
    ⟨he.1.trans_le hes, hs.2.le⟩ hes h hpos hright
  have hnear := (Avoidance.return_near_strict hℓ h hstrict).filter_mono
    (nhdsWithin_le_nhds (s := Ioi s))
  obtain ⟨y, hy, hyret, hylt⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT hs.2)).and (hnear.and (smaller_near hneg))).exists
  have hygt := hright y ⟨hy.1, hy.2.le⟩
  rw [hF.finite _ hsI d h, hF.finite _ ⟨hes.trans hy.1.le, hy.2.le⟩ _ hyret] at hygt
  exact hygt.not_ge hylt.le

/-- The argument on a compact interval works for any positive start.
We put the auxiliary cut halfway between zero and this point. -/
theorem interior_weight (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hsgn : SignOn (T ℓ c)) (hscale : MinimumScale ℓ c)
    (hs : s ∈ Ioc 0 (M ℓ c)) (h : FirstReturn (T ℓ c) s d)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    L (T ℓ c) s d t ≤ 2 * aStar ℓ ^ ℓ * s ^ eta ℓ * C (T ℓ c) s d t := by
  have hcut := half_lt_self hs.1
  have he : s / 2 ∈ Ioo 0 (M ℓ c) := ⟨half_pos hs.1, hcut.trans_le hs.2⟩
  obtain ⟨F, hF⟩ := hasReturnQuotients hℓ hc hr _ he _ ht
  have hs' : s ∈ Icc (s/2) (M ℓ c) := ⟨hcut.le, hs.2⟩
  have hb := (anchor hℓ hc hr he ht hF).trans
    (endpoint_minimum hℓ hc hr hsgn hscale he ht hF hs')
  have hA := mul_pos two_pos (Real.rpow_pos_of_pos (aStar_pos hℓ) ℓ)
  have hL := (L_bounds hℓ hc hr hs h ⟨ht.1.le, ht.2.le⟩).1
  rw [hF.finite s hs' d h, quotientAt, div_le_div_iff₀ hA hL, one_mul] at hb
  linarith only [hb]

end LowerBound

/-- Theorem 5.1, reduced to the sign on rising segments and the
estimate of Proposition 6.2. At fixed return time both sides are
continuous functions of the weight, so no infinite series is needed
at the two endpoint weights. -/
theorem returnBound_of_estimates {ℓ c : ℝ} (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hsgn : SignOn (T ℓ c))
    (hscale : MinimumScale ℓ c) : ReturnBound ℓ c := by
  intro s d hs hm h t ht
  have hs' : s ∈ Ioc 0 (M ℓ c) := ⟨hs, hm⟩
  refine ⟨(L_bounds hℓ hc hr hs' h ht).1, ?_⟩
  let S := {u : ℝ | L (T ℓ c) s d u ≤ 2 * aStar ℓ ^ ℓ * s ^ eta ℓ * C (T ℓ c) s d u}
  have hL : Continuous (L (T ℓ c) s d) :=
    continuous_const.sub ((continuous_id.pow d).mul continuous_const)
  have hclosed : IsClosed S := isClosed_le hL
    (continuous_const.mul (C_continuous_weight (T ℓ c) s d))
  have hsub : Ioo 0 1 ⊆ S :=
    fun _ hu ↦ LowerBound.interior_weight hℓ hc hr hsgn hscale hs' h hu
  have hI := closure_minimal hsub hclosed
  rw [closure_Ioo zero_ne_one] at hI
  exact hI ht

end RealPowers
