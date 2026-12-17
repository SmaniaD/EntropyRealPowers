import EntropyRealPowers.SpaceModel

/-!
# Entry to the interval of the partner

We continue a prefix with intermediate points above the partner up
to the opposite endpoint. To estimate its nonlinearity there we
need the sign hypothesis. If the initial point reaches the partner,
the segment consists of whole turns around its minimum. Otherwise
we use the second realization of the prefix as a witness, then pass
to the limit. Both arguments give the same weak inequality.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

open RealPowers.Comparison

namespace Model

variable {D : Model} {C A B : Word} {t u v x : ℝ} {i j m : ℕ}

namespace NegativeCycle

variable (h : D.NegativeCycle C 1)
include h

/-- Continue the signed inverse of the entry word as long as the
absolute value of its argument is strictly less than b. The entire
orbit of the partner is at or above the partner. -/
theorem entry_signed (hs : D.Segment B x t) (hb : B ≠ []) (hx : x < 1)
    (ht : t < D.partner C 1) (hh : D.High x B.length (D.partner C 1))
    (hu : |u| < (D.partner C 1)^D.α) :
    D.SignedDomain B u ∧ D.High (D.G B u) B.length (D.partner C 1) ∧
      D.G B u < D.partner C 1 := by
  have ht' := hs.domain.pos hb
  have htp := Real.rpow_pos_of_pos ht' D.α
  have htl := Real.rpow_lt_rpow ht'.le ht D.α_pos
  have he : D.G B (t^D.α) = x := (D.G_root hb t).trans hs.start
  have hd := hs.domain.signed hb
  have hh' : D.High (D.G B (t^D.α)) B.length (D.partner C 1) := he.symm ▸ hh
  let J := Ioo (-((D.partner C 1)^D.α)) ((D.partner C 1)^D.α)
  have hj : t^D.α ∈ J := abs_lt.mp (by rwa [abs_of_pos htp])
  have hbar (v : ℝ) (hv : v ∈ J) (j : ℕ) :
      D.f^[j] (D.partner C 1) ≠ |v|^D.ℓ := by
    have hl := Real.rpow_lt_rpow (abs_nonneg _) (abs_lt.mpr hv) (order_pos D.order)
    rw [root_pow D.order h.partner_pos.le] at hl
    exact (hl.trans_le (h.partner_minimum j)).ne'
  obtain ⟨hdu,hhu⟩ := signed_continue_on isPreconnected_Ioo hj hd hh' h.partner_pos
    (fun v hv j _ _ ↦ hbar v hv j) (abs_lt.mp hu)
  refine ⟨hdu,hhu,?_⟩
  by_contra! hle
  have hmem : D.partner C 1 ∈ uIcc (D.G B (t^D.α)) (D.G B u) := by
    rw [he, uIcc_of_le ((hx.trans h.lt_partner).le.trans hle)]
    exact ⟨(hx.trans h.lt_partner).le,hle⟩
  obtain ⟨v,hv,he'⟩ := intermediate_value_uIcc (D.G_continuous B).continuousOn hmem
  have hvj : v ∈ J := ordConnected_Ioo.uIcc_subset hj (abs_lt.mp hu) hv
  have hi := (hd.interval hdu hv).iterate
  rw [he'] at hi
  exact hbar _ hvj _ hi

theorem entry_flip (hs : D.Segment B x t) (hb : B ≠ []) (hx : x < 1)
    (ht : t < D.partner C 1) (hh : D.High x B.length (D.partner C 1))
    (hu : u ∈ Ioo 0 (D.partner C 1)) :
    D.Domain (flipLast B) u ∧ D.High (D.g (flipLast B) u) B.length (D.partner C 1) ∧
      D.g (flipLast B) u < D.partner C 1 := by
  have hr := Real.rpow_lt_rpow hu.1.le hu.2 D.α_pos
  have hl := h.entry_signed hs hb hx ht hh (u := -(u^D.α))
    (by rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]; exact hr)
  rwa [D.signedDomain_neg_root hb hu.1, D.G_neg_root hb] at hl

/-- At the partner all intermediate points are still positive. -/
theorem entry_limit (hs : D.Segment B x t) (hb : B ≠ []) (hx : x < 1)
    (ht : t < D.partner C 1) (hh : D.High x B.length (D.partner C 1)) :
    D.Domain (flipLast B) (D.partner C 1) ∧
      D.g (flipLast B) (D.partner C 1) ≤ D.partner C 1 ∧
      ∀ i, 0 < i → i < B.length → D.partner C 1 ≤
        D.f^[i] (D.g (flipLast B) (D.partner C 1)) := by
  let β := D.partner C 1
  have hev : ∀ᶠ u in 𝓝[<] β, u ∈ Ioo 0 β := Ioo_mem_nhdsLT h.partner_pos
  have hl : Tendsto id (𝓝[<] β) (𝓝 β) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun u : ℝ ↦ -(u^D.α)) (𝓝[<] β) (𝓝 (-(β^D.α))) :=
    (hl.rpow_const (Or.inr D.α_pos.le)).neg
  refine ⟨?_,?_,?_⟩
  · rw [← D.signedDomain_neg_root hb h.partner_pos]
    apply signed_domain_limit h.partner_pos hr
    apply Eventually.frequently
    filter_upwards [hev] with u hu
    obtain ⟨hd,hhi,_⟩ := h.entry_flip hs hb hx ht hh hu
    rw [D.signedDomain_neg_root hb hu.1, D.G_neg_root hb]
    exact ⟨hd,fun i hi hi' ↦ (hhi i hi hi').le⟩
  · apply le_of_tendsto (((D.g_continuous (flipLast B)).continuousAt
      (x := β)).continuousWithinAt (s := Iio β))
    exact hev.mono fun _ hu ↦ (h.entry_flip hs hb hx ht hh hu).2.2.le
  · intro i hi hi'
    apply ge_of_tendsto ((((D.continuous.iterate i).comp
      (D.g_continuous (flipLast B))).continuousAt (x := β)).continuousWithinAt (s := Iio β))
    exact hev.mono fun _ hu ↦ ((h.entry_flip hs hb hx ht hh hu).2.1 i hi hi').le

/-- The corresponding prefix witnesses the sign on the opposite
branch near the partner. The only case in which the initial point
might fail to lie below the terminal point near the limit is the
case of an actual periodic return. -/
theorem entry_sign (hs : D.Segment B x t) (hb : B ≠ []) (hx : x < 1)
    (ht : t < D.partner C 1) (hh : D.High x B.length (D.partner C 1))
    {z : ℝ} (hs' : D.Segment B z v) (hz : z ∈ Ico 0 1) (hv : v < D.partner C 1)
    (hh' : D.High z B.length (D.partner C 1))
    (hm : B.length ≤ m) (hsign : D.SignThrough m) :
    0 ≤ D.Hval (flipLast B) (D.partner C 1) := by
  let β := D.partner C 1
  obtain ⟨hd,hle,hweak⟩ := h.entry_limit hs hb hx ht hh
  have hf := flipLast_ne_nil.mpr hb
  have hm' : (flipLast B).length ≤ m := by rwa [flipLast_length]
  rcases hle.eq_or_lt with he | hl
  · have hp : D.Segment (flipLast B) β β := ⟨hd,he⟩
    have hmin : ∀ i, 0 < i → i < (flipLast B).length → β ≤ D.f^[i] β := by
      rw [flipLast_length]
      rwa [he] at hweak
    exact (hp.H_pos_of_minimum hf hmin hsign hm').le
  · apply ge_of_tendsto (hd.H_continuousAt.continuousWithinAt (s := Iio β))
    have hnear : ∀ᶠ u in 𝓝[<] β, D.g (flipLast B) u < u :=
      nhdsWithin_le_nhds ((isOpen_lt (D.g_continuous (flipLast B)) continuous_id).mem_nhds hl)
    filter_upwards [hnear, Ioo_mem_nhdsLT h.lt_partner, Ioo_mem_nhdsLT hv] with u hgu hu hu'
    have hu₀ := zero_lt_one.trans hu.1
    have hd' := h.entry_flip hs hb hx ht hh (u := u) ⟨hu₀,hu.2⟩
    apply le_of_lt (hsign _ _ hf hm' hd'.1 hu₀ hgu.le _ _)
    · rw [flipLast_length]
      exact hd'.2.1.weaken hu.2.le
    · refine ⟨z,hz.1,(hz.2.trans hu.1).le,?_,?_,?_⟩
      · rw [flipLast_length,hs'.iterate]
        exact hu'.1.le
      · rw [flipLast_length]
        exact hh'.weaken hu.2.le
      · rw [flipLast_length,flipLast_dropLast]
        exact hs'.signs

/-- The entry inequality of Section 11, before making any choice
of multiplier range. -/
theorem entry_bound (hs : D.Segment B x t) (hb : B ≠ []) (hx : x < 1)
    (ht : t < D.partner C 1) (hh : D.High x B.length (D.partner C 1))
    {z : ℝ} (hs' : D.Segment B z v) (hz : z ∈ Ico 0 1) (hv : v < D.partner C 1)
    (hh' : D.High z B.length (D.partner C 1))
    (hm : B.length ≤ m) (hsign : D.SignThrough m) :
    D.Hval B t ≤ 1+t^D.α/((1+D.σ)*(D.partner C 1)^D.α + D.σ*t^D.α) := by
  have hd := (h.entry_limit hs hb hx ht hh).1
  have hflip := (D.signedDomain_neg_root hb h.partner_pos).mpr hd
  have h₀ := h.entry_sign hs hb hx ht hh hs' hz hv hh' hm hsign
  rw [hd.H_jet_neg hb] at h₀
  rw [hs.domain.H_jet hb]
  exact entry D.α_pos D.α_lt h.argument_pos
    (Real.rpow_pos_of_pos (hs.domain.pos hb) _) h₀ (hflip.tangent (hs.domain.signed hb))

/-- The same opposite-end calculation for the cycle itself gives
the lower bound for its nonlinearity. -/
theorem k_min (hsign : D.SignThrough m) (hm : C.length ≤ m) :
    -D.σ / ((1+D.σ)*(D.partner C 1)^D.α + D.σ) ≤ halfN (D.G C) 1 ∧
    -D.δ/2 < halfN (D.G C) 1 := by
  have hH := h.partner_segment.H_pos_of_minimum (flipLast_ne_nil.mpr h.nonempty)
    (by rw [flipLast_length]; exact fun _ ↦ h.partner_weak) hsign
    (by rwa [flipLast_length])
  rw [h.partner_segment.domain.H_jet_neg h.nonempty] at hH
  have ht := h.signed_opposite.tangent (h.domain.signed_one h.nonempty)
  have h₁ := entry_halfN D.α_pos D.α_lt h.argument_pos zero_lt_one hH.le ht
  rw [mul_one] at h₁
  exact ⟨h₁,cycle_halfN_lower D.α_pos D.α_lt h.b_gt hH.le ht⟩

end NegativeCycle

end Model

end RealPowers
