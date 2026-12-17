import EntropyRealPowers.LastJet
import EntropyRealPowers.Cycles
import EntropyRealPowers.Orientation
import EntropyRealPowers.Rescale

/-!
# The two signs at a landing

We work in units of the minimum of the target cycle. At an interior
signed argument `u`, every intermediate point stays strictly above
one. At either endpoint we need only regularity. This distinction
lets us apply the sign induction before passing to a limit.

The last three estimates prove Lemma 17.1. They apply to a landing
of any length allowed by the sign induction.
-/

noncomputable section

namespace RealPowers.Last.Landing

open Real Set Model Filter Topology

variable {D : Model} {W C : Word} {m : ℕ} {x y u : ℝ}

/-- At a crossing of one, the terminal point would have to be
a forward image of the minimum. Inside the interval it is smaller. -/
theorem interior_high (h : D.Landing W x 1) (c : D.Cycle C 1) (hu : |u| < 1) :
    D.SignedDomain W u ∧ D.High (D.G W u) W.length 1 := by
  have h₁ := h.domain.signed_one h.nonempty
  have h₂ : D.High (D.G W 1) W.length 1 := by
    rw [D.G_one h.nonempty, h.start]
    exact h.high
  have ho := (D.high_open (D.G_continuous W) W.length 1).mem_nhds h₂
  have hb : (-1 : ℝ) < 1 := by norm_num
  have hv : ∀ᶠ v in 𝓝[<] (1 : ℝ),
      v ∈ Ioo (-1) 1 ∧ D.SignedDomain W v ∧ D.High (D.G W v) W.length 1 := by
    filter_upwards [Ioo_mem_nhdsLT hb, h₁.eventually.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds ho] with v hv hd hh
    exact ⟨hv, hd, hh⟩
  obtain ⟨v,hv,hd,hh⟩ := hv.exists
  refine signed_continue_on isPreconnected_Ioo hv hd hh one_pos ?_ (abs_lt.mp hu)
  intro t ht j _ _
  exact ((Real.rpow_lt_one (abs_nonneg t) (abs_lt.mpr ht)
    (zero_lt_one.trans D.order)).trans_le (c.minimum j)).ne'

theorem signed_window (h : D.Landing W x 1) (c : D.Cycle C 1) (hu : |u| ≤ 1) :
    D.SignedDomain W u := by
  have hj : Ioo (-1 : ℝ) 1 ⊆ {v | D.SignedDomain W v ∧ D.High (D.G W v) W.length 1} :=
    fun _ hv => interior_high h c (abs_lt.mpr hv)
  exact (signed_domain_closure one_pos (closure_mono hj
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact abs_le.mp hu))).1

/-- A landing, its target and the induction hypothesis in the same unit. -/
structure Positive (D : Model) (m : ℕ) (W : Word) : Prop where
  landing : D.Landing W (D.g W 1) 1
  pos : 0 < D.g W 1
  orient : orientation W = 1
  target : ∃ C, D.Cycle C 1
  sign : D.SignThrough m
  length : W.length ≤ m

/-- Apply the induction to the inverse with the last sign changed.
We state this for an arbitrary witness, since later its endpoint
will be one whereas the opposite inverse ends above one. -/
theorem flip_positive (hs : D.SignThrough m) (hle : W.length ≤ m)
    (hy : 0 < y) (hd : D.SignedDomain W (-(y ^ D.α)))
    (hh : D.High (D.G W (-(y ^ D.α))) W.length y)
    (hg : D.G W (-(y ^ D.α)) ≤ y) (hw : D.Witness W x y) :
    0 < D.Hval (flipLast W) y := by
  have hne := hd.1
  rw [D.G_neg_root hne] at hh hg
  apply hs _ _ (flipLast_ne_nil.mpr hne) (by rw [flipLast_length]; exact hle)
    ((D.signedDomain_neg_root hne hy).mp hd) hy hg
  · rw [flipLast_length]
    exact hh
  · refine ⟨x,hw.nonneg,hw.le,?_,?_,?_⟩
    · rw [flipLast_length]
      exact hw.last
    · rw [flipLast_length]
      exact hw.high
    · rw [flipLast_length,flipLast_dropLast]
      exact hw.signs

namespace Positive

variable (h : Positive D m W)
include h

theorem signed (hu : |u| ≤ 1) : D.SignedDomain W u :=
  h.target.elim fun _ hc => signed_window h.landing hc hu

theorem opposite : D.Domain (flipLast W) 1 := by
  rw [← D.signedDomain_neg_root h.landing.nonempty one_pos, Real.one_rpow]
  exact h.signed (by norm_num)

theorem domain (hy : 0 < y) (ht : y ≤ 1) : D.Domain W y := by
  rw [← D.signedDomain_root h.landing.nonempty hy]
  apply h.signed
  rw [abs_of_pos (rpow_pos_of_pos hy _)]
  exact rpow_le_one hy.le ht D.α_pos.le

theorem P_pos (hy : 0 < y) (ht : y ≤ 1) : 0 < D.Pval W y :=
  (h.domain hy ht).orientation_pos.mpr h.orient

theorem H_pos (hy : 0 < y) (ht : y ≤ 1) : 0 < D.Hval W y := by
  have h₁ := h.sign.self h.landing.toSegment h.landing.nonempty h.length h.pos.le
    h.landing.lt.le h.landing.high
  rcases ht.eq_or_lt with rfl|hlt
  · exact h₁
  rw [h.landing.domain.H_eq h.landing.nonempty, one_mul] at h₁
  have hd := h.domain hy hlt.le
  rw [hd.H_eq h.landing.nonempty]
  exact mul_pos hy (h₁.trans (hd.Kval_strictAnti h.landing.domain h.landing.nonempty hlt))

/-- At the opposite endpoint the intermediate points may equal one.
Use the original segment as a witness at nearby smaller values and
take the one-sided limit. -/
theorem opposite_nonneg : 0 ≤ D.Hval (flipLast W) 1 := by
  apply ge_of_tendsto (h.opposite.H_continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio 1)))
  have ht := ((D.g_continuous W).continuousAt (x := 1)).tendsto
  have hl := ht.eventually_lt tendsto_id h.landing.lt
  obtain ⟨C,hc⟩ := h.target
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ), mem_nhdsWithin_of_mem_nhds hl,
    mem_nhdsWithin_of_mem_nhds (ht.eventually_const_lt h.pos)] with y hy hlt hp
  have hr := rpow_pos_of_pos hy.1 D.α
  have hr' := rpow_lt_one hy.1.le hy.2 D.α_pos
  obtain ⟨hd,hh⟩ := interior_high h.landing hc (u := -(y^D.α))
    (by rwa [abs_neg, abs_of_pos hr])
  obtain ⟨hd',hh'⟩ := interior_high h.landing hc (u := y^D.α) (by rwa [abs_of_pos hr])
  have hg := D.G_strictMono h.orient hd hd' (neg_lt_self hr)
  rw [D.G_root h.landing.nonempty] at hh' hg
  have hseg := (h.domain hy.1 hy.2.le).toSegment
  exact (flip_positive h.sign h.length hy.1 hd (hh.weaken hy.2.le) (hg.le.trans hlt.le)
    (hseg.witness hp.le hlt.le (hh'.weaken hy.2.le))).le

theorem coeff_lower (hy : 0 < y) (ht : y ≤ 1) : D.α ^ 2 ≤ A D W y := by
  have hw := h.landing.nonempty
  have hs := (h.domain hy ht).signed hw
  have hh := (h.signed (u := -1) (by norm_num)).tangent hs
  rw [← ordinary_coefficient (h.domain hy ht) hw]
  apply base_transfer D.α_pos D.α_lt (rpow_pos_of_pos hy _) (rpow_le_one hy.le ht D.α_pos.le) hh
  rw [coefficient_neg_one h.opposite hw, A]
  exact sub_le_self _ (mul_nonneg D.δ_pos.le h.opposite_nonneg)

theorem H_upper (hy : 0 < y) (ht : y ≤ 1) : D.Hval W y ≤ 1 + D.α := by
  apply le_of_mul_le_mul_left _ D.δ_pos
  have he := h.coeff_lower hy ht
  have hδ : D.δ = 1 - D.α := rfl
  rw [A] at he
  linarith only [he, congrArg (fun x => x * (1 + D.α)) hδ]

/-- The scaled derivative has positive derivative. -/
theorem scaled_mono : StrictMonoOn (fun y => y * D.Pval W y) (Ioc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro y hy
    exact (derivative_yP (h.domain hy.1 hy.2) h.landing.nonempty).continuousAt.continuousWithinAt
  · intro y hy
    obtain ⟨hy,ht⟩ := interior_subset hy
    rw [(derivative_yP (h.domain hy ht) h.landing.nonempty).deriv]
    exact mul_pos ((pow_pos D.α_pos 2).trans_le (h.coeff_lower hy ht)) (h.P_pos hy ht)

theorem scaled_upper (hy : 0 < y) (ht : y ≤ 1) : y * D.Pval W y ≤ D.Pval W 1 := by
  simpa only [one_mul] using h.scaled_mono.monotoneOn ⟨hy,ht⟩ ⟨one_pos,le_rfl⟩ ht

omit h in
/-- Start the same estimate at an arbitrary periodic minimum. -/
theorem normalize {t : ℝ} (hb : D.Landing W x t) (hc : D.Cycle C t)
    (hs : D.SignThrough m) (hl : W.length ≤ m) (hx : 0 < x) (ho : orientation W = 1) :
    Positive (D.rescale t hc.pos) m W := by
  have ht := hc.pos
  have ha : (D.rescale t ht).Segment W (x/t) 1 := by
    rw [rescale_segment, mul_one, mul_div_cancel₀ _ ht.ne']
    exact hb.toSegment
  refine ⟨?_,ha.start.symm ▸ div_pos hx ht,ho,⟨C,hc.normalize⟩,hs.rescale t ht,hl⟩
  rw [ha.start]
  refine ⟨ha,hb.nonempty,(div_pos hx ht).le,(div_lt_one ht).mpr hb.lt,?_⟩
  rw [rescale_high, mul_one, mul_div_cancel₀ _ ht.ne']
  exact hb.high

end Positive

end RealPowers.Last.Landing
