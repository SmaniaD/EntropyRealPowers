import EntropyRealPowers.PartnerRecursion

/-!
# The interval between the two inverse images of the partner

We now pass to the limit of the finite intervals constructed in
`PartnerRecursion`. The signed inverse is defined on the whole closed
interval. At the endpoints we first obtain weak inequalities for the
intermediate points. Equality forces the terminal point to belong to
the orbit of the partner, whose minimum is the partner itself.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {C : Word} {y t u v x : ℝ} {i : ℕ}

namespace NegativeCycle

variable (h : D.NegativeCycle C y)
include h

/-- The b of Section 11, in the chosen unit, is the limit of the
positive signed arguments. -/
theorem arguments_tendsto : Tendsto (fun i ↦ (D.turnPoint C y i)^D.α)
    atTop (𝓝 ((D.partner C y)^D.α)) :=
  h.stages_tendsto.rpow_const (Or.inr D.α_pos.le)

theorem arguments_increase : StrictMono (fun i ↦ (D.turnPoint C y i)^D.α) :=
  fun i _ hi ↦ Real.rpow_lt_rpow (h.turnPoint_pos i).le (h.stages_increase hi) D.α_pos

theorem argument_pos : 0 < (D.partner C y)^D.α :=
  Real.rpow_pos_of_pos h.partner_pos _

theorem root_lt : y^D.α < (D.partner C y)^D.α :=
  Real.rpow_lt_rpow h.pos.le h.lt_partner D.α_pos

theorem partner_fixed : D.g (flipLast C) (D.partner C y) = D.partner C y := by
  have hg := ((D.g_continuous (flipLast C)).continuousAt
    (x := D.partner C y)).tendsto.comp h.stages_tendsto
  apply tendsto_nhds_unique hg
  simpa only [comp_def, turnPoint_succ] using h.stages_tendsto.comp (tendsto_add_atTop_nat 1)

theorem partner_left : D.G C (-((D.partner C y)^D.α)) = D.partner C y := by
  rw [D.G_neg_root h.nonempty, h.partner_fixed]

/-- For a given argument u in the closed interval, multiply by the
ratio of the current radius to the limiting radius. This works at
both endpoints and at zero. -/
theorem signed_closed (hu : |u| ≤ (D.partner C y)^D.α) :
    D.SignedDomain C u ∧ ∀ j, 0 < j → j < C.length →
      D.partner C y ≤ D.f^[j] (D.G C u) := by
  let b := (D.partner C y)^D.α
  let v := fun i ↦ u*(D.turnPoint C y i)^D.α/b
  have hb : 0 < b := h.argument_pos
  have hv : Tendsto v atTop (𝓝 u) := by
    have h' := (h.arguments_tendsto.const_mul u).div_const b
    rwa [show u*(D.partner C y)^D.α/b = u from mul_div_cancel_right₀ _ hb.ne'] at h'
  have hv' (i : ℕ) : |v i| ≤ (D.turnPoint C y i)^D.α := by
    have hi := Real.rpow_pos_of_pos (h.turnPoint_pos i) D.α
    rw [show v i = u*(D.turnPoint C y i)^D.α/b from rfl, abs_div, abs_mul,
      abs_of_pos hb, abs_of_pos hi, div_le_iff₀ hb, mul_comm _ b]
    exact mul_le_mul_of_nonneg_right hu hi.le
  constructor
  · apply signed_domain_limit h.pos hv
    apply Eventually.frequently
    exact Eventually.of_forall fun i ↦ ⟨(h.stage_signed (hv' i)).1, fun j hj hjc ↦
      (h.stages i).1.trans ((h.stage_signed (hv' i)).2 j hj hjc).le⟩
  · intro j hj hjc
    apply le_of_tendsto_of_tendsto h.stages_tendsto
      ((((D.continuous.iterate j).comp (D.G_continuous C)).continuousAt
        (x := u)).tendsto.comp hv)
    exact Eventually.of_forall fun i ↦ ((h.stage_signed (hv' i)).2 j hj hjc).le

theorem signed_at_partner : D.SignedDomain C ((D.partner C y)^D.α) :=
  (h.signed_closed (abs_of_pos h.argument_pos).le).1

theorem signed_opposite : D.SignedDomain C (-((D.partner C y)^D.α)) :=
  (h.signed_closed (by rw [abs_neg, abs_of_pos h.argument_pos])).1

theorem partner_segment : D.Segment (flipLast C) (D.partner C y) (D.partner C y) :=
  ⟨(D.signedDomain_neg_root h.nonempty h.partner_pos).mp h.signed_opposite,
    h.partner_fixed⟩

theorem partner_periodic : IsPeriodicPt D.f C.length (D.partner C y) := by
  simpa using! h.partner_segment.iterate

theorem partner_weak (hi : 0 < i) (hic : i < C.length) :
    D.partner C y ≤ D.f^[i] (D.partner C y) := by
  have hh := (h.signed_closed (u := -((D.partner C y)^D.α))
    (by rw [abs_neg, abs_of_pos h.argument_pos])).2 i hi hic
  rwa [h.partner_left] at hh

/-- The return at the partner may be a multiple of the least period. -/
theorem partner_cycle :
    ∃ N : Word, ∃ j : ℕ, D.Cycle N (D.partner C y) ∧ 0 < j ∧ flipLast C = turns N j := by
  apply h.partner_segment.turns_of_minimum (flipLast_ne_nil.mpr h.nonempty)
  rw [flipLast_length]
  exact fun _ ↦ h.partner_weak

theorem partner_minimum (i : ℕ) : D.partner C y ≤ D.f^[i] (D.partner C y) := by
  obtain ⟨_,_,hc,_⟩ := h.partner_cycle
  exact hc.minimum i

/-- If the terminal value is strictly below the partner, all
intermediate points are strictly above it. -/
theorem signed_interior (hu : |u| < (D.partner C y)^D.α) :
    D.SignedDomain C u ∧ D.High (D.G C u) C.length (D.partner C y) := by
  obtain ⟨hd,hh⟩ := h.signed_closed hu.le
  refine ⟨hd, fun j hj hjc ↦ (hh j hj hjc).lt_of_ne ?_⟩
  intro he
  have hle := h.partner_minimum (C.length-j)
  rw [image_of_intermediate hd.iterate hjc.le he.symm] at hle
  have hlt := Real.rpow_lt_rpow (abs_nonneg _) hu (order_pos D.order)
  rw [root_pow D.order h.partner_pos.le] at hlt
  exact hlt.not_ge hle

theorem partner_domain : D.Domain C (D.partner C y) :=
  (D.signedDomain_root h.nonempty h.partner_pos).mp h.signed_at_partner

/-- The left endpoint of the return interval lies below the
minimum. The right endpoint is the partner itself. -/
theorem left_lt : D.G C ((D.partner C y)^D.α) < y :=
  (h.G_decreases h.signed h.signed_at_partner h.root_lt).trans_eq h.fixed

theorem left_segment :
    D.Segment C (D.G C ((D.partner C y)^D.α)) (D.partner C y) :=
  ⟨h.partner_domain, (D.G_root h.nonempty _).symm⟩

theorem signed_range (hx : x ∈ Icc (D.G C ((D.partner C y)^D.α)) (D.partner C y)) :
    ∃ u, |u| ≤ (D.partner C y)^D.α ∧ D.G C u = x := by
  have hx' : x ∈ Icc (D.G C ((D.partner C y)^D.α)) (D.G C (-((D.partner C y)^D.α))) :=
    h.partner_left.symm ▸ hx
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' (neg_le_self h.argument_pos.le)
    (D.G_continuous C).continuousOn hx'
  exact ⟨u,abs_le.mpr hu,he⟩

/-- Every image is between zero and the partner. -/
theorem return_mem (hx : x ∈ Icc (D.G C ((D.partner C y)^D.α)) (D.partner C y)) :
    D.f^[C.length] x ∈ Icc 0 (D.partner C y) := by
  obtain ⟨u,hu,rfl⟩ := h.signed_range hx
  have hp := Real.rpow_le_rpow (abs_nonneg _) hu (order_pos D.order).le
  rw [root_pow D.order h.partner_pos.le] at hp
  rw [(h.signed_closed hu).1.iterate]
  exact ⟨Real.rpow_nonneg (abs_nonneg _) _,hp⟩

theorem intermediate_ge (hx : x ∈ Icc (D.G C ((D.partner C y)^D.α)) (D.partner C y))
    (hi : 0 < i) (hic : i < C.length) :
    D.partner C y ≤ D.f^[i] x := by
  obtain ⟨u,hu,rfl⟩ := h.signed_range hx
  exact (h.signed_closed hu).2 i hi hic

theorem intermediate_high
    (hx : x ∈ Icc (D.G C ((D.partner C y)^D.α)) (D.partner C y))
    (hlt : D.f^[C.length] x < D.partner C y) :
    D.High x C.length (D.partner C y) := by
  intro i hi hic
  apply (h.intermediate_ge hx hi hic).lt_of_ne
  intro he
  have hle := h.partner_minimum (C.length-i)
  rw [image_of_intermediate (y := D.f^[C.length] x) rfl hic.le he.symm] at hle
  exact hlt.not_ge hle

/-- The return covers the whole indicated interval. To obtain z
take the preimage at the nonnegative signed argument z^α. -/
theorem return_image :
    D.f^[C.length] '' Icc (D.G C ((D.partner C y)^D.α)) (D.partner C y) =
      Icc 0 (D.partner C y) := by
  apply Set.Subset.antisymm
  · exact image_subset_iff.mpr fun _ hx ↦ h.return_mem hx
  intro z hz
  have hz' := Real.rpow_le_rpow hz.1 hz.2 D.α_pos.le
  have hn := Real.rpow_nonneg hz.1 D.α
  have hs := (h.signed_closed (u := z^D.α) (by rwa [abs_of_nonneg hn])).1
  refine ⟨D.G C (z^D.α), ⟨h.G_decreases.antitoneOn hs h.signed_at_partner hz', ?_⟩, ?_⟩
  · apply le_trans _ h.partner_left.le
    exact h.G_decreases.antitoneOn h.signed_opposite hs
      ((neg_nonpos.mpr h.argument_pos.le).trans hn)
  · rw [hs.iterate, abs_of_nonneg hn, root_pow D.order hz.1]

theorem domain_pair (ht : 0 < t) (ht' : t ≤ D.partner C y) :
    D.Domain C t ∧ D.Domain (flipLast C) t := by
  have hr := Real.rpow_le_rpow ht.le ht' D.α_pos.le
  have hn := Real.rpow_pos_of_pos ht D.α
  rw [← D.signedDomain_root h.nonempty ht, ← D.signedDomain_neg_root h.nonempty ht]
  exact ⟨(h.signed_closed (by rwa [abs_of_pos hn])).1,
    (h.signed_closed (by rwa [abs_neg, abs_of_pos hn])).1⟩

theorem high_pair (ht : 0 < t) (ht' : t < D.partner C y) :
    D.High (D.g C t) C.length (D.partner C y) ∧
      D.High (D.g (flipLast C) t) C.length (D.partner C y) := by
  have hr := Real.rpow_lt_rpow ht.le ht' D.α_pos
  have hn := Real.rpow_pos_of_pos ht D.α
  rw [← D.G_root h.nonempty, ← D.G_neg_root h.nonempty]
  exact ⟨(h.signed_interior (by rwa [abs_of_pos hn])).2,
    (h.signed_interior (by rwa [abs_neg, abs_of_pos hn])).2⟩

theorem return_lt (hx : x ∈ Ioo (D.G C ((D.partner C y)^D.α)) (D.partner C y)) :
    D.f^[C.length] x < D.partner C y := by
  obtain ⟨u,hu,rfl⟩ := h.signed_range (Ioo_subset_Icc_self hx)
  have hlu : |u| < (D.partner C y)^D.α := by
    apply hu.lt_of_ne
    intro he
    rcases le_total 0 u with hp | hp
    · rw [abs_of_nonneg hp] at he
      exact hx.1.ne (congrArg (D.G C) he.symm)
    · rw [abs_of_nonpos hp] at he
      exact hx.2.ne ((congrArg (D.G C) (show u = -((D.partner C y)^D.α) by linarith)).trans h.partner_left)
  rw [(h.signed_closed hu).1.iterate]
  have hl := Real.rpow_lt_rpow (abs_nonneg _) hlu (order_pos D.order)
  rwa [root_pow D.order h.partner_pos.le] at hl

theorem high_inside (hx : x ∈ Ioo (D.G C ((D.partner C y)^D.α)) (D.partner C y)) :
    D.High x C.length (D.partner C y) :=
  h.intermediate_high (Ioo_subset_Icc_self hx) (h.return_lt hx)

theorem cycle_high : D.High y C.length (D.partner C y) :=
  h.high_inside ⟨h.left_lt,h.lt_partner⟩

theorem cycle_avoids (i : ℕ) : D.f^[i] y ∉ Ioo y (D.partner C y) := by
  rw [← h.periodic.iterate_mod_apply]
  by_cases hi : i%C.length = 0
  · simp [hi]
  · exact fun hx ↦ (h.cycle_high _ (Nat.pos_of_ne_zero hi)
      (Nat.mod_lt _ h.length_pos)).not_ge hx.2.le

/-- The partner is the first fixed point above y of the increasing
inverse. Each half-open interval between successive stages maps into
the next one. -/
theorem flip_larger (ht : y ≤ t) (ht' : t < D.partner C y) : t < D.g (flipLast C) t := by
  have he : ∃ i, t < D.turnPoint C y i :=
    (h.stages_tendsto.eventually (lt_mem_nhds ht')).exists
  obtain ⟨j,hj,hj'⟩ : ∃ j, t < D.turnPoint C y (j+1) ∧ D.turnPoint C y j ≤ t := by
    have h₀ := Nat.find_spec he
    have h₁ (j : ℕ) := Nat.find_min (m := j) he
    cases hi : Nat.find he with
    | zero =>
      rw [hi, turnPoint_zero] at h₀
      exact (ht.not_gt h₀).elim
    | succ j =>
      rw [hi] at h₀ h₁
      exact ⟨j,h₀,le_of_not_gt (h₁ j (Nat.lt_succ_self j))⟩
  rw [turnPoint_succ] at hj
  exact hj.trans_le (h.flip_increases.monotoneOn (h.stage_flip j)
    (h.domain_pair (h.pos.trans_le ht) ht'.le).2 hj')

theorem flip_lt_partner (ht : 0 < t) (ht' : t < D.partner C y) :
    D.g (flipLast C) t < D.partner C y :=
  (h.flip_increases (h.domain_pair ht ht'.le).2 h.partner_segment.domain ht').trans_eq
    h.partner_fixed

end NegativeCycle

end Model

end RealPowers
