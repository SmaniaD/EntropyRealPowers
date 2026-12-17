import EntropyRealPowers.DensityPeriods

/-!
# Density of hyperbolicity

This is the deduction of Theorem 1.2 from the interval consequence of
the speed estimate. The only input from the later sections is
`PeriodicInIntervals`. We first use it on the interval `(-aStar ℓ,-1)`.
On the two remaining open intervals an invariant interval or a fixed
point gives the required cycle.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ a b c : ℝ}

/-- If no attracting cycle occurs, any exception to repulsion is a
neutral parameter. This is where local finiteness enters the density
argument. -/
theorem neutral_of_not_repelling (hℓ : 1 < ℓ)
    (ha : ¬ AttractingParameter ℓ c) (hr : ¬ Repelling (family ℓ c)) :
    NeutralParameter ℓ c := by
  unfold Repelling at hr
  push Not at hr
  obtain ⟨p, n, hn, he, hd⟩ := hr
  rcases hd.eq_or_lt with h | h
  · exact ⟨n, hn, p, he, h⟩
  · exact (ha (Attracting.parameter (p := p) (n := n) ⟨hn, he, h⟩ hℓ)).elim

/-- In the central dynamical range an interval without attracting
parameters would have only countably many exceptions to repulsion.
The speed estimate then provides a periodic critical point there. -/
theorem exists_attracting_below_neg_one (hℓ : 1 < ℓ) (h : PeriodicInIntervals ℓ)
    (ha : -aStar ℓ < a) (hab : a < b) (hb : b < -1) :
    ∃ c ∈ Ioo a b, AttractingParameter ℓ c := by
  by_contra! hnone
  have he : {c ∈ Ioo a b | ¬ Repelling (family ℓ c)}.Countable :=
    (neutral_countable hℓ).mono fun c hc ↦ neutral_of_not_repelling hℓ (hnone c hc.1) hc.2
  obtain ⟨c, hc, hp⟩ := h a b ha hab hb he
  exact hnone c hc (hp.attracting hℓ)

/-- At the two joining parameters the critical point is periodic. -/
theorem attracting_neg_one (hℓ : 1 < ℓ) : AttractingParameter ℓ (-1) := by
  apply CriticalPeriodic.attracting _ hℓ
  refine ⟨2, by decide, ?_⟩
  rw [show 2 = 1+1 by rfl, iterate_succ_apply, iterate_one, family_zero hℓ]
  simp [family]

theorem attracting_zero (hℓ : 1 < ℓ) : AttractingParameter ℓ 0 :=
  CriticalPeriodic.attracting ⟨1, by decide, family_zero hℓ 0⟩ hℓ

/-- For −1 < c < 0 the even orbit of zero decreases to a fixed
point of the second iterate, whose multiplier has modulus at most one.
The absence of neutral cycles makes the inequality strict. -/
theorem attracting_of_neg_one_le (hℓ : 1 < ℓ) (hc : -1 ≤ c) (hc' : c < 0)
    (hne : ¬ NeutralParameter ℓ c) : AttractingParameter ℓ c := by
  rcases hc.eq_or_lt with rfl | hlt
  · exact attracting_neg_one hℓ
  obtain ⟨_,p,_,hp,hd,ht⟩ := negative_critical_limit hℓ hlt hc'
  have hder := hd.lt_of_ne fun he ↦ hne ⟨2,by decide,p,hp,he⟩
  exact ⟨p,2,⟨by decide,hp,hder⟩,mem_basin_of_iterate_limit (continuous_family hℓ c)
    (by decide : 0 < 2) ⟨0,rfl⟩ ht⟩

theorem attracting_of_pos (hℓ : 1 < ℓ) (hc : 0 < c) (hc' : c < cPlus ℓ) :
    AttractingParameter ℓ c := by
  obtain ⟨_,p,_,he,hd,ht⟩ := positive_critical_limit hℓ hc hc'
  exact ⟨p,1,⟨by decide,he,by rwa [iterate_one]⟩,
    mem_basin_of_iterate_limit (continuous_family hℓ c) Nat.one_pos ⟨0,rfl⟩
      (by rwa [iterate_one])⟩

theorem exists_non_neutral (hℓ : 1 < ℓ) (hab : a < b) :
    ∃ c ∈ Ioo a b, ¬ NeutralParameter ℓ c := by
  by_contra! h
  have hc : (Ioo a b).Countable := (neutral_countable hℓ).mono fun _ hc ↦ h _ hc
  have hzero := hc.measure_zero MeasureTheory.volume
  rw [Real.volume_Ioo] at hzero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hzero

/-- Every open interval of positive length between the endpoints
contains an attracting parameter. -/
theorem exists_attracting_between (hℓ : 1 < ℓ) (h : PeriodicInIntervals ℓ)
    (ha : -aStar ℓ ≤ a) (hab : a < b) (hb : b ≤ cPlus ℓ) :
    ∃ c ∈ Ioo a b, AttractingParameter ℓ c := by
  rcases lt_or_ge a (-1) with hleft | hleft
  · obtain ⟨v, hav, hv⟩ := exists_between (lt_min hab hleft)
    obtain ⟨u, hau, huv⟩ := exists_between hav
    obtain ⟨c, hc, hp⟩ := exists_attracting_below_neg_one hℓ h
      (ha.trans_lt hau) huv (lt_min_iff.mp hv).2
    exact ⟨c, ⟨hau.trans hc.1, hc.2.trans (lt_min_iff.mp hv).1⟩, hp⟩
  rcases le_or_gt b 0 with hright | hright
  · obtain ⟨c, hc, hne⟩ := exists_non_neutral hℓ hab
    exact ⟨c, hc, attracting_of_neg_one_le hℓ (hleft.trans hc.1.le) (hc.2.trans_le hright) hne⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (max_lt hab hright)
    exact ⟨c, ⟨(max_lt_iff.mp hc).1, hc'⟩,
      attracting_of_pos hℓ (max_lt_iff.mp hc).2 (hc'.trans_le hb)⟩

theorem closure_attracting (hℓ : 1 < ℓ) (h : PeriodicInIntervals ℓ) :
    closure {c | AttractingParameter ℓ c} = Icc (-aStar ℓ) (cPlus ℓ) := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hc ↦ AttractingParameter.mem hc hℓ) isClosed_Icc
  intro c hc
  rw [mem_closure_iff]
  intro U hU hcU
  obtain ⟨l, u, hu, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hcU)
  have hgap : -aStar ℓ < cPlus ℓ := (neg_neg_of_pos (aStar_pos hℓ)).trans (cPlus_pos hℓ)
  have hab : max l (-aStar ℓ) < min u (cPlus ℓ) :=
    max_lt (lt_min (hu.1.trans hu.2) (hu.1.trans_le hc.2))
      (lt_min (hc.1.trans_lt hu.2) hgap)
  obtain ⟨d, hd, hd'⟩ := exists_attracting_between hℓ h (le_max_right _ _) hab (min_le_right _ _)
  exact ⟨d, hs ⟨(max_lt_iff.mp hd.1).1, (lt_min_iff.mp hd.2).1⟩, hd'⟩

theorem dense_attracting_relative (hℓ : 1 < ℓ) (h : PeriodicInIntervals ℓ) :
    Dense {c : Icc (-aStar ℓ) (cPlus ℓ) | AttractingParameter ℓ c} := by
  intro c
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_mono (s := {d | AttractingParameter ℓ d}) _ (show (c : ℝ) ∈ _ by
    rw [closure_attracting hℓ h]
    exact c.property)
  exact fun d hd ↦ ⟨⟨d, AttractingParameter.mem hd hℓ⟩, hd, rfl⟩

theorem dense_hyperbolic (hℓ : 1 < ℓ) (h : PeriodicInIntervals ℓ) :
    Dense {c | Hyperbolic ℓ c} := by
  intro c
  by_cases hc : c ∈ Icc (-aStar ℓ) (cPlus ℓ)
  · rw [← closure_attracting hℓ h] at hc
    exact closure_mono (fun _ hx ↦ Or.inl hx) hc
  · exact subset_closure (Or.inr ((escaping_iff_not_mem hℓ c).mpr hc))

/-- The full statement of Theorem 1.2. In the last two fields the constants
of uniform expansion can depend on the parameter and the exponent. -/
structure DensityOfHyperbolicity (ℓ : ℝ) : Prop where
  attracting_open :
    IsOpen {c : Icc (-aStar ℓ) (cPlus ℓ) | AttractingParameter ℓ c}
  attracting_dense :
    Dense {c : Icc (-aStar ℓ) (cPlus ℓ) | AttractingParameter ℓ c}
  hyperbolic_open : IsOpen {c | Hyperbolic ℓ c}
  hyperbolic_dense : Dense {c | Hyperbolic ℓ c}
  expansion_outside_basin : ∀ (c p : ℝ) (n : ℕ), Attracting (family ℓ c) p n →
    UniformExpansion (family ℓ c) (K ℓ c \ basin (family ℓ c) p)
  expansion_escape : ∀ c, EscapingParameter ℓ c → UniformExpansion (family ℓ c) (K ℓ c)

/-- Theorem 1.2, deduced from the interval consequence of Theorem 1.4.
The analytic and dynamical arguments above require no hypothesis about
the speed of preimages outside `(-aStar ℓ,-1)`. -/
theorem density_of_hyperbolicity_of_periodicInIntervals (hℓ : 1 < ℓ) (h : PeriodicInIntervals ℓ) :
    DensityOfHyperbolicity ℓ where
  attracting_open := (isOpen_attracting hℓ).preimage continuous_subtypeVal
  attracting_dense := dense_attracting_relative hℓ h
  hyperbolic_open := isOpen_hyperbolic hℓ
  hyperbolic_dense := dense_hyperbolic hℓ h
  expansion_outside_basin := fun _ _ _ hp ↦ hp.expansion hℓ
  expansion_escape := fun _ he ↦ he.expansion hℓ

end RealPowers
