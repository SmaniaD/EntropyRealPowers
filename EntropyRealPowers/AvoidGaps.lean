import EntropyRealPowers.DistortionInverse

/-!
# Gaps in the avoiding set

The absence of intervals gives a gap at every fixed positive scale.
Compactness makes that gap uniform in the position of the interval.
We then pull the gap back using the relative displacement estimate.
The result applies even to intervals much smaller than the original
scale.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Avoidance

variable {ℓ c e x y a b : ℝ}

/-- At one fixed scale the gap can be chosen uniformly. Otherwise a
sequence of intervals with gaps tending to zero has a limit interval
contained in the closed set. -/
theorem uniform_gap {X : Set ℝ} (hX : IsClosed X)
    (hg : ∀ a b : ℝ, a < b → ¬ Icc a b ⊆ X) {r : ℝ} (hr : 0 < r) (B : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ u ∈ Icc 0 B, ∀ v ∈ Icc 0 B, r ≤ |v-u| →
      ∃ z ∈ uIcc u v, ∀ w ∈ X, γ ≤ |w-z| := by
  by_contra! h
  choose u hu v hv hgap hclose using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
  have hK : IsCompact (Icc 0 B ×ˢ Icc 0 B) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨s,t⟩, _, φ, hφ, hlim⟩ := hK.tendsto_subseq
    (x := fun n ↦ (u n, v n)) (fun n ↦ ⟨hu n, hv n⟩)
  have hs : Tendsto (u ∘ φ) atTop (𝓝 s) := continuous_fst.continuousAt.tendsto.comp hlim
  have ht : Tendsto (v ∘ φ) atTop (𝓝 t) := continuous_snd.continuousAt.tendsto.comp hlim
  have hst : min s t < max s t := by
    apply sub_pos.mp
    rw [max_sub_min_eq_abs]
    exact hr.trans_le (ge_of_tendsto (ht.sub hs).abs (Eventually.of_forall fun i ↦ hgap _))
  obtain ⟨l, hl, hl'⟩ := exists_between hst
  obtain ⟨q, hq, hq'⟩ := exists_between hl'
  apply hg l q hq
  intro z hz
  by_contra hn
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hX.isOpen_compl z hn
  have hsmall : Tendsto (fun i ↦ 1 / ((φ i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨i, hi, hi', hi''⟩ := ((hsmall.eventually_lt_const hρ).and
    (((hs.min ht).eventually_lt_const (hl.trans_le hz.1)).and
      ((hs.max ht).eventually_const_lt (hz.2.trans_lt hq')))).exists
  obtain ⟨w, hw, hw'⟩ := hclose (φ i) z ⟨hi'.le, hi''.le⟩
  exact (hball (show w ∈ Metric.ball z ρ by
    rw [Metric.mem_ball, Real.dist_eq]; exact hw'.trans hi)) hw

/-- Either side of the center can be used. We keep a side with at
least half the length of the original interval. -/
theorem split_gap {X : Set ℝ} {z d : ℝ} (hz : z ∈ Icc a b)
    (hd' : d ≤ (b-a)/2)
    (hg : ∀ w ∈ X, w ∈ Icc a b → d ≤ |w-z|) :
    ∃ l u, a ≤ l ∧ u ≤ b ∧ u-l = d ∧
      ∀ w ∈ X, w ∈ Icc a b → w ≤ l ∨ u ≤ w := by
  rcases le_total z ((a+b)/2) with h | h
  · refine ⟨z, z+d, hz.1, by linarith, by ring, ?_⟩
    intro w hw hw'
    rcases le_or_gt w z with hle | hgt
    · exact Or.inl hle
    have hdist := hg w hw hw'
    rw [abs_of_pos (sub_pos.mpr hgt)] at hdist
    exact Or.inr (by linarith)
  · refine ⟨z-d, z, by linarith, hz.2, by ring, ?_⟩
    intro w hw hw'
    rcases le_or_gt z w with hle | hgt
    · exact Or.inr hle
    have hdist := hg w hw hw'
    rw [abs_of_neg (sub_neg.mpr hgt)] at hdist
    exact Or.inl (by linarith)

/-- A relative gap means that after removing a fixed fraction of any
nondegenerate interval we still cover the part of `X` inside that interval
by its two remaining closed pieces. -/
def HasRelativeGaps (X : Set ℝ) (B : ℝ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ a b : ℝ, a < b → Icc a b ⊆ Icc 0 B →
    ∃ l u, a ≤ l ∧ u ≤ b ∧ u-l = θ * (b-a) ∧
      ∀ w ∈ X, w ∈ Icc a b → w ≤ l ∨ u ≤ w

/-- Pull back a gap at the first time the image of the interval spans
the margin. The inverse image of its center has a neighborhood, of size
proportional to the original interval, disjoint from the avoiding set. -/
theorem relative_gaps (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : e ∈ Ioo 0 (M ℓ c)) :
    HasRelativeGaps (AvoidsBelow ℓ c e) (M ℓ c) := by
  obtain ⟨D⟩ := decay_exists hℓ hr he.1
  obtain ⟨γ, hγ, hg⟩ := uniform_gap (avoidsBelow_compact hℓ c e).isClosed
    (fun _ _ hab ↦ avoidsBelow_gap hℓ hc hr he hab) (margin_pos ℓ he.1) (M ℓ c)
  have hfac := mul_pos D.factor_pos (hc.M_pos hℓ)
  let θ := min (1/2) (γ / (D.factor * M ℓ c))
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos hγ hfac)
  have hθ' : θ ≤ 1/2 := min_le_left _ _
  refine ⟨θ, hθ, by linarith, ?_⟩
  intro a b hab hI
  have hsmall : θ * (b-a) ≤ (b-a)/2 := by
    linarith [mul_le_mul_of_nonneg_right hθ' (sub_pos.mpr hab).le]
  by_cases hmeet : ∃ x ∈ Icc a b, x ∈ AvoidsBelow ℓ c e
  · obtain ⟨x, hx, hx'⟩ := hmeet
    obtain ⟨k, hi, y, hy, hsep⟩ := separation_time hℓ hc hr he.1 hab hI hx'
    obtain ⟨t, ht, ht'⟩ := hg _ (hc.orbit hℓ (hI hx) k) _ (hc.orbit hℓ (hI hy) k) hsep
    have hseg := (isPreconnected_Icc.image _ ((continuous_T hℓ c).iterate k).continuousOn)
      |>.ordConnected.uIcc_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    obtain ⟨z, hz, rfl⟩ := hseg ht
    apply split_gap hz hsmall
    intro w hw hw'
    have hh := ht' _ ((avoidsBelow_invariant hℓ hc e).iterate k hw)
    have hb := D.relative_growth hℓ hc he.1 hab hI hi hz hw'
    calc
      _ ≤ γ / (D.factor * M ℓ c) * (b-a) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_pos.mpr hab).le
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hfac, mul_comm |w-z|]
        exact (mul_le_mul_of_nonneg_right hh (sub_pos.mpr hab).le).trans hb
  · apply split_gap (left_mem_Icc.mpr hab.le) hsmall
    exact fun w hw hw' ↦ (hmeet ⟨w, hw', hw⟩).elim

end Avoidance

end RealPowers
