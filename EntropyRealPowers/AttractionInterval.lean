import EntropyRealPowers.Expansion

/-!
# A critical point in the basin of a nonrepelling fixed point

There is one argument for both the attracting and the neutral case.
For a map with negative Schwarzian on its regular set, choose the side
of the fixed point `p` on which the tangent to `|f'|^(-1/2)` is nondecreasing
as one moves away from `p`. Up to the first critical point on this side
the derivative is positive and strictly less than one. The mean value
theorem shows that this first critical point is attracted to `p`.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Attraction

variable {f : ℝ → ℝ} {p q y : ℝ}

/-- If the map always moves a point strictly towards `p` without passing
it, iteration from the outer endpoint converges to `p`. -/
theorem tendsto_of_between (hf : Continuous f) (hp : f p = p)
    (h : ∀ z ∈ uIcc p q, z ≠ p → f z ∈ uIoo p z) :
    Tendsto (fun k : ℕ ↦ f^[k] q) atTop (𝓝 p) := by
  have hw (z : ℝ) (hz : z ∈ uIcc p q) : f z ∈ uIcc p z := by
    by_cases he : z = p
    · rw [he, hp]
      exact left_mem_uIcc
    · exact uIoo_subset_uIcc_self (h z hz he)
  have hi : MapsTo f (uIcc p q) (uIcc p q) :=
    fun z hz ↦ uIcc_subset_uIcc_left hz (hw z hz)
  have hk (k : ℕ) : f^[k] q ∈ uIcc p q := hi.iterate k right_mem_uIcc
  have hlim : ∃ z : ℝ, Tendsto (fun k : ℕ ↦ f^[k] q) atTop (𝓝 z) := by
    rcases le_total p q with hle | hle
    · have h₁ (k : ℕ) : p ≤ f^[k] q := by
        have ht := hk k
        rw [uIcc_of_le hle] at ht
        exact ht.1
      refine ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le ?_) ?_⟩
      · intro k
        have ht := hw _ (hk k)
        rw [uIcc_of_le (h₁ k)] at ht
        rw [iterate_succ_apply']
        exact ht.2
      · exact ⟨p, by rintro _ ⟨k, rfl⟩; exact h₁ k⟩
    · have h₁ (k : ℕ) : f^[k] q ≤ p := by
        have ht := hk k
        rw [uIcc_of_ge hle] at ht
        exact ht.2
      refine ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ ?_) ?_⟩
      · intro k
        have ht := hw _ (hk k)
        rw [uIcc_of_ge (h₁ k)] at ht
        rw [iterate_succ_apply']
        exact ht.1
      · exact ⟨p, by rintro _ ⟨k, rfl⟩; exact h₁ k⟩
  obtain ⟨z, hz⟩ := hlim
  have hin : z ∈ uIcc p q :=
    isCompact_uIcc.isClosed.mem_of_tendsto hz (Eventually.of_forall hk)
  have hshift : Tendsto (fun k : ℕ ↦ f (f^[k] q)) atTop (𝓝 z) := by
    simpa only [comp_def, iterate_succ_apply'] using hz.comp (tendsto_add_atTop_nat 1)
  have he : f z = z := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hz) hshift
  have he' : z = p := by
    by_contra hn
    have h' := h z hin hn
    rw [he] at h'
    exact right_notMem_uIoo h'
  rwa [he'] at hz

/-- A first critical point is obtained by minimizing the distance to `p`.
The set of candidates is closed since the derivative is continuous. -/
theorem exists_first_critical (hd : Continuous (deriv f))
    (h : ∃ z ∈ uIcc p q, deriv f z = 0) :
    ∃ z ∈ uIcc p q, deriv f z = 0 ∧ ∀ t ∈ uIoo p z, deriv f t ≠ 0 := by
  have hc := (isCompact_uIcc (a := p) (b := q)).inter_right (isClosed_eq hd
    (continuous_const (y := (0 : ℝ))))
  obtain ⟨z, ⟨hz, he⟩, hmin⟩ := hc.exists_isMinOn h (continuous_id.sub continuous_const).abs.continuousOn
  refine ⟨z, hz, he, ?_⟩
  intro t ht ht'
  have hs : |z - p| ≤ |t - p| := hmin ⟨uIcc_subset_uIcc_left hz (uIoo_subset_uIcc_self ht), ht'⟩
  rcases le_total p z with hle | hle
  · rw [uIoo_of_le hle] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_pos (sub_pos.mpr ht.1)] at hs
    linarith [ht.2]
  · rw [uIoo_of_ge hle] at ht
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_neg (sub_neg.mpr ht.2)] at hs
    linarith [ht.1]

/-- The segment up to an interior point only adds the endpoint `p`. -/
theorem interior_segment {t z w : ℝ} (hz : z ∈ uIcc p q) (ht : t ∈ uIoo p z)
    (hw : w ∈ uIcc p t) : w = p ∨ w ∈ uIoo p q := by
  by_cases he : w = p
  · exact Or.inl he
  right
  rcases mem_uIcc.mp hz with h | h
  · rw [uIoo_of_le h.1] at ht
    rw [uIcc_of_le ht.1.le] at hw
    rw [uIoo_of_le (h.1.trans h.2)]
    exact ⟨lt_of_le_of_ne hw.1 (Ne.symm he), hw.2.trans_lt (ht.2.trans_le h.2)⟩
  · rw [uIoo_of_ge h.2] at ht
    rw [uIcc_of_ge ht.2.le] at hw
    rw [uIoo_of_ge (h.1.trans h.2)]
    exact ⟨h.1.trans_lt (ht.1.trans_le hw.1), lt_of_le_of_ne hw.2 he⟩

/-- The tangent estimate gives convergence on a whole one-sided interval.
A critical point at its outer endpoint is permitted. -/
theorem attracted_before_critical (hf : Differentiable ℝ f) (hd : Continuous (deriv f))
    (hs : ∀ t, deriv f t ≠ 0 → ContDiffAt ℝ 3 f t ∧ schwarzian f t < 0)
    (hp : f p = p) (hp' : 0 < deriv f p) (hp'' : deriv f p ≤ 1)
    (hdir : 0 ≤ deriv (inverseRootDeriv f) p * (q - p))
    (hreg : ∀ t ∈ uIoo p q, deriv f t ≠ 0) :
    Tendsto (fun k : ℕ ↦ f^[k] q) atTop (𝓝 p) := by
  apply tendsto_of_between hf.continuous hp
  intro z hz hne
  obtain ⟨t, ht, he⟩ := exists_deriv_between hne hf.continuous.continuousOn hf.differentiableOn
  have ht' := uIoo_subset_uIcc_self ht
  have hne' : t ≠ p := by rintro rfl; exact left_notMem_uIoo ht
  have hn (w : ℝ) (hw : w ∈ uIcc p t) : deriv f w ≠ 0 := by
    rcases interior_segment hz ht hw with heq | hw'
    · exact heq ▸ hp'.ne'
    · exact hreg w hw'
  have hpos : 0 < deriv f t :=
    pos_of_mul_pos_left (Expansion.deriv_mul_pos isPreconnected_uIcc hd.continuousOn hn
      right_mem_uIcc left_mem_uIcc) hp'.le
  have hlt := abs_deriv_lt_of_schwarzian (f := f) hne'
    (fun w hw ↦ ⟨(hs _ (hn _ hw)).1, hn _ hw, (hs _ (hn _ hw)).2⟩)
    (Expansion.slope_side hdir (uIcc_subset_uIcc_left hz ht'))
  rw [abs_of_pos hp', abs_of_pos hpos] at hlt
  rw [hp] at he
  rcases lt_or_gt_of_ne hne with hl | hr
  · rw [uIoo_of_gt hl]
    have hn' := sub_neg.mpr hl
    exact ⟨by linarith [mul_lt_mul_of_neg_right (hlt.trans_le hp'') hn'],
      by linarith [mul_neg_of_pos_of_neg hpos hn']⟩
  · rw [uIoo_of_lt hr]
    have hp₁ := sub_pos.mpr hr
    exact ⟨by linarith [mul_pos hpos hp₁],
      by linarith [mul_lt_mul_of_pos_right (hlt.trans_le hp'') hp₁]⟩

/-- A one-sided basin cannot extend indefinitely for a map with escaping
tails. The first critical point on that side belongs to the basin. -/
theorem exists_critical_attracted (hf : Differentiable ℝ f) (hd : Continuous (deriv f))
    (hs : ∀ t, deriv f t ≠ 0 → ContDiffAt ℝ 3 f t ∧ schwarzian f t < 0)
    (hp : f p = p) (hp' : 0 ≤ deriv f p) (hp'' : deriv f p ≤ 1)
    (R : ℝ) (hR : ∀ t, R ≤ |t| → ¬ Tendsto (fun k : ℕ ↦ f^[k] t) atTop (𝓝 p)) :
    ∃ z : ℝ, deriv f z = 0 ∧ Tendsto (fun k : ℕ ↦ f^[k] z) atTop (𝓝 p) := by
  rcases hp'.eq_or_lt with he | hpos
  · refine ⟨p, he.symm, ?_⟩
    have he' : IsFixedPt f p := hp
    simpa only [show (fun k : ℕ ↦ f^[k] p) = fun _ : ℕ ↦ p from
      funext fun k ↦ (he'.iterate k).eq] using (tendsto_const_nhds (x := p) (f := atTop (α := ℕ)))
  obtain ⟨q, hq, hdir⟩ :
      ∃ q, R ≤ |q| ∧ 0 ≤ deriv (inverseRootDeriv f) p * (q - p) := by
    rcases le_total 0 (deriv (inverseRootDeriv f) p) with h | h
    · exact ⟨max p R, (le_max_right _ _).trans (le_abs_self _),
        mul_nonneg h (sub_nonneg.mpr (le_max_left _ _))⟩
    · exact ⟨min p (-R), by linarith [min_le_right p (-R), neg_le_abs (min p (-R))],
        mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (min_le_left _ _))⟩
  have hex : ∃ z ∈ uIcc p q, deriv f z = 0 := by
    by_contra! h
    exact hR q hq (attracted_before_critical hf hd hs hp hpos hp'' hdir
      (fun z hz ↦ h z (uIoo_subset_uIcc_self hz)))
  obtain ⟨z, hz, hcrit, hreg⟩ := exists_first_critical hd hex
  exact ⟨z, hcrit, attracted_before_critical hf hd hs hp hpos hp''
    (Expansion.slope_side hdir hz) hreg⟩

end Attraction

end RealPowers
