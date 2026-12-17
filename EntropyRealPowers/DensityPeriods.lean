import EntropyRealPowers.DensityOpen
import EntropyRealPowers.ExpansionFormulas

/-!
# The least period and the period of a return

The statement of Theorem 1.2 uses the least period. In the proof we
often know only that an iterate fixes a point. The multiplier of the
iterate is a positive integer power of the multiplier for the least
period. We give the equivalences for all three kinds of cycles. We
also spell out the local finiteness assertion at exactly period n. For the two
parameter ranges above −1, monotonicity gives explicit limits of
the critical orbit.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {f : ℝ → ℝ} {p ℓ c : ℝ} {n : ℕ} {U : Set ℝ}

/-- The derivative at a return of positive length is a positive
integer power of the derivative at the least return. Only local
differentiability of the least return is needed. -/
theorem multiplier_power (hn : 0 < n) (hp : f^[n] p = p)
    (hf : DifferentiableAt ℝ (f^[minimalPeriod f p]) p) :
    ∃ k : ℕ, k ≠ 0 ∧
      |deriv (f^[n]) p| = |deriv (f^[minimalPeriod f p]) p| ^ k := by
  obtain ⟨k,hk⟩ := (show IsPeriodicPt f n p from hp).minimalPeriod_dvd
  refine ⟨k, fun h ↦ hn.ne' (by rw [hk,h,mul_zero]), ?_⟩
  rw [hk, iterate_mul, (hf.hasDerivAt.iterate p iterate_minimalPeriod k).deriv, abs_pow]

theorem Attracting.least (h : Attracting f p n) (hf : Differentiable ℝ f) :
    Attracting f p (minimalPeriod f p) := by
  have hp : IsPeriodicPt f n p := h.periodic
  refine ⟨hp.minimalPeriod_pos h.pos, iterate_minimalPeriod, ?_⟩
  obtain ⟨k,hk,he⟩ := multiplier_power h.pos h.periodic (hf.iterate _ _)
  exact (pow_lt_one_iff_of_nonneg (abs_nonneg _) hk).mp (he ▸ h.multiplier)

/-- The definition used in Theorem 1.2 is equivalent to using the
multiplier at the least period throughout. -/
theorem attractingParameter_iff_least (hℓ : 1 < ℓ) :
    AttractingParameter ℓ c ↔ ∃ p : ℝ,
      Attracting (family ℓ c) p (minimalPeriod (family ℓ c) p) ∧
      0 ∈ basin (family ℓ c) p := by
  constructor
  · rintro ⟨p,n,h,hb⟩
    exact ⟨p,h.least (family_differentiable hℓ c),hb⟩
  · rintro ⟨p,h,hb⟩
    exact ⟨p,_,h,hb⟩

theorem neutralParameter_iff_least (hℓ : 1 < ℓ) :
    NeutralParameter ℓ c ↔ ∃ p : ℝ, 0 < minimalPeriod (family ℓ c) p ∧
      |deriv ((family ℓ c)^[minimalPeriod (family ℓ c) p]) p| = 1 := by
  constructor
  · rintro ⟨n, hn, p, hp, hd⟩
    have hper : IsPeriodicPt (family ℓ c) n p := hp
    obtain ⟨k,hk,he⟩ := multiplier_power hn hp ((family_differentiable hℓ c).iterate _ _)
    exact ⟨p,hper.minimalPeriod_pos hn,
      (pow_eq_one_iff_of_nonneg (abs_nonneg _) hk).mp (he.symm.trans hd)⟩
  · rintro ⟨p,hp,hd⟩
    exact ⟨_,hp,p,iterate_minimalPeriod,hd⟩

theorem repelling_iff_least (hf : Differentiable ℝ f) :
    Repelling f ↔ ∀ p : ℝ, 0 < minimalPeriod f p →
      1 < |deriv (f^[minimalPeriod f p]) p| := by
  constructor
  · exact fun h p hp ↦ h p _ hp iterate_minimalPeriod
  · intro h p n hn hp
    obtain ⟨k,hk,he⟩ := multiplier_power hn hp (hf.iterate _ _)
    rw [he]
    exact one_lt_pow₀ (h p ((show IsPeriodicPt f n p from hp).minimalPeriod_pos hn)) hk

/-- In Section 4 the map need only be smooth along orbits contained
in the open set. We verify the same convention for those orbits. -/
theorem repellingOn_iff_least (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hd : ∀ z ∈ U, deriv f z ≠ 0) :
    RepellingOn f U ↔ ∀ p : ℝ, 0 < minimalPeriod f p →
      (∀ i < minimalPeriod f p, f^[i] p ∈ U) → 1 < |deriv (f^[minimalPeriod f p]) p| := by
  constructor
  · exact fun h p hp ↦ h p _ hp iterate_minimalPeriod
  · intro h p n hn hp hi
    have hper : IsPeriodicPt f n p := hp
    have hstay : ∀ i < minimalPeriod f p, f^[i] p ∈ U :=
      fun i hlt ↦ hi i (hlt.trans_le (hper.minimalPeriod_le hn))
    have hc : ContDiffAt ℝ 2 (f^[minimalPeriod f p]) p :=
      (Expansion.regular_iterate fun i hlt ↦
        ⟨hf.contDiffAt (ho.mem_nhds (hstay i hlt)),hd _ (hstay i hlt)⟩).1
    obtain ⟨k,hk,he⟩ := multiplier_power hn hp (hc.differentiableAt (by norm_num))
    rw [he]
    exact one_lt_pow₀ (h p (hper.minimalPeriod_pos hn) hstay) hk

/-- The projected multiple-root set used in Lemma 3.3 is closed.
In fact every point of the real line has a punctured neighborhood
disjoint from this set. -/
theorem Neutral.multiple_closed (hℓ : 1 < ℓ) (hn : 0 < n) :
    IsClosed (Neutral.multiple ℓ n) := by
  rw [isClosed_iff_frequently]
  intro c hc
  by_contra h
  exact Neutral.no_accumulation hℓ hn c (frequently_nhdsWithin_iff.mpr
    (hc.mono fun t ht ↦ ⟨ht, fun he ↦ h ((show t = c from he) ▸ ht)⟩))

theorem neutral_finite_exact_period (hℓ : 1 < ℓ) (hn : 0 < n)
    {L : Set ℝ} (hL : IsCompact L) :
    {c ∈ L | ∃ p : ℝ, minimalPeriod (family ℓ c) p = n ∧
      |deriv ((family ℓ c)^[n]) p| = 1}.Finite := by
  apply (neutral_finite_on_compact hℓ hn hL).subset
  rintro c ⟨hc,p,hp,hd⟩
  exact ⟨hc,p,hp ▸ (isPeriodicPt_minimalPeriod (family ℓ c) p),hd⟩

/-- On a closed interval with increasing dynamics, the iterates of
the right endpoint decrease strictly if its first image is smaller.
The secant slopes between the limit and the orbit lie in [0,1]. -/
theorem decreasing_endpoint {a b : ℝ} (hf : Differentiable ℝ f) (hab : a ≤ b)
    (hi : MapsTo f (Icc a b) (Icc a b)) (hm : StrictMonoOn f (Icc a b)) (hb : f b < b) :
    StrictAnti (fun n : ℕ ↦ f^[n] b) ∧
      ∃ p ∈ Icc a b, f p = p ∧ |deriv f p| ≤ 1 ∧
        Tendsto (fun n : ℕ ↦ f^[n] b) atTop (𝓝 p) := by
  let u := fun n : ℕ ↦ f^[n] b
  have hu (n : ℕ) : u n ∈ Icc a b := hi.iterate n (right_mem_Icc.mpr hab)
  have hs (n : ℕ) : u (n+1) < u n := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      exact (iterate_succ_apply' f (n+1) b).trans_lt
        ((hm (hu _) (hu _) ih).trans_eq (iterate_succ_apply' f n b).symm)
  have hanti := strictAnti_nat_of_succ_lt hs
  have hbd : BddBelow (range u) := ⟨a, by rintro _ ⟨n,rfl⟩; exact (hu n).1⟩
  let p := ⨅ n, u n
  have ht : Tendsto u atTop (𝓝 p) := tendsto_atTop_ciInf hanti.antitone hbd
  have hp : f p = p := by
    have hshift : Tendsto (fun n ↦ f (u n)) atTop (𝓝 p) := by
      simpa only [comp_def,u,iterate_succ_apply'] using ht.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique (hf.continuous.continuousAt.tendsto.comp ht) hshift
  have hlt (n : ℕ) : p < u n := (ciInf_le hbd (n+1)).trans_lt (hs n)
  have ht' : Tendsto u atTop (𝓝[≠] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n ↦ (hlt n).ne'⟩
  refine ⟨hanti,p,isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall hu),hp,?_,ht⟩
  apply le_of_tendsto ((hf p).hasDerivAt.tendsto_slope.abs.comp ht')
  refine Eventually.of_forall fun n ↦ ?_
  change |slope f p (u n)| ≤ 1
  rw [slope_def_field, hp, abs_div, show f (u n) = u (n+1) from (iterate_succ_apply' f n b).symm,
    abs_of_pos (sub_pos.mpr (hlt _)),abs_of_pos (sub_pos.mpr (hlt _)),div_le_one (sub_pos.mpr (hlt _))]
  exact sub_le_sub_right (hs n).le _

/-- For −1 < c < 0 the even iterates of zero converge to a
nonrepelling fixed point of the second iterate. -/
theorem negative_critical_limit (hℓ : 1 < ℓ) (hc : -1 < c) (hc' : c < 0) :
    StrictAnti (fun n : ℕ ↦ ((family ℓ c)^[2])^[n] 0) ∧
      ∃ p ∈ Icc c 0, (family ℓ c)^[2] p = p ∧ |deriv ((family ℓ c)^[2]) p| ≤ 1 ∧
        Tendsto (fun n : ℕ ↦ ((family ℓ c)^[2])^[n] 0) atTop (𝓝 p) := by
  have hm : StrictAntiOn (family ℓ c) (Icc c 0) := by
    intro x hx y hy hxy
    have h : |y| < |x| := by
      rw [abs_of_nonpos hx.2,abs_of_nonpos hy.2]
      exact neg_lt_neg hxy
    exact add_lt_add_left (Real.rpow_lt_rpow (abs_nonneg _) h (order_pos hℓ)) _
  have hf : family ℓ c c < 0 := by
    rw [family,abs_of_neg hc']
    linarith only [Real.rpow_lt_self_of_lt_one (neg_pos.mpr hc') (show -c < 1 by linarith) hℓ]
  have hi : MapsTo (family ℓ c) (Icc c 0) (Icc c 0) :=
    fun x hx ↦ ⟨family_lower ℓ c x, (hm.antitoneOn (left_mem_Icc.mpr hc'.le) hx hx.1).trans hf.le⟩
  apply decreasing_endpoint ((family_differentiable hℓ c).iterate 2) hc'.le (hi.iterate 2)
  · exact fun x hx y hy hxy ↦ hm (hi hy) (hi hx) (hm hx hy hxy)
  · change family ℓ c (family ℓ c 0) < 0
    rwa [family_zero hℓ]

/-- In the positive range the orbit increases to the smaller positive
fixed point. Monotonicity of the fixed-point height gives the sign
of f(x)−x up to this point. -/
theorem positive_critical_limit (hℓ : 1 < ℓ) (hc : 0 < c) (hc' : c < cPlus ℓ) :
    StrictMono (fun n : ℕ ↦ (family ℓ c)^[n] 0) ∧
      ∃ p ∈ Ioo 0 (cusp ℓ), family ℓ c p = p ∧ |deriv (family ℓ c) p| < 1 ∧
        Tendsto (fun n : ℕ ↦ (family ℓ c)^[n] 0) atTop (𝓝 p) := by
  obtain ⟨p,hp,he,hd⟩ := exists_small_fixed hℓ hc hc'
  have hm : StrictMonoOn (family ℓ c) (Ici 0) := by
    intro x hx y hy hxy
    rw [family, family, abs_of_nonneg hx, abs_of_nonneg hy]
    exact add_lt_add_left (Real.rpow_lt_rpow hx hxy (order_pos hℓ)) _
  have hi (n : ℕ) : 0 ≤ (family ℓ c)^[n] 0 := by
    cases n with
    | zero => exact le_rfl
    | succ n => rw [iterate_succ_apply']; exact hc.le.trans (family_lower _ _ _)
  refine ⟨strictMono_nat_of_lt_succ ?_,p,hp,he,hd,?_⟩
  · intro n
    induction n with
    | zero => simpa [family_zero hℓ] using hc
    | succ n ih =>
      exact (iterate_succ_apply' (family ℓ c) n 0).trans_lt
        ((hm (hi _) (hi _) ih).trans_eq (iterate_succ_apply' (family ℓ c) (n+1) 0).symm)
  apply Attraction.tendsto_of_between (continuous_family hℓ c) he
  intro x hx hne
  rw [uIcc_of_ge hp.1.le] at hx
  have hxp := hx.2.lt_of_ne hne
  rw [uIoo_of_gt hxp]
  refine ⟨?_,(hm hx.1 hp.1.le hxp).trans_eq he⟩
  have hh := fixedHeight_strictMonoOn hℓ
    (show x ∈ Icc 0 (cusp ℓ) from ⟨hx.1,hx.2.trans hp.2.le⟩) ⟨hp.1.le,hp.2.le⟩ hxp
  rw [family, abs_of_pos hp.1] at he
  rw [family, abs_of_nonneg hx.1]
  unfold fixedHeight at hh
  linarith only [he,hh]

end RealPowers
