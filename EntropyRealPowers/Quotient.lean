import EntropyRealPowers.QuotientStopped

/-!
# Continuity through changes of the first return time

Outside the exceptional set the first return is strict, so its time
is locally constant. At an exceptional point we handle each fixed
return time separately, then use the series limit when no fixed time
persists. The filter argument below expresses the same dichotomy as
the subsequence argument in the manuscript.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Avoidance

variable {ℓ c e x t : ℝ} {d : ℕ}

/-- Suppose a limit holds eventually on each of a family of pieces.
If the limit were false, the points witnessing failure would eventually
avoid each piece. Thus it suffices to prove the limit in that case. -/
theorem tendsto_by_excluding {α β : Type*} {l : Filter α} {b : Filter β} {f : α → β}
    (p : ℕ → α → Prop)
    (hfix : ∀ s ∈ b, ∀ n, ∀ᶠ y in l, p n y → f y ∈ s)
    (hlong : ∀ l' ≤ l, (∀ n, ∀ᶠ y in l', ¬ p n y) → Tendsto f l' b) :
    Tendsto f l b := by
  refine tendsto_def.mpr fun s hs ↦ ?_
  by_contra hn
  have hfreq : ∃ᶠ y in l, f y ∉ s := by
    exact not_eventually.mp (show ¬ ∀ᶠ y in l, f y ∈ s from hn)
  let l' := l ⊓ 𝓟 {y | f y ∉ s}
  have : l'.NeBot := frequently_iff_neBot.mp hfreq
  have hbad : ∀ᶠ y in l', f y ∉ s := mem_inf_of_right (mem_principal_self _)
  have havoid (n : ℕ) : ∀ᶠ y in l', ¬ p n y := by
    filter_upwards [hbad, (hfix s hs n).filter_mono (show l' ≤ l from inf_le_left)] with y hy h
    exact fun he ↦ hy (h he)
  have hgood := (hlong l' inf_le_left havoid).eventually (eventually_mem_set.mpr hs)
  obtain ⟨y, h₁, h₂⟩ := (hbad.and hgood).exists
  exact h₁ h₂

/-- The regularity used in the finite formula is required only up to
the last input. This includes returns through the critical point. -/
theorem quotientAt_continuous (hℓ : 1 < ℓ) (hd : 0 < d)
    (hreg : ∀ j < d, Regular (T ℓ c) x j) (hL : 0 < L (T ℓ c) x d t) :
    ContinuousAt (quotientAt ℓ c t d) x := by
  obtain _ | d := d
  · exact (Nat.lt_irrefl _ hd).elim
  have hp : ContinuousAt (fun y : ℝ ↦ y ^ eta ℓ) x :=
    continuousAt_id.rpow_const (Or.inr (eta_pos hℓ).le)
  exact (hp.mul (C_hasDerivAt hℓ hreg t).continuousAt).div
    (L_hasDerivAt hℓ (hreg d (Nat.lt_succ_self d)) t).continuousAt hL.ne'

/-- A non-strict first return would force the starting point to be a
periodic minimum. -/
theorem strict_return_of_not_mem (hx : x ∈ Icc e (M ℓ c))
    (hne : x ∉ NoStrictReturn ℓ c e) :
    ∃ d, FirstReturn (T ℓ c) x d ∧ (T ℓ c)^[d] x < x := by
  have hn : ¬ ∀ j : ℕ, 0 < j → x ≤ (T ℓ c)^[j] x := fun h ↦ hne ⟨hx, h⟩
  push Not at hn
  obtain ⟨j, hj, hlt⟩ := hn
  obtain ⟨d, _, hret⟩ := exists_firstReturn hj hlt.le
  refine ⟨d, hret, hret.last.lt_of_ne ?_⟩
  intro h
  have hp : IsPeriodicPt (T ℓ c) d x := h
  rw [← hp.iterate_mod_apply j] at hlt
  rcases Nat.eq_zero_or_pos (j % d) with hj' | hj'
  · rw [hj', iterate_zero_apply] at hlt
    exact (lt_irrefl _ hlt)
  exact (hret.above _ hj' (Nat.mod_lt j hret.time_pos)).not_ge hlt.le

/-- The strict inequalities specifying the first return persist in a
neighborhood of the starting point. -/
theorem return_near_strict (hℓ : 1 < ℓ) (hret : FirstReturn (T ℓ c) x d)
    (hlt : (T ℓ c)^[d] x < x) :
    ∀ᶠ y in 𝓝 x, FirstReturn (T ℓ c) y d := by
  have h₁ : ∀ᶠ y in 𝓝 x, (T ℓ c)^[d] y < y :=
    ((continuous_T hℓ c).iterate d).continuousAt.eventually_lt continuousAt_id hlt
  have h₂ : ∀ᶠ y in 𝓝 x, ∀ i ∈ Ioo 0 d, y < (T ℓ c)^[i] y :=
    (eventually_all_finite (finite_Ioo _ _)).mpr fun i hi ↦
      continuousAt_id.eventually_lt ((continuous_T hℓ c).iterate i).continuousAt
        (hret.above i hi.1 hi.2)
  filter_upwards [h₁, h₂] with y hy hy'
  exact ⟨hret.time_pos, hy.le, fun i hi hj ↦ hy' i ⟨hi, hj⟩⟩

/-- At a point of the exceptional set, fix a possible return time
of nearby points. Either the corresponding iterate is strictly above
our point, or the periodic identity gives the expected limit. -/
theorem joined_fixed_limit (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : 0 < e) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ NoStrictReturn ℓ c e) {s : Set ℝ} (hs : s ∈ 𝓝 (seriesAt ℓ c t x))
    (d : ℕ) :
    ∀ᶠ y in 𝓝 x, FirstReturn (T ℓ c) y d → joined ℓ c t y ∈ s := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Eventually.of_forall fun _ h ↦ (Nat.lt_irrefl _ h.time_pos).elim
  rcases (hx.2 d hd).eq_or_lt with heq | hlt
  · obtain ⟨hL, hF⟩ := quotientAt_periodic hℓ hc hr he ht hx hd heq.symm
    have hreg (j : ℕ) (_ : j < d) : Regular (T ℓ c) x j :=
      (safe_of_avoids hℓ hc he (noStrictReturn_subset he hx) j).regular hℓ he
    have hcont := quotientAt_continuous hℓ hd hreg hL
    rw [← hF] at hs
    filter_upwards [hcont.eventually (eventually_mem_set.mpr hs)] with y hy h
    rw [joined_finite h]
    exact hy
  · have hgt : ∀ᶠ y in 𝓝 x, y < (T ℓ c)^[d] y :=
      continuousAt_id.eventually_lt ((continuous_T hℓ c).iterate d).continuousAt hlt
    filter_upwards [hgt] with y hy h
    exact (hy.not_ge h.last).elim

/-- Lemma 8.2, continuity across all changes of return time, including
at the endpoints of the interval. -/
theorem joined_continuous (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : 0 < e) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (joined ℓ c t) (Icc e (M ℓ c)) := by
  intro x hx
  by_cases hE : x ∈ NoStrictReturn ℓ c e
  · rw [ContinuousWithinAt, joined_series hℓ hc hr he ht hE]
    apply tendsto_by_excluding (fun d y ↦ FirstReturn (T ℓ c) y d)
    · exact fun s hs d ↦ (joined_fixed_limit hℓ hc hr he ht hE hs d).filter_mono
        nhdsWithin_le_nhds
    · intro l hl havoid
      exact joined_long_limit hℓ hc hr he ht hE (hl.trans nhdsWithin_le_nhds)
        ((eventually_mem_set.mpr self_mem_nhdsWithin).filter_mono hl) havoid
  · obtain ⟨d, hret, hlt⟩ := strict_return_of_not_mem hx hE
    have hx₀ := he.trans_le hx.1
    have hL := (L_bounds hℓ hc hr ⟨hx₀, hx.2⟩ hret ⟨ht.1.le, ht.2.le⟩).1
    have hcont := quotientAt_continuous hℓ hret.time_pos
      (fun _ hj ↦ hret.regular_before hℓ hx₀.le hj) hL
    apply ContinuousAt.continuousWithinAt
    apply hcont.congr_of_eventuallyEq
    filter_upwards [return_near_strict hℓ hret hlt] with y hy
    exact joined_finite hy t

theorem joined_returnQuotient (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : e ∈ Ioo 0 (M ℓ c)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ReturnQuotient ℓ c e t (joined ℓ c t) := by
  refine ⟨joined_continuous hℓ hc hr he.1 ht, fun _ _ _ h ↦ joined_finite h t,
    fun _ hx ↦ joined_series hℓ hc hr he.1 ht hx, ?_⟩
  have hsub : joined ℓ c t '' NoStrictReturn ℓ c e ⊆ seriesAt ℓ c t '' NoStrictReturn ℓ c e := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (joined_series hℓ hc hr he.1 ht hx).symm⟩
  exact fun _ _ hab ↦ ((series_image_length_zero hℓ hc hr he ht).mono hsub).omits hab

end Avoidance

/-- Existence of the continuous quotient used in the level argument.
The series image even has length zero, which implies the required
omission of at least one value in each open interval. -/
theorem hasReturnQuotients {ℓ c : ℝ} (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) : HasReturnQuotients ℓ c :=
  fun _ he _ ht ↦ ⟨_, Avoidance.joined_returnQuotient hℓ hc hr he ht⟩

/-- The stronger conclusion of Lemma 8.2 holds for every quotient
satisfying the two defining formulas. It does not depend on our chosen
implementation by stopped sums. -/
theorem ReturnQuotient.image_length_zero {ℓ c e t : ℝ} {F : ℝ → ℝ}
    (h : ReturnQuotient ℓ c e t F) (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : e ∈ Ioo 0 (M ℓ c)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Avoidance.LengthZero (F '' NoStrictReturn ℓ c e) := by
  rw [Set.image_congr h.series]
  exact Avoidance.series_image_length_zero hℓ hc hr he ht

end RealPowers
