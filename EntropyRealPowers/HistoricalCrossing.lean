import Mathlib.Basic.Real.Sign
import EntropyRealPowers.CriticalPeriod
import EntropyRealPowers.DensityOpen

/-!
# What happens to the zeros of the critical iterate?

Suppose the critical point has least period n at c. For u close to c we
write x(u) for the continuation of the zero of the last n−1 iterates
through the critical value. Near zero the equation for the n-th iterate
reduces to |z|^ℓ = x(u) − u. We choose the neighborhood of zero once,
before varying the parameter. Thus the calculation counts *all* the zeros
in that neighborhood.

The derivative of the last n−1 iterates may be negative. Multiplication
by its value at c lets us treat a minimum and a maximum together.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers.Historical

variable {ℓ c : ℝ} {n : ℕ}

/-- A simple zero with negative derivative is crossed from above. No
monotonicity on a neighborhood is needed for this conclusion. -/
private theorem signs_at_zero {s : ℝ → ℝ} (he : s c = 0) (hd : deriv s c < 0) :
    ∀ᶠ u in 𝓝 c, (0 < s u ↔ u < c) ∧ (s u < 0 ↔ c < u) := by
  have hs := (differentiableAt_of_deriv_ne_zero hd.ne).hasDerivAt.tendsto_slope
  filter_upwards [eventually_nhdsWithin_iff.mp (hs.eventually_lt_const hd)] with u hu
  rcases lt_trichotomy u c with hl | rfl | hr
  · have h := hu (show u ≠ c from hl.ne)
    rw [slope_def_field, he, sub_zero, div_lt_iff_of_neg (sub_neg.mpr hl), zero_mul] at h
    exact ⟨iff_of_true h hl, iff_of_false h.not_gt hl.not_gt⟩
  · simp [he]
  · have h := hu (show u ≠ c from hr.ne')
    rw [slope_def_field, he, sub_zero, div_lt_iff₀ (sub_pos.mpr hr), zero_mul] at h
    exact ⟨iff_of_false h.not_gt hr.not_gt, iff_of_true h hr⟩

/-- Choose a single interval on which the last n−1 iterates keep their
orientation, and put the entire first image of a small interval inside it. -/
private theorem monotone_after_one (hℓ : 1 < ℓ) {m : ℕ}
    (hd : deriv ((family ℓ c)^[m]) c ≠ 0) :
    ∃ I ∈ 𝓝 c, ∃ r : ℝ, 0 < r ∧ ∀ᶠ u in 𝓝 c,
      StrictMonoOn (fun y ↦ deriv ((family ℓ c)^[m]) c * (family ℓ u)^[m] y) I ∧
      ∀ z : ℝ, |z| < r → family ℓ u z ∈ I := by
  let D := deriv ((family ℓ c)^[m]) c
  have hpos : ∀ᶠ p in 𝓝 (c,c), 0 < D * deriv ((family ℓ p.1)^[m]) p.2 :=
    continuousAt_const.eventually_lt
      (continuousAt_const.mul
        (continuous_orbit_deriv hℓ continuous_fst continuous_snd m).continuousAt)
      (mul_self_pos.mpr hd)
  obtain ⟨U, hU, V, hV, hprod⟩ := mem_nhds_prod_iff.mp hpos
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hI := Ioo_mem_nhds hab.1 hab.2
  have hc : Continuous (fun p : ℝ × ℝ ↦ family ℓ p.1 p.2) :=
    (continuous_snd.abs.rpow_const (fun _ ↦ Or.inr (order_pos hℓ).le)).add continuous_fst
  have hin : ∀ᶠ p in 𝓝 (c,(0 : ℝ)), family ℓ p.1 p.2 ∈ Ioo a b := by
    apply hc.continuousAt.eventually
    simpa only [family_zero hℓ] using (eventually_mem_set.mpr hI)
  obtain ⟨W, hW, Z, hZ, hwz⟩ := mem_nhds_prod_iff.mp hin
  obtain ⟨r, hr, hz⟩ := Metric.mem_nhds_iff.mp hZ
  refine ⟨Ioo a b, hI, r, hr, ?_⟩
  filter_upwards [hU, hW] with u hu hw
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (continuous_const.mul ((continuous_family hℓ u).iterate m)).continuousOn
    intro y hy
    have he := (((family_differentiable hℓ u).iterate m y).hasDerivAt.const_mul D).deriv
    change 0 < deriv (fun z ↦ D * (family ℓ u)^[m] z) y
    rw [he]
    exact hprod (show (u,y) ∈ U ×ˢ V from ⟨hu, hsub (interior_subset hy)⟩)
  · intro z hzr
    exact hwz (show (u,z) ∈ W ×ˢ Z from
      ⟨hw, hz (by simpa [Metric.mem_ball, Real.dist_eq] using hzr)⟩)

/-- The orientation of the extremum and the direction in which it
crosses zero. Write D for the spatial derivative in the denominator
of Theorem 1.3. If D is positive, the first inequality says that zero
is a strict local minimum. If D is negative, it is a strict local
maximum. The last two equivalences give the sign on each side of c. -/
theorem direction_of_crossing (hℓ : 1 < ℓ) (hn : 0 < n)
    (hp : minimalPeriod (family ℓ c) 0 = n) :
    let D := deriv ((family ℓ c)^[n-1]) c
    0 < D * deriv (fun u ↦ (family ℓ u)^[n] 0) c ∧
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ u in 𝓝 c,
        (∀ z : ℝ, 0 < |z| → |z| < r →
          D * (family ℓ u)^[n] 0 < D * (family ℓ u)^[n] z) ∧
        (D * (family ℓ u)^[n] 0 < 0 ↔ u < c) ∧
        (0 < D * (family ℓ u)^[n] 0 ↔ c < u) := by
  let D := deriv ((family ℓ c)^[n-1]) c
  have ht := transversality_at_period hℓ hn hp
  have hd : D ≠ 0 := ht.1 _ (by omega)
  have hprod : 0 < D * deriv (fun u ↦ (family ℓ u)^[n] 0) c := by
    rcases div_pos_iff.mp ht.2.2.2 with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact mul_pos hb ha
    · exact mul_pos_of_neg_of_neg hb ha
  obtain ⟨I, _, r, hr, hm⟩ := monotone_after_one hℓ hd
  refine ⟨hprod, r, hr, ?_⟩
  -- The height of the critical value, in the chosen orientation, is
  -- increasing through zero. Apply the preceding sign test to its negative.
  let y := fun u ↦ (family ℓ u)^[n] 0
  have hy : y c = 0 := by
    change (family ℓ c)^[n] 0 = 0
    rw [← hp, iterate_minimalPeriod]
  have dh : DifferentiableAt ℝ y c :=
    differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul hprod.ne')
  have hs := signs_at_zero (c := c) (s := fun u ↦ -(D * y u)) (by simp only [hy, mul_zero, neg_zero])
    ((dh.hasDerivAt.const_mul D).neg.deriv.trans_lt (neg_lt_zero.mpr hprod))
  filter_upwards [hm, hs] with u hu hsign
  refine ⟨?_, by simpa only [neg_pos, y] using hsign.1,
    by simpa only [neg_lt_zero, y] using hsign.2⟩
  intro z hz hzr
  have hlt : family ℓ u 0 < family ℓ u z := by
    rw [family_zero hℓ, family]
    exact lt_add_of_pos_left _ (Real.rpow_pos_of_pos hz _)
  have h := hu.1 (hu.2 0 (by simpa using hr)) (hu.2 z hzr) hlt
  simpa only [← iterate_succ_apply, show (n-1).succ = n by omega] using h

/-- One equation describes the zeros in a fixed interval on both sides
of c. The sign convention is important. The distance x(u) − u has
negative derivative, even when the underlying extremum is a maximum. -/
theorem local_zero_equation (hℓ : 1 < ℓ) (hn : 0 < n)
    (hp : minimalPeriod (family ℓ c) 0 = n) :
    ∃ s : ℝ → ℝ, AnalyticAt ℝ s c ∧ s c = 0 ∧ deriv s c < 0 ∧
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ u in 𝓝 c, ∀ z : ℝ, |z| < r →
        ((family ℓ u)^[n] z = 0 ↔ |z| ^ ℓ = s u) := by
  have hd := (transversality_at_period hℓ hn hp).1 (n-1) (by omega)
  obtain ⟨I, hI, r, hr, hm⟩ := monotone_after_one hℓ hd
  obtain ⟨x, ha, he, hz, _, hneg⟩ := crossing_at_period hℓ hn hp
  have hx : ∀ᶠ u in 𝓝 c, x u ∈ I := ha.continuousAt.eventually (by rwa [he])
  refine ⟨fun u ↦ x u - u, ha.sub analyticAt_id, sub_eq_zero.mpr he, hneg, r, hr, ?_⟩
  filter_upwards [hm, hx, hz] with u hu hxi hzero
  intro z hzr
  have heq := hu.1.eq_iff_eq (hu.2 z hzr) hxi
  rw [hzero, mul_zero, mul_eq_zero, or_iff_right hd, ← iterate_succ_apply,
    show (n-1).succ = n by omega] at heq
  exact heq.trans (eq_sub_iff_add_eq.symm)

/-- The two solutions below c, the single solution at c, and the empty
set above c, all in the same open interval. The root formula is used
only on the side where its argument is positive. -/
theorem disappearance_of_two_zeros (hℓ : 1 < ℓ) (hn : 0 < n)
    (hp : minimalPeriod (family ℓ c) 0 = n) :
    ∃ s : ℝ → ℝ, AnalyticAt ℝ s c ∧ s c = 0 ∧ deriv s c < 0 ∧
      ∃ r : ℝ, 0 < r ∧
        {z : ℝ | |z| < r ∧ (family ℓ c)^[n] z = 0} = {0} ∧
        ∀ᶠ u in 𝓝 c,
          (u < c → 0 < s u ^ alpha ℓ ∧ s u ^ alpha ℓ < r ∧
            {z : ℝ | |z| < r ∧ (family ℓ u)^[n] z = 0} =
              {s u ^ alpha ℓ, -(s u ^ alpha ℓ)}) ∧
          (c < u → {z : ℝ | |z| < r ∧ (family ℓ u)^[n] z = 0} = ∅) := by
  obtain ⟨s, ha, he, hd, r, hr, heq⟩ := local_zero_equation hℓ hn hp
  refine ⟨s, ha, he, hd, r, hr, ?_, ?_⟩
  · ext z
    change (|z| < r ∧ (family ℓ c)^[n] z = 0) ↔ z = 0
    constructor
    · rintro ⟨hz, hf⟩
      by_contra hne
      exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) ℓ).ne'
        (((heq.self_of_nhds z hz).mp hf).trans he)
    · rintro rfl
      have h : |(0 : ℝ)| < r := by simpa using hr
      exact ⟨h, (heq.self_of_nhds 0 h).mpr (by simp [he, Real.zero_rpow (order_pos hℓ).ne'])⟩
  · have hroot : ∀ᶠ u in 𝓝 c, s u ^ alpha ℓ < r :=
      (ha.continuousAt.rpow_const (Or.inr (alpha_pos hℓ).le)).eventually_lt continuousAt_const
        (by simpa only [he, Real.zero_rpow (alpha_pos hℓ).ne'] using hr)
    filter_upwards [heq, hroot, signs_at_zero he hd] with u hu hsmall hsign
    constructor
    · intro hl
      have hs := hsign.1.mpr hl
      have hpos := Real.rpow_pos_of_pos hs (alpha ℓ)
      refine ⟨hpos, hsmall, ?_⟩
      ext z
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, ← abs_eq hpos.le]
      constructor
      · rintro ⟨hz, hf⟩
        rw [← (hu z hz).mp hf, pow_root hℓ (abs_nonneg z)]
      · intro hz
        have hzr := hz.trans_lt hsmall
        exact ⟨hzr, (hu z hzr).mpr (by rw [hz, root_pow hℓ hs.le])⟩
    · intro hright
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, hf⟩
      exact (hsign.2.mpr hright).not_ge
        (((hu z hz).mp hf) ▸ Real.rpow_nonneg (abs_nonneg z) ℓ)

/-- The signs from the critical value on are constant on any connected
parameter set with no attracting cycle. At a zero of the j-th image
the critical point itself would lie on a superattracting cycle. -/
theorem kneading_constant (hℓ : 1 < ℓ) {I : Set ℝ} (hi : IsPreconnected I)
    (ha : ∀ u ∈ I, ¬AttractingParameter ℓ u) {a b : ℝ} (haI : a ∈ I) (hbI : b ∈ I)
    {j : ℕ} (hj : 0 < j) :
    Real.sign ((family ℓ a)^[j] 0) = Real.sign ((family ℓ b)^[j] 0) ∧
    (family ℓ a)^[j] 0 ≠ 0 := by
  let g := fun u ↦ (family ℓ u)^[j] 0
  have hc : Continuous g := continuous_orbit hℓ continuous_id continuous_const j
  have hn : ∀ u ∈ I, g u ≠ 0 :=
    fun u hu h ↦ ha u hu (CriticalPeriodic.attracting ⟨j, hj, h⟩ hℓ)
  refine ⟨?_, hn _ haI⟩
  rcases (hn _ haI).lt_or_gt with hl | hr
  · have hl' : g b < 0 :=
      lt_on_connected hi hc.continuousOn continuousOn_const haI hl hn hbI
    exact (Real.sign_of_neg hl).trans (Real.sign_of_neg hl').symm
  · have hr' : 0 < g b :=
      lt_on_connected hi continuousOn_const hc.continuousOn haI hr
        (fun u hu ↦ (hn u hu).symm) hbI
    exact (Real.sign_of_pos hr).trans (Real.sign_of_pos hr').symm

/-- Integrating the speed bound gives an upper bound for the length of
the parameter interval. Only the initial distance enters the bound.
We allow the same countable exceptional set as in the density proof.
For a bound at every interior parameter one may take E empty. -/
theorem parameter_length (hℓ : 1 < ℓ) {a b : ℝ} (hab : a ≤ b) {s : ℝ → ℝ}
    (hs : ContinuousOn s (Icc a b)) (hpos : ∀ u ∈ Icc a b, 0 ≤ s u)
    (ha : ∀ u ∈ Ioo a b, AnalyticAt ℝ s u) (hi : ∀ u ∈ Ioo a b, 0 < s u)
    {E : Set ℝ} (he : E.Countable)
    (hv : ∀ u ∈ Ioo a b, u ∉ E →
      eta ℓ / (2 * aStar ℓ ^ ℓ) ≤ -deriv (fun v ↦ s v ^ eta ℓ) u) :
    b - a ≤ 2 * aStar ℓ ^ ℓ * s a ^ eta ℓ / eta ℓ := by
  have hleft := Real.rpow_nonneg (hpos a (left_mem_Icc.mpr hab)) (eta ℓ)
  have hright := Real.rpow_nonneg (hpos b (right_mem_Icc.mpr hab)) (eta ℓ)
  have hD : 0 < 2 * aStar ℓ ^ ℓ := mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (aStar_pos hℓ) _)
  rcases hab.eq_or_lt with rfl | hab
  · rw [sub_self]
    exact div_nonneg (mul_nonneg hD.le hleft) (eta_pos hℓ).le
  let g := fun v ↦ s v ^ eta ℓ
  have hc : ContinuousOn g (Icc a b) :=
    fun u hu ↦ (hs u hu).rpow_const (Or.inr (eta_pos hℓ).le)
  have hdec := decrease_off_countable hab hc
    (fun u hu ↦ analytic_rpow_pos (ha u hu) (hi u hu) _) he hv
  have hle : eta ℓ / (2 * aStar ℓ ^ ℓ) * (b-a) ≤ s a ^ eta ℓ := by
    change _ ≤ g a
    change 0 ≤ g b at hright
    linarith only [hright, hdec]
  rw [div_mul_eq_mul_div, div_le_iff₀ hD] at hle
  rw [le_div_iff₀ (eta_pos hℓ)]
  simpa only [mul_comm] using hle

end RealPowers.Historical
