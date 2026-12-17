import EntropyRealPowers.Orbit

/-!
# The series comparing parameter and spatial derivatives

We write `f 0` for the critical value. The numerator of the term with
index `j` is evaluated on the orbit of zero. The denominator starts
one step later, at the critical value. In particular the term with
index zero is `v 0`.

We first give the convergence argument from the historical introduction.
Here we only use the values of `v` along the orbit. The interpretation of
the partial sums as normalized derivatives is proved in
`HistoricalSeriesFamily`.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers.Historical

/-- Sum up to and including the term with index `m`. -/
def partialJ (f v : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), v (f^[j] 0) / deriv (f^[j]) (f 0)

/-- The transversality series. We use this value together with a proof of
summability, so that it is the limit of `partialJ`. -/
def J (f v : ℝ → ℝ) : ℝ :=
  ∑' j : ℕ, v (f^[j] 0) / deriv (f^[j]) (f 0)

/-- No derivative in a denominator can be zero. This clause matters in
Lean since the reciprocal of zero is defined to be zero. -/
structure CriticalSummable (f : ℝ → ℝ) : Prop where
  nonzero : ∀ j : ℕ, deriv (f^[j]) (f 0) ≠ 0
  summable : Summable (fun j : ℕ ↦ 1 / |deriv (f^[j]) (f 0)|)

/-- A single bound at all points of the critical orbit. -/
def BoundedOnOrbit (f v : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ j : ℕ, |v (f^[j] 0)| ≤ M

variable {f v : ℝ → ℝ} {A r : ℝ}

/-- The Collet–Eckmann lower bound gives a geometric majorant starting
at time one. At time zero the spatial derivative is one. -/
theorem criticalSummable_of_geometric (hA : 0 < A) (hr : 1 < r)
    (h : ∀ j : ℕ, 1 ≤ j → A * r^j ≤ |deriv (f^[j]) (f 0)|) :
    CriticalSummable f := by
  have hr' : 0 < r := zero_lt_one.trans hr
  constructor
  · rintro (_ | j)
    · simp
    · exact abs_pos.mp ((mul_pos hA (pow_pos hr' _)).trans_le (h (j+1) (by omega)))
  · have hgeom := (summable_geometric_of_lt_one (inv_pos.mpr hr').le
      (inv_lt_one_of_one_lt₀ hr)).mul_left A⁻¹
    apply (summable_nat_add_iff 1).mp
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) ?_
      ((summable_nat_add_iff 1).mpr hgeom)
    intro j
    simpa only [one_div, mul_inv, inv_pow] using
      one_div_le_one_div_of_le (mul_pos hA (pow_pos hr' _)) (h (j+1) (by omega))

/-- Restrict a continuous velocity to a compact interval containing
the critical orbit. -/
theorem boundedOnOrbit_of_continuous (hv : Continuous v)
    (hb : ∃ R : ℝ, ∀ j : ℕ, |f^[j] 0| ≤ R) : BoundedOnOrbit f v := by
  obtain ⟨R,hR⟩ := hb
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hv.continuousOn
  exact ⟨M,fun j ↦ by simpa only [Real.norm_eq_abs] using hM _ (abs_le.mp (hR j))⟩

namespace CriticalSummable

variable (h : CriticalSummable f)
include h

/-- Absolute convergence follows by comparison with the summability
condition multiplied by a bound for `v`. -/
theorem absolute (hv : BoundedOnOrbit f v) :
    Summable (fun j : ℕ ↦ |v (f^[j] 0) / deriv (f^[j]) (f 0)|) := by
  obtain ⟨M,hM⟩ := hv
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) ?_ (h.summable.mul_left M)
  intro j
  rw [abs_div, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (hM j) (abs_nonneg _)

theorem hasSum (hv : BoundedOnOrbit f v) :
    HasSum (fun j : ℕ ↦ v (f^[j] 0) / deriv (f^[j]) (f 0)) (J f v) := by
  apply Summable.hasSum
  exact summable_norm_iff.mp (by simpa only [Real.norm_eq_abs] using h.absolute hv)

/-- The sum with last index `m` consists of the first `m+1` terms. -/
theorem partialJ_tendsto (hv : BoundedOnOrbit f v) :
    Tendsto (partialJ f v) atTop (𝓝 (J f v)) :=
  (h.hasSum hv).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- We can invert the limit of the terms in the summability condition
because they approach zero from the right. -/
theorem spatial_tendsto :
    Tendsto (fun m : ℕ ↦ |deriv (f^[m]) (f 0)|) atTop atTop := by
  have ht : Tendsto (fun m : ℕ ↦ 1 / |deriv (f^[m]) (f 0)|) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.summable.tendsto_atTop_zero,
      Eventually.of_forall fun m ↦ one_div_pos.mpr (abs_pos.mpr (h.nonzero m))⟩
  simpa only [Function.comp_def,one_div,inv_inv] using tendsto_inv_nhdsGT_zero.comp ht

/-- When `J` is nonzero, a fixed neighborhood of its absolute value
gives both bounds for every sufficiently long partial sum. -/
theorem eventually_comparable (hv : BoundedOnOrbit f v) (hne : J f v ≠ 0) :
    ∀ᶠ m in atTop, |J f v| / 2 ≤ |partialJ f v m| ∧
      |partialJ f v m| ≤ 2 * |J f v| := by
  have hp := abs_pos.mpr hne
  have ht := (h.partialJ_tendsto hv).abs
  filter_upwards [ht.eventually (lt_mem_nhds (show |J f v| / 2 < |J f v| by linarith)),
    ht.eventually (gt_mem_nhds (show |J f v| < 2 * |J f v| by linarith))] with m h₁ h₂
  exact ⟨le_of_lt h₁,le_of_lt h₂⟩

end CriticalSummable

end RealPowers.Historical
