import EntropyRealPowers.HistoricalSeriesFamily

/-!
# The vanishing of the series along a conjugacy

Let `h τ` conjugate `f = F 0` to `F τ`. We differentiate only in `τ`,
at parameter zero and at the points of the critical orbit. Thus the
spatial regularity of `h τ` does not enter the proof.

The infinitesimal equation gives the same recurrence as differentiation
of the orbit. Its last term after summation is
`ξ (f^[m+1] 0) / deriv (f^[m]) (f 0)`. At a return the numerator vanishes.
In the infinite case we bound the numerator and let the absolute value
of the denominator tend to infinity. The resulting proof applies even
when we know a bound for `ξ` alone.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers.Historical

/-- The twisted cohomological equation restricted to the critical orbit. -/
structure InfinitesimalConjugacy (f v ξ : ℝ → ℝ) : Prop where
  fixed : ξ 0 = 0
  equation : ∀ j : ℕ, v (f^[j] 0) = ξ (f (f^[j] 0)) - deriv f (f^[j] 0) * ξ (f^[j] 0)

/-- Only the identities near the base parameter need to hold. The
neighborhood may depend on the point where we differentiate. -/
structure ConjugacyAlongOrbit (F h : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) : Prop where
  identity : ∀ j : ℕ, h 0 ((F 0)^[j] 0) = (F 0)^[j] 0
  fixed : ∀ᶠ τ in 𝓝 (0 : ℝ), h τ 0 = 0
  conjugacy : ∀ j : ℕ, ∀ᶠ τ in 𝓝 (0 : ℝ),
    F τ (h τ ((F 0)^[j] 0)) = h τ (F 0 ((F 0)^[j] 0))
  hasDerivAt : ∀ j : ℕ, HasDerivAt (fun τ ↦ h τ ((F 0)^[j] 0)) (ξ ((F 0)^[j] 0)) 0

variable {F h : ℝ → ℝ → ℝ} {f v ξ : ℝ → ℝ} {m : ℕ}

/-- Differentiating the left side differentiates both the map and its
input. On the right side only the conjugacy varies. -/
theorem ConjugacyAlongOrbit.differentiate (hh : ConjugacyAlongOrbit F h ξ)
    (hF : DifferentiableFamily F) : InfinitesimalConjugacy (F 0) (velocity F) ξ := by
  constructor
  · have hd : HasDerivAt (fun τ ↦ h τ 0) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hh.fixed
    exact (hh.hasDerivAt 0).unique hd
  · intro j
    have hleft := hF.path (hh.hasDerivAt j)
    have hright := hh.hasDerivAt (j+1)
    rw [hh.identity j] at hleft
    simp only [iterate_succ_apply'] at hright
    have he := hleft.unique (hright.congr_of_eventuallyEq (hh.conjugacy j))
    rw [eq_sub_iff_add_eq,mul_comm (deriv _ _)]
    exact he

namespace InfinitesimalConjugacy

variable (hξ : InfinitesimalConjugacy f v ξ)
include hξ

/-- At time zero we use that the critical point is fixed by the conjugacy. -/
theorem critical_value : v 0 = ξ (f 0) := by
  simpa [hξ.fixed] using hξ.equation 0

theorem orbit : OrbitVelocity f v (fun j ↦ ξ (f^[j] 0)) where
  start := hξ.fixed
  step j := by
    rw [iterate_succ_apply',hξ.equation j]
    ring

/-- The summand with index `j+1` is a difference. Its negative term
cancels the preceding positive term, including `v 0` when `j = 0`. -/
theorem summand (hf : Differentiable ℝ f) {j : ℕ}
    (hj : deriv (f^[j+1]) (f 0) ≠ 0) :
    v (f^[j+1] 0) / deriv (f^[j+1]) (f 0) =
      ξ (f^[j+2] 0) / deriv (f^[j+1]) (f 0) -
      ξ (f^[j+1] 0) / deriv (f^[j]) (f 0) :=
  hξ.orbit.summand hf hj

/-- Thus the nonvanishing of the final derivative suffices for each
individual cancellation in the sum up to `m`. -/
theorem summand_of_le (hf : Differentiable ℝ f) (hm : deriv (f^[m]) (f 0) ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ m) :
    v (f^[j] 0) / deriv (f^[j]) (f 0) =
      ξ (f^[j+1] 0) / deriv (f^[j]) (f 0) -
      ξ (f^[j] 0) / deriv (f^[j-1]) (f 0) := by
  cases j with
  | zero => omega
  | succ j => exact hξ.summand hf (spatial_nonzero hf hm hj')

theorem telescope (hf : Differentiable ℝ f) (hm : deriv (f^[m]) (f 0) ≠ 0) :
    partialJ f v m = ξ (f^[m+1] 0) / deriv (f^[m]) (f 0) :=
  hξ.orbit.telescope hf hm

/-- A first return of the critical point at time `m+1` is a first hit
of zero by the critical value at time `m`. We stop before the next
critical step. -/
theorem first_return (hf : Differentiable ℝ f) (hh : FirstHit f (f 0) m)
    (hm : deriv (f^[m]) (f 0) ≠ 0) : partialJ f v m = 0 := by
  rw [hξ.telescope hf hm,iterate_succ_apply,hh.hit,hξ.fixed,zero_div]

/-- Boundedness of `ξ` implies absolute convergence even without a
separate bound for `v`. The ratios remaining after telescoping form an
absolutely summable sequence by critical summability. The summands
of `J` after the first are differences of consecutive such ratios. -/
theorem summable (hf : Differentiable ℝ f) (hs : CriticalSummable f)
    (hb : BoundedOnOrbit f ξ) :
    Summable (fun j : ℕ ↦ v (f^[j] 0) / deriv (f^[j]) (f 0)) := by
  have hb' : BoundedOnOrbit f (ξ ∘ f) := by
    obtain ⟨M,hM⟩ := hb
    exact ⟨M,fun j ↦ by simpa only [comp_apply,iterate_succ_apply'] using hM (j+1)⟩
  have hq : Summable (fun j : ℕ ↦ ξ (f^[j+1] 0) / deriv (f^[j]) (f 0)) := by
    simpa only [comp_apply,iterate_succ_apply'] using (hs.hasSum hb').summable
  apply (summable_nat_add_iff 1).mp
  exact (((summable_nat_add_iff 1).mpr hq).sub hq).congr
    (fun j ↦ (hξ.summand hf (hs.nonzero (j+1))).symm)

/-- Absolute convergence of the series for the velocity. -/
theorem absolute (hf : Differentiable ℝ f) (hs : CriticalSummable f)
    (hb : BoundedOnOrbit f ξ) :
    Summable (fun j : ℕ ↦ |v (f^[j] 0) / deriv (f^[j]) (f 0)|) := by
  simpa only [Real.norm_eq_abs] using summable_norm_iff.mpr (hξ.summable hf hs hb)

/-- The bounded numerator and the spatial derivative tending to
infinity force the partial sums to tend to zero. -/
theorem partialJ_tendsto_zero (hf : Differentiable ℝ f) (hs : CriticalSummable f)
    (hb : BoundedOnOrbit f ξ) : Tendsto (partialJ f v) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := hb
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht : Tendsto (fun m : ℕ ↦ M / |deriv (f^[m]) (f 0)|) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs.spatial_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ abs_nonneg _) ?_
  intro m
  change |partialJ f v m| ≤ M / |deriv (f^[m]) (f 0)|
  rw [hξ.telescope hf (hs.nonzero m),abs_div]
  exact div_le_div_of_nonneg_right (hM (m+1)) (abs_nonneg _)

/-- Critical summability and a bounded infinitesimal conjugacy give
the vanishing of the transversality series. -/
theorem J_eq_zero (hf : Differentiable ℝ f) (hs : CriticalSummable f)
    (hb : BoundedOnOrbit f ξ) : J f v = 0 := by
  have ht : Tendsto (partialJ f v) atTop (𝓝 (J f v)) :=
    (hξ.summable hf hs hb).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique ht (hξ.partialJ_tendsto_zero hf hs hb)

end InfinitesimalConjugacy

/-- In a family of conjugate maps a first return has zero parameter
derivative as well as zero normalized derivative. -/
theorem ConjugacyAlongOrbit.first_return (hh : ConjugacyAlongOrbit F h ξ)
    (hF : DifferentiableFamily F) (hr : FirstHit (F 0) (F 0 0) m)
    (hm : deriv ((F 0)^[m]) (F 0 0) ≠ 0) :
    partialJ (F 0) (velocity F) m = 0 ∧ parameterDerivative F (m+1) = 0 := by
  have hz := (hh.differentiate hF).first_return hF.base hr hm
  refine ⟨hz,?_⟩
  have hq := (hF.normalized_eq hm).trans hz
  rw [normalized] at hq
  exact (div_eq_zero_iff.mp hq).resolve_right hm

/-- Infinite version of the first return calculation. -/
theorem ConjugacyAlongOrbit.J_eq_zero (hh : ConjugacyAlongOrbit F h ξ)
    (hF : DifferentiableFamily F) (hs : CriticalSummable (F 0))
    (hb : BoundedOnOrbit (F 0) ξ) : J (F 0) (velocity F) = 0 :=
  (hh.differentiate hF).J_eq_zero hF.base hs hb

end RealPowers.Historical
