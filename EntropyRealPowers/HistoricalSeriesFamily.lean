import EntropyRealPowers.HistoricalSeries
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Differentiating the critical orbit of a family

We evaluate every parameter derivative at parameter zero. Write `f = F 0`.
If the point at time `j` moves with velocity `s j`, its image has velocity
`v (f^[j] 0) + s j * deriv f (f^[j] 0)`. The same recurrence will occur in
the calculation for infinitesimal conjugacies. We first sum this recurrence
for an arbitrary sequence `s`, then apply it to the parameter derivatives.

We need differentiability of the family only at parameter zero. The usual
joint C¹ hypothesis also gives continuity of the velocity, which we use
to obtain a uniform bound along every bounded critical orbit.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers.Historical

variable {f v : ℝ → ℝ} {m : ℕ}

/-- The spatial derivative at the critical value acquires one factor
as we pass from time `m` to time `m+1`. Its input is the point reached
from the critical point at time `m+1`. -/
theorem spatial_step (hf : Differentiable ℝ f) (m : ℕ) :
    deriv (f^[m+1]) (f 0) =
      deriv (f^[m]) (f 0) * deriv f (f^[m+1] 0) := by
  rw [deriv_iterate_succ hf,iterate_succ_apply]

/-- If the last denominator is nonzero, all earlier ones are nonzero. -/
theorem spatial_nonzero (hf : Differentiable ℝ f) (hm : deriv (f^[m]) (f 0) ≠ 0)
    {j : ℕ} (hj : j ≤ m) : deriv (f^[j]) (f 0) ≠ 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [deriv_iterate_add hf] at hm
  exact left_ne_zero_of_mul hm

/-- The inhomogeneous recurrence satisfied by a velocity along the orbit. -/
structure OrbitVelocity (f v : ℝ → ℝ) (s : ℕ → ℝ) : Prop where
  start : s 0 = 0
  step : ∀ j, s (j+1) = v (f^[j] 0) + s j * deriv f (f^[j] 0)

namespace OrbitVelocity

variable {s : ℕ → ℝ}

/-- At a positive index the summand is a difference of two ratios. -/
theorem summand (hs : OrbitVelocity f v s) (hf : Differentiable ℝ f)
    {j : ℕ} (hj : deriv (f^[j+1]) (f 0) ≠ 0) :
    v (f^[j+1] 0) / deriv (f^[j+1]) (f 0) =
      s (j+2) / deriv (f^[j+1]) (f 0) - s (j+1) / deriv (f^[j]) (f 0) := by
  rw [spatial_step hf] at hj ⊢
  have h₁ := left_ne_zero_of_mul hj
  have h₂ := right_ne_zero_of_mul hj
  rw [hs.step (j+1)]
  field_simp
  ring

/-- The initial term is the first velocity. Each further summand cancels
the preceding ratio, leaving only the one at the last index. -/
theorem telescope (hs : OrbitVelocity f v s) (hf : Differentiable ℝ f)
    (hm : deriv (f^[m]) (f 0) ≠ 0) :
    partialJ f v m = s (m+1) / deriv (f^[m]) (f 0) := by
  induction m with
  | zero => simp [partialJ,hs.step,hs.start]
  | succ m ih =>
    rw [partialJ,Finset.sum_range_succ,← partialJ,ih (spatial_nonzero hf hm (Nat.le_succ m)),
      hs.summand hf hm]
    ring

end OrbitVelocity

/-- The partial derivative in the parameter, with the spatial point fixed. -/
def velocity (F : ℝ → ℝ → ℝ) (x : ℝ) := deriv (fun τ ↦ F τ x) 0

/-- The derivative in the parameter after `j` iterations of the moving map. -/
def parameterDerivative (F : ℝ → ℝ → ℝ) (j : ℕ) :=
  deriv (fun τ ↦ (F τ)^[j] 0) 0

/-- The numerator is the velocity at time `m+1`. The spatial derivative
starts at the critical value, so it has exactly `m` factors. -/
def normalized (F : ℝ → ℝ → ℝ) (m : ℕ) :=
  parameterDerivative F (m+1) / deriv ((F 0)^[m]) (F 0 0)

/-- Joint differentiability at each point of the slice `τ = 0`. -/
def DifferentiableFamily (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x : ℝ, DifferentiableAt ℝ (uncurry F) (0,x)

variable {F : ℝ → ℝ → ℝ}

theorem differentiableFamily_of_contDiff (h : ContDiff ℝ 1 (uncurry F)) :
    DifferentiableFamily F :=
  fun x ↦ h.differentiable one_ne_zero (0,x)

namespace DifferentiableFamily

variable (h : DifferentiableFamily F)
include h

theorem velocity_eq (x : ℝ) :
    velocity F x = fderiv ℝ (uncurry F) (0,x) (1,0) := by
  exact ((h x).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 x))).deriv

theorem spatial (x : ℝ) : HasDerivAt (F 0) (fderiv ℝ (uncurry F) (0,x) (0,1)) x := by
  exact (h x).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x (0 : ℝ)).prodMk (hasDerivAt_id' x))

theorem base : Differentiable ℝ (F 0) :=
  fun x ↦ (h.spatial x).differentiableAt

/-- The derivative along a path is the sum of the parameter and spatial
contributions. The two coordinate directions are `(1,0)` and `(0,1)`. -/
theorem path {w : ℝ → ℝ} {b : ℝ} (hw : HasDerivAt w b 0) :
    HasDerivAt (fun τ ↦ F τ (w τ)) (velocity F (w 0) + b * deriv (F 0) (w 0)) 0 := by
  have hd := (h (w 0)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk hw)
  rw [show ((1,b) : ℝ × ℝ) = (1,0) + b • (0,1) by simp, map_add, map_smul,
    smul_eq_mul, ← h.velocity_eq, ← (h.spatial (w 0)).deriv] at hd
  exact hd

theorem parameter_hasDerivAt (j : ℕ) :
    HasDerivAt (fun τ ↦ (F τ)^[j] 0) (parameterDerivative F j) 0 := by
  induction j with
  | zero => simpa [parameterDerivative] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | succ j ih =>
    have hd := h.path ih
    simp only [parameterDerivative,iterate_succ_apply']
    exact hd.differentiableAt.hasDerivAt

theorem orbit : OrbitVelocity (F 0) (velocity F) (parameterDerivative F) where
  start := by simp [parameterDerivative]
  step j := by
    unfold parameterDerivative
    simp only [iterate_succ_apply']
    exact (h.path (h.parameter_hasDerivAt j)).deriv

/-- The comparison of the parameter and spatial derivatives at finite
time. The last denominator is the only nonvanishing assumption. -/
theorem normalized_eq (hm : deriv ((F 0)^[m]) (F 0 0) ≠ 0) :
    normalized F m = partialJ (F 0) (velocity F) m :=
  (h.orbit.telescope h.base hm).symm

theorem normalized_tendsto (hs : CriticalSummable (F 0))
    (hv : BoundedOnOrbit (F 0) (velocity F)) :
    Tendsto (normalized F) atTop (𝓝 (J (F 0) (velocity F))) := by
  exact (hs.partialJ_tendsto hv).congr (fun m ↦ (h.normalized_eq (hs.nonzero m)).symm)

theorem normalized_comparable (hs : CriticalSummable (F 0))
    (hv : BoundedOnOrbit (F 0) (velocity F)) (hne : J (F 0) (velocity F) ≠ 0) :
    ∀ᶠ m in atTop, |J (F 0) (velocity F)| / 2 ≤ |normalized F m| ∧
      |normalized F m| ≤ 2 * |J (F 0) (velocity F)| := by
  filter_upwards [hs.eventually_comparable hv hne] with m hm
  rwa [h.normalized_eq (hs.nonzero m)]

/-- Clearing the positive absolute denominator gives uniform constants
of comparison for the two derivatives themselves. -/
theorem derivatives_comparable (hs : CriticalSummable (F 0))
    (hv : BoundedOnOrbit (F 0) (velocity F)) (hne : J (F 0) (velocity F) ≠ 0) :
    ∀ᶠ m in atTop,
      |J (F 0) (velocity F)| / 2 * |deriv ((F 0)^[m]) (F 0 0)| ≤
        |parameterDerivative F (m+1)| ∧
      |parameterDerivative F (m+1)| ≤
        2 * |J (F 0) (velocity F)| * |deriv ((F 0)^[m]) (F 0 0)| := by
  filter_upwards [h.normalized_comparable hs hv hne] with m hm
  have hp := abs_pos.mpr (hs.nonzero m)
  rwa [normalized,abs_div,le_div_iff₀ hp,div_le_iff₀ hp] at hm

end DifferentiableFamily

/-- Joint C¹ regularity makes the partial parameter derivative continuous. -/
theorem velocity_continuous (h : ContDiff ℝ 1 (uncurry F)) : Continuous (velocity F) := by
  have hd := differentiableFamily_of_contDiff h
  rw [funext hd.velocity_eq]
  have hc : Continuous (fun x : ℝ ↦ ((0,x) : ℝ × ℝ)) := continuous_const.prodMk continuous_id
  exact ((h.continuous_fderiv one_ne_zero).comp hc).clm_apply continuous_const

/-- For a C¹ family with bounded critical orbit the absolute convergence
and the limit of the normalized parameter derivatives follow together. -/
theorem convergence_of_contDiff (h : ContDiff ℝ 1 (uncurry F))
    (hb : ∃ R : ℝ, ∀ j : ℕ, |(F 0)^[j] 0| ≤ R) (hs : CriticalSummable (F 0)) :
    Summable (fun j : ℕ ↦ |velocity F ((F 0)^[j] 0) / deriv ((F 0)^[j]) (F 0 0)|) ∧
      Tendsto (normalized F) atTop (𝓝 (J (F 0) (velocity F))) := by
  have hv := boundedOnOrbit_of_continuous (velocity_continuous h) hb
  exact ⟨hs.absolute hv,(differentiableFamily_of_contDiff h).normalized_tendsto hs hv⟩

/-- For the translated parameter `c+τ`, the velocity is the constant
function one, for every real order. -/
theorem velocity_shift (ℓ c : ℝ) :
    velocity (fun τ ↦ family ℓ (c+τ)) = fun _ ↦ 1 := by
  funext x
  exact (((hasDerivAt_id' (0 : ℝ)).const_add c).const_add (|x|^ℓ)).deriv

theorem contDiff_shift {ℓ : ℝ} (hℓ : 1 < ℓ) (c : ℝ) :
    ContDiff ℝ 1 (uncurry (fun τ ↦ family ℓ (c+τ))) := by
  have hd : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ ‖z.2‖ ^ ℓ + (c+z.1)) :=
    ((contDiff_norm_rpow (E := ℝ) hℓ).comp contDiff_snd).add
      (contDiff_const.add contDiff_fst)
  simpa only [Real.norm_eq_abs] using! hd

/-- A translation of the parameter leaves its derivative unchanged.
Apply the comparison for `τ ↦ f_{c+τ}` at `τ = 0` and use velocity one. -/
theorem family_normalized_eq {ℓ c : ℝ} (hℓ : 1 < ℓ) {m : ℕ}
    (hn : deriv ((family ℓ c)^[m]) c ≠ 0) :
    deriv (fun u ↦ (family ℓ u)^[m+1] 0) c / deriv ((family ℓ c)^[m]) c =
      partialJ (family ℓ c) (fun _ ↦ 1) m := by
  have hd := differentiableFamily_of_contDiff (contDiff_shift hℓ c)
  have ht := hd.normalized_eq (m := m) (by simpa only [add_zero,family_zero hℓ] using hn)
  rw [normalized,parameterDerivative,velocity_shift,
    deriv_comp_const_add (fun u ↦ (family ℓ u)^[m+1] 0) c 0] at ht
  simpa only [add_zero,family_zero hℓ] using ht

/-- The critical point first returns at time `m+1`. In this family the
critical value equals `c` and every intermediate spatial derivative is
nonzero, so the finite comparison stops at index `m`. -/
theorem family_first_return {ℓ c : ℝ} (hℓ : 1 < ℓ) (hh : FirstHit (family ℓ c) c m) :
    deriv (fun u ↦ (family ℓ u)^[m+1] 0) c / deriv ((family ℓ c)^[m]) c =
      ∑ j ∈ Finset.range (m+1), 1 / deriv ((family ℓ c)^[j]) c := by
  have hn := (hh.regular hℓ).deriv_ne (family_differentiable hℓ c)
  rw [family_normalized_eq hℓ hn,partialJ,family_zero hℓ]

end RealPowers.Historical
