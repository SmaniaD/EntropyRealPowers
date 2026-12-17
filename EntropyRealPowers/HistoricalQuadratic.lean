import Mathlib.Analysis.SpecialFunctions.Sqrt
import EntropyRealPowers.HistoricalSeriesFamily

/-!
# The quadratic map at the left endpoint

The critical orbit is 0, −2, 2, 2, … . We compute the normalized
parameter derivative up to any finite time and then pass to the limit.
The same number, 2/3, is the velocity of the difference between the
critical value and the negative preimage of the positive fixed point.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers.Historical

/-- The critical value is −2. After exactly one more step the orbit
is stationary at the positive fixed point. -/
theorem orbit_minus_two :
    family 2 (-2) 0 = -2 ∧ ∀ j : ℕ, (family 2 (-2))^[j+1] (-2) = 2 := by
  refine ⟨family_zero (by norm_num) _, ?_⟩
  intro j
  induction j with
  | zero => norm_num [family, Real.rpow_two, sq_abs]
  | succ j ih =>
    rw [iterate_succ_apply' _ (j+1), ih]
    norm_num [family, Real.rpow_two, sq_abs]

/-- Only the first factor in the product of derivatives is negative. -/
theorem derivative_minus_two (j : ℕ) :
    deriv ((family 2 (-2))^[j+1]) (-2) = -(4^(j+1)) := by
  have hd (x : ℝ) : deriv (family 2 (-2)) x = 2*x := by
    rw [family_deriv (by norm_num)]
    norm_num
  induction j with
  | zero => norm_num [hd]
  | succ j ih =>
    rw [deriv_iterate_succ (family_differentiable (by norm_num) _) _ (j+1),
      ih, orbit_minus_two.2 j, hd, pow_succ _ (j+1)]
    ring

theorem summable_minus_two : CriticalSummable (family 2 (-2)) := by
  apply criticalSummable_of_geometric (A := 1) (r := 4) (by norm_num) (by norm_num)
  rintro (_ | j) hj
  · omega
  · rw [orbit_minus_two.1, derivative_minus_two, abs_neg, abs_of_pos (by positivity), one_mul]

/-- Including the term of index zero, the partial sum is
1 − (1/4 + ⋯ + 1/4^m). The formula below also gives the exact error. -/
theorem partialJ_minus_two (m : ℕ) :
    partialJ (family 2 (-2)) (fun _ ↦ 1) m = 2/3 + (1/3) * ((4 : ℝ)⁻¹)^m := by
  unfold partialJ
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, orbit_minus_two.1, derivative_minus_two]
    simp only [div_neg, one_div]
    rw [← inv_pow, pow_succ]
    ring

/-- The limit of the elementary geometric sums agrees with the
absolutely convergent series defining J. -/
theorem J_minus_two : J (family 2 (-2)) (fun _ ↦ 1) = 2/3 := by
  have hlim := summable_minus_two.partialJ_tendsto (v := fun _ ↦ 1)
    ⟨1, fun j ↦ by norm_num⟩
  have hzero := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (4 : ℝ)⁻¹ by norm_num) (by norm_num)
  apply tendsto_nhds_unique hlim
  have ht : Tendsto (fun m : ℕ ↦ 2/3 + (1/3) * ((4 : ℝ)⁻¹)^m) atTop (𝓝 (2/3)) := by
    simpa only [mul_zero, add_zero] using
      (hzero.const_mul (1/3 : ℝ)).const_add (2/3 : ℝ)
  exact ht.congr (fun m ↦ (partialJ_minus_two m).symm)

/-- The finite calculation is already a comparison of the parameter
derivative of the (m+1)-st critical image with the spatial derivative
of the m-th iterate at the critical value. -/
theorem normalized_minus_two (m : ℕ) :
    deriv (fun u ↦ (family 2 u)^[m+1] 0) (-2) /
        deriv ((family 2 (-2))^[m]) (-2) =
      2/3 + (1/3) * ((4 : ℝ)⁻¹)^m := by
  have hd := summable_minus_two.nonzero m
  rw [orbit_minus_two.1] at hd
  exact (family_normalized_eq (by norm_num) hd).trans (partialJ_minus_two m)

/-- All derivatives in this ratio are taken at the same parameter.
Only the time m tends to infinity. -/
theorem normalized_limit_minus_two :
    Tendsto (fun m : ℕ ↦ deriv (fun u ↦ (family 2 u)^[m+1] 0) (-2) /
      deriv ((family 2 (-2))^[m]) (-2)) atTop (𝓝 (2/3 : ℝ)) := by
  rw [← J_minus_two]
  have ht := summable_minus_two.partialJ_tendsto (v := fun _ ↦ 1)
    ⟨1, fun j ↦ by norm_num⟩
  exact ht.congr (fun m ↦ (partialJ_minus_two m).trans (normalized_minus_two m).symm)

/-- The larger fixed point, used when 1 − 4c is nonnegative.
Both signs give preimages of this point. -/
def upperFixed (c : ℝ) := (1 + Real.sqrt (1 - 4*c)) / 2

theorem upperFixed_preimages {c : ℝ} (hc : c ≤ 1/4) :
    family 2 c (upperFixed c) = upperFixed c ∧
    family 2 c (-upperFixed c) = upperFixed c := by
  rw [family_even]
  have h : family 2 c (upperFixed c) = upperFixed c := by
    rw [family, Real.rpow_two, sq_abs, upperFixed]
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 - 4*c by linarith)]
  exact ⟨h, h⟩

theorem upperFixed_minus_two : upperFixed (-2) = 2 := by
  have h := Real.sqrt_sq (show (0 : ℝ) ≤ 3 by norm_num)
  norm_num at h
  norm_num [upperFixed, h]

/-- The positive fixed point is differentiable at the collision.
The denominator in the derivative of the square root is nonzero there. -/
theorem upperFixed_derivative : HasDerivAt upperFixed (-(1/3)) (-2) := by
  have h : HasDerivAt (fun c : ℝ ↦ 1 - 4*c) (-4) (-2) := by
    simpa using (((hasDerivAt_id' (-2 : ℝ)).const_mul 4).const_sub 1)
  have hd := ((h.sqrt (by norm_num)).const_add 1).div_const 2
  apply hd.congr_deriv
  have hs := Real.sqrt_sq (show (0 : ℝ) ≤ 3 by norm_num)
  norm_num at hs
  norm_num [hs]

/-- At c = −2 the negative preimage coincides with the critical
value. Their difference has velocity J(f,1) = 2/3. -/
theorem quadratic_collision :
    -upperFixed (-2) = -2 ∧
    HasDerivAt (fun c ↦ c - (-upperFixed c)) (J (family 2 (-2)) (fun _ ↦ 1)) (-2) ∧
    deriv (fun c ↦ c - (-upperFixed c)) (-2) = 2/3 := by
  rw [upperFixed_minus_two, J_minus_two]
  have h : HasDerivAt (fun c ↦ c - (-upperFixed c)) (2/3) (-2) := by
    apply ((hasDerivAt_id' _).sub upperFixed_derivative.neg).congr_deriv
    norm_num
  exact ⟨rfl, h, h.deriv⟩

/-! ## The convention a − x²

The reference on Collet–Eckmann parameters uses the map below. We
check directly that replacing a by −c and reflecting the space variable
keeps both derivatives in the normalized quotient unchanged.
-/

/-- The family with a critical maximum at zero. -/
def concaveQuadratic (a x : ℝ) := a - x^2

/-- Reflection interchanges the two quadratic maps and all their iterates. -/
theorem reflected_iterate (a x : ℝ) (j : ℕ) :
    (concaveQuadratic a)^[j] x = -((family 2 (-a))^[j] (-x)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply', concaveQuadratic, family,
      Real.rpow_two, sq_abs, neg_sq]
    ring

/-- The sign from the outer reflection cancels the sign from the inner one. -/
private theorem reflected_derivative (g : ℝ → ℝ) (y : ℝ) :
    deriv (fun u ↦ -g (-u)) y = deriv g (-y) := by
  change deriv (-(fun u ↦ g (-u))) y = _
  rw [deriv.neg, deriv_comp_neg, neg_neg]

/-- Taking the derivative with respect to the parameter gives the
same answer in the two conventions. -/
theorem reflected_parameter (a : ℝ) (j : ℕ) :
    deriv (fun u ↦ (concaveQuadratic u)^[j] 0) a =
      deriv (fun c ↦ (family 2 c)^[j] 0) (-a) := by
  have h : (fun u ↦ (concaveQuadratic u)^[j] 0) =
      (fun u ↦ -((family 2 (-u))^[j] 0)) := by
    funext u
    rw [reflected_iterate, neg_zero]
  rw [h]
  exact reflected_derivative (fun c ↦ (family 2 c)^[j] 0) a

/-- The spatial derivative also agrees, now at the corresponding
critical values a and −a. -/
theorem reflected_spatial (a : ℝ) (j : ℕ) :
    deriv ((concaveQuadratic a)^[j]) (concaveQuadratic a 0) =
      deriv ((family 2 (-a))^[j]) (family 2 (-a) 0) := by
  have h : (concaveQuadratic a)^[j] = fun u ↦ -((family 2 (-a))^[j] (-u)) :=
    funext fun u ↦ reflected_iterate a u j
  have he : -(concaveQuadratic a 0) = family 2 (-a) 0 := by
    rw [family_zero (by norm_num)]
    simp [concaveQuadratic]
  rw [h, reflected_derivative, he]

theorem reflected_summability (a : ℝ) :
    CriticalSummable (concaveQuadratic a) ↔ CriticalSummable (family 2 (-a)) := by
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [← reflected_spatial]
      exact h.nonzero j
    · simpa only [reflected_spatial] using h.summable
  · intro h
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [reflected_spatial]
      exact h.nonzero j
    · simp only [reflected_spatial]
      exact h.summable

/-- The two series for velocity one agree term by term. -/
theorem reflected_J (a : ℝ) :
    J (concaveQuadratic a) (fun _ ↦ 1) = J (family 2 (-a)) (fun _ ↦ 1) := by
  simp only [J, reflected_spatial]

end RealPowers.Historical
