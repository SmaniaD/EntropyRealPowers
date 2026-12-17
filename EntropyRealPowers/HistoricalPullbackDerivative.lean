import EntropyRealPowers.HistoricalPullbackMatrix
import EntropyRealPowers.Inverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The inverse branches in the finite pullback

Let the critical value first land at zero after `m` steps. Its orbit up to
but excluding that landing is a vector in `Fin m → ℝ`. In particular the
coordinate with index zero is the first critical image, not the critical
point. We keep the signs of this vector fixed as the critical value and
the other coordinates move.

The input to each inverse power is strictly positive at the orbit vector.
This gives a common neighborhood on which every preimage is on the
prescribed branch. We differentiate the inverse identity there, obtaining
the Fréchet derivative and then its matrix in the coordinate basis.
-/

open Function Filter Topology Matrix
noncomputable section

namespace RealPowers.Pullback

variable {ℓ c x : ℝ} {m : ℕ}

/-- The coordinate indexed by `i` is the critical image numbered `i+1`. -/
def point (ℓ c : ℝ) (m : ℕ) (i : Fin m) := (family ℓ c)^[i.val] c

theorem point_eq (hℓ : 1 < ℓ) (c : ℝ) (i : Fin m) :
    point ℓ c m i = (family ℓ c)^[i.val + 1] 0 := by
  rw [iterate_succ_apply, family_zero hℓ, point]

theorem point_first (hm : 0 < m) (ℓ c : ℝ) :
    coordinate m 0 (point ℓ c m) = c := by
  rw [coordinate_lt hm]
  rfl

/-- The terminal coordinate convention agrees with the orbit also at
the step from the last moving coordinate to the critical point. -/
theorem point_next (hp : FirstHit (family ℓ c) c m) (i : Fin m) :
    coordinate m (i.val + 1) (point ℓ c m) = family ℓ c (point ℓ c m i) := by
  change _ = family ℓ c ((family ℓ c)^[i.val] c)
  rw [← iterate_succ_apply' (family ℓ c)]
  by_cases hi : i.val + 1 < m
  · rw [coordinate_lt hi]
    rfl
  · have he : i.val + 1 = m := by omega
    rw [he, coordinate_ge le_rfl]
    change 0 = (family ℓ c)^[i.val + 1] c
    rw [he, hp.hit]

theorem point_gap (hp : FirstHit (family ℓ c) c m) (i : Fin m) :
    (coordinate m (i.val + 1) - coordinate m 0) (point ℓ c m) = |point ℓ c m i| ^ ℓ := by
  rw [sub_apply, point_next hp, point_first (Nat.zero_lt_of_lt i.isLt),
    family, add_sub_cancel_right]

/-- On positive inputs this is the inverse power with the sign of `x`.
The case `x = 0` will be excluded at every moving coordinate. -/
def signedRoot (ℓ x z : ℝ) := signed (decide (x < 0)) (z ^ alpha ℓ)

theorem signedRoot_at_power (hℓ : 1 < ℓ) (x : ℝ) :
    signedRoot ℓ x (|x| ^ ℓ) = x := by
  rw [signedRoot, pow_root hℓ (abs_nonneg x), signed_recover]

theorem signedRoot_power (hℓ : 1 < ℓ) (x : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    |signedRoot ℓ x z| ^ ℓ = z := by
  rw [signedRoot, signed_abs _ (Real.rpow_nonneg hz _), root_pow hℓ hz]

/-- The moving critical value is subtracted before applying the inverse
power. The fixed parameter `c` only selects the signs of the branches. -/
def Φ (ℓ c : ℝ) (m : ℕ) (y : Fin m → ℝ) (i : Fin m) :=
  signedRoot ℓ (point ℓ c m i) ((coordinate m (i.val + 1) - coordinate m 0) y)

theorem fixed (hℓ : 1 < ℓ) (hp : FirstHit (family ℓ c) c m) :
    Φ ℓ c m (point ℓ c m) = point ℓ c m := by
  funext i
  rw [Φ, point_gap hp, signedRoot_at_power hℓ]

/-- Simultaneously for all rows we have the specified sign and the
preimage identity in a neighborhood of the fixed vector. -/
theorem local_preimages (hℓ : 1 < ℓ) (hp : FirstHit (family ℓ c) c m) :
    ∀ᶠ y in 𝓝 (point ℓ c m), ∀ i : Fin m,
      (Φ ℓ c m y i < 0 ↔ point ℓ c m i < 0) ∧ Φ ℓ c m y i ≠ 0 ∧
      |Φ ℓ c m y i| ^ ℓ + coordinate m 0 y = coordinate m (i.val + 1) y := by
  apply eventually_all.mpr
  intro i
  have hx : point ℓ c m i ≠ 0 := hp.avoids i.val i.isLt
  have hz : 0 < (coordinate m (i.val + 1) - coordinate m 0) (point ℓ c m) := by
    rw [point_gap hp]
    exact Real.rpow_pos_of_pos (abs_pos.mpr hx) _
  filter_upwards [(coordinate m (i.val + 1) - coordinate m 0).continuous.continuousAt
    |>.eventually (lt_mem_nhds hz)] with y hy
  have hy' : 0 < (coordinate m (i.val + 1) - coordinate m 0) y := hy
  have hr := Real.rpow_pos_of_pos hy' (alpha ℓ)
  refine ⟨(signed_lt (decide (point ℓ c m i < 0)) hr).trans decide_eq_true_iff, signed_ne _ hr, ?_⟩
  rw [Φ, signedRoot_power hℓ _ hy'.le, sub_apply, sub_add_cancel]

/-- Differentiate `f_c(signedRoot(z)) = z + c`. The derivative on the
left is the product of the forward and inverse derivatives. -/
theorem signedRoot_hasDerivAt (hℓ : 1 < ℓ) (c : ℝ) (hx : x ≠ 0) :
    HasDerivAt (signedRoot ℓ x) (deriv (family ℓ c) x)⁻¹ (|x| ^ ℓ) := by
  have hpos := Real.rpow_pos_of_pos (abs_pos.mpr hx) ℓ
  have hg : DifferentiableAt ℝ (signedRoot ℓ x) (|x| ^ ℓ) := by
    have hd := (Real.hasDerivAt_rpow_const (p := alpha ℓ) (Or.inl hpos.ne')).differentiableAt
    unfold signedRoot
    generalize decide (x < 0) = b
    cases b
    · exact hd
    · exact hd.neg
  have he : family ℓ c ∘ signedRoot ℓ x =ᶠ[𝓝 (|x| ^ ℓ)] fun z ↦ z + c := by
    filter_upwards [lt_mem_nhds hpos] with z hz
    exact congrArg (· + c) (signedRoot_power hℓ x (le_of_lt hz))
  have hf := (family_differentiable hℓ c (signedRoot ℓ x (|x| ^ ℓ))).hasDerivAt
  have hmul := (hf.comp _ hg.hasDerivAt).unique
    (((hasDerivAt_id' _).add_const c).congr_of_eventuallyEq he)
  rw [signedRoot_at_power hℓ] at hmul
  apply hg.hasDerivAt.congr_deriv
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hmul)

/-- Each row is the difference of two projections multiplied by the
signed reciprocal derivative. -/
def differential (w : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ w i • (coordinate m (i.val + 1) - coordinate m 0)

/-- The full Fréchet derivative of the pullback at its fixed point. -/
theorem hasFDerivAt (hℓ : 1 < ℓ) (hp : FirstHit (family ℓ c) c m) :
    HasFDerivAt (Φ ℓ c m) (differential (weights (family ℓ c) c m)) (point ℓ c m) := by
  unfold Φ differential
  apply hasFDerivAt_pi.mpr
  intro i
  have hx : point ℓ c m i ≠ 0 := hp.avoids i.val i.isLt
  exact (signedRoot_hasDerivAt hℓ c hx).comp_hasFDerivAt_of_eq (point ℓ c m)
    (coordinate m (i.val + 1) - coordinate m 0).hasFDerivAt (point_gap hp i).symm

/-- The explicit action on an arbitrary variation, including the last
row where `coordinate m m h = 0`. -/
theorem fderiv_apply (hℓ : 1 < ℓ) (hp : FirstHit (family ℓ c) c m)
    (h : Fin m → ℝ) (i : Fin m) :
    fderiv ℝ (Φ ℓ c m) (point ℓ c m) h i =
      (coordinate m (i.val + 1) h - coordinate m 0 h) / deriv (family ℓ c) (point ℓ c m i) := by
  rw [(hasFDerivAt hℓ hp).fderiv, div_eq_inv_mul]
  rfl

/-- In the coordinate basis this derivative is exactly the matrix
whose determinant we computed by elimination. -/
theorem matrix_fderiv (hℓ : 1 < ℓ) (hp : FirstHit (family ℓ c) c m) :
    LinearMap.toMatrix' (fderiv ℝ (Φ ℓ c m) (point ℓ c m)).toLinearMap =
      jacobian (weights (family ℓ c) c m) := by
  apply Matrix.mulVecLin_injective
  rw [LinearMap.mulVecLin_toMatrix']
  apply LinearMap.ext
  intro h
  funext i
  rw [Matrix.mulVecLin_apply, jacobian_apply, (hasFDerivAt hℓ hp).fderiv]
  rfl

end RealPowers.Pullback
