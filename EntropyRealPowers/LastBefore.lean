import EntropyRealPowers.LastCoefficients

/-!
# A meeting strictly above the partner

The analytic contradiction starts with three positive terms whose sum
is at most `5.48`. We separate the intervals for the logarithmic length.
For the two longer intervals two applications of the arithmetic-geometric
mean inequality give a contradiction. On the short one the estimate gives
a small derivative, which is incompatible with the starting position.
-/

noncomputable section

namespace RealPowers.Last.Before

open Real Set Numerics

/-- A version of the arithmetic-geometric mean inequality in which the
first two numbers coincide. The rational number `r` can be any certified
lower bound for the cube root of their product. -/
theorem mean_pair {x y r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (h : r ^ 3 ≤ x ^ 2 * y) :
    3 * r ≤ 2 * x + y := by
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hx)).mp
  linarith only [h, mul_nonneg (sq_nonneg (x - r)) (show 0 ≤ 2 * x + r by positivity)]

/-- After the two-variable arithmetic-geometric mean step the remaining
ratio is `t = sqrt(q/z)`. Grouping the four nonconstant terms in pairs
leaves a lower bound independent of this ratio. -/
theorem mean_bound {a b t m n : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hm' : m ^ 3 ≤ 4 * a) (hn' : n ^ 3 ≤ 2 * b * a ^ 2) :
    2 + a * b + 3 * m + 3 * n ≤ (2 + a / t ^ 2) * (1 + 2 * t + b * t ^ 2) := by
  have h₁ := mean_pair (show 0 < 2 * t by positivity) (y := a / t ^ 2)
    hm (hm'.trans_eq (by field_simp; norm_num))
  have h₂ := mean_pair (div_pos ha ht) (y := 2 * b * t ^ 2)
    hn (hn'.trans_eq (by field_simp))
  have he : (2 + a / t ^ 2) * (1 + 2 * t + b * t ^ 2) =
      2 + a * b + (2 * (2 * t) + a / t ^ 2) + (2 * (a / t) + 2 * b * t ^ 2) := by
    field_simp
    ring
  linarith only [he, h₁, h₂]

theorem first_row {t : ℝ} (ht : 0 < t) :
    5.50 < (2 + 0.112 / t ^ 2) * (1 + 2 * t + 1.6 * t ^ 2) := by
  apply lt_of_lt_of_le _ (mean_bound (by norm_num) ht
    (show (0 : ℝ) ≤ 0.765 by norm_num) (show (0 : ℝ) ≤ 0.342 by norm_num)
    (by norm_num) (by norm_num))
  norm_num

theorem second_row {t : ℝ} (ht : 0 < t) :
    5.72 < (2 + 0.14 / t ^ 2) * (1 + 2 * t + 1.2 * t ^ 2) := by
  apply lt_of_lt_of_le _ (mean_bound (by norm_num) ht
    (show (0 : ℝ) ≤ 0.824 by norm_num) (show (0 : ℝ) ≤ 0.3609 by norm_num)
    (by norm_num) (by norm_num))
  norm_num

variable {U z L d' a b : ℝ}

/-- Denominator of the last term, after replacing the endpoint
of the prefix by its displacement bound. -/
def denominator (U z L d' : ℝ) : ℝ :=
  (M' U - 1) * (1 - 2 / z) - d' * L

/-- The three-term bound in the paper. Here `z = U/p` and `L` denotes the
positive inverse derivative called `λ` there. -/
def Three (U z L d' : ℝ) : Prop :=
  U / L + z + z * L / denominator U z L d' ≤ 5.48

/-- The reduction to a single positive number `t`. We keep the
denominator positive before using the square inequality. -/
theorem reduce_three (hu : 0 < U) (hz : 2 < z) (hL : 0 < L)
    (hden : 0 < denominator U z L d') (h : Three U z L d')
    (hb : 0 < b) (ha' : a * (M' U - 1) ≤ U) (hb' : b ≤ d') :
    ∃ t : ℝ, 0 < t ∧ (2 + a / t ^ 2) * (1 + 2 * t + b * t ^ 2) ≤ 5.48 := by
  have hz' : 0 < z := by linarith
  have hM : 0 < M' U - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (add_pos zero_lt_one hu))
  let A := (M' U - 1) * (1 - 2 / z)
  have hA : 0 < A := mul_pos hM (sub_pos.mpr ((div_lt_one hz').mpr hz))
  let q := U / A
  have hq : 0 < q := div_pos hu hA
  let t := Real.sqrt (q / z)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hq hz')
  have hts : t ^ 2 = q / z := Real.sq_sqrt (div_pos hq hz').le
  have he : z * t ^ 2 = q := by rw [hts, mul_div_cancel₀ _ hz'.ne']
  have hq' : q * A = U := div_mul_cancel₀ _ hA.ne'
  have hz₁ : 2 + a / t ^ 2 ≤ z := by
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity : 0 < t ^ 2)]
    apply (mul_le_mul_iff_right₀ hM).mp
    have hx : (M' U - 1) * ((z - 2) * t ^ 2) = U := by
      apply Eq.trans _ hq'
      rw [hts]
      unfold A
      field_simp
    linarith only [hx, ha']
  let R := U / L - d' * q
  have hR : R = q * denominator U z L d' / L := by
    apply (eq_div_iff hL.ne').mpr
    change (U / L - d' * q) * L = q * (A - d' * L)
    rw [sub_mul, div_mul_cancel₀ _ hL.ne']
    linarith only [hq']
  have hp : 0 < R := hR.symm ▸ div_pos (mul_pos hq hden) hL
  have hf : R * (z * L / denominator U z L d') = z * q := by
    rw [hR]
    field_simp
  have hs : 2 * z * t ≤ R + z * L / denominator U z L d' := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hf, sq_nonneg (R - z * t), congrArg (fun x => z * x) he]
  refine ⟨t, ht, ?_⟩
  apply (mul_le_mul_of_nonneg_right hz₁ (by positivity : 0 ≤ 1 + 2 * t + b * t ^ 2)).trans
  unfold R at hs
  unfold Three at h
  linarith only [h, hs, mul_le_mul_of_nonneg_right hb' hq.le,
    congrArg (fun x => b * x) he]

/-- The function `a (exp (1+u)-1)` is convex. It suffices to compare it
with `u` at the two endpoints. -/
theorem chord_lower {x y : ℝ} (ha : 0 < a) (hxy : x < y)
    (h₁ : a * (M' x - 1) ≤ x) (h₂ : a * (M' y - 1) ≤ y) (hx : x ≤ U) (hy : U ≤ y) :
    a * (M' U - 1) ≤ U := by
  have hd := sub_pos.mpr hxy
  let t := (U - x) / (y - x)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hd.le
  have ht' : 0 ≤ 1 - t :=
    sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))
  have he : (1 - t) * x + t * y = U := by
    unfold t
    field_simp
    ring
  have h := convexOn_exp.2 (mem_univ (1 + x)) (mem_univ (1 + y)) ht' ht (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h
  rw [show (1 - t) * (1 + x) + t * (1 + y) = 1 + U by linarith only [he]] at h
  unfold M' at *
  linarith only [he, mul_le_mul_of_nonneg_left h ha.le, mul_le_mul_of_nonneg_left h₁ ht',
    mul_le_mul_of_nonneg_left h₂ ht]

/-- The other coefficient decreases with the logarithmic length. Again
we use a chord, this time between `-y` and zero. -/
theorem slope_lower {y : ℝ} (hu : 0 < U) (hy : U ≤ y) :
    (1 - exp (-y)) / y ≤ (1 - exp (-U)) / U := by
  have hy' := hu.trans_le hy
  have ht : 0 ≤ 1 - U / y := sub_nonneg.mpr ((div_le_one hy').mpr hy)
  have h := convexOn_exp.2 (mem_univ 0) (mem_univ (-y)) ht (div_pos hu hy').le
    (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    mul_neg, div_mul_cancel₀ _ hy'.ne'] at h
  rw [div_le_div_iff₀ hy' hu]
  have h₁ := mul_le_mul_of_nonneg_right h hy'.le
  rw [add_mul, sub_mul, div_mul_cancel₀ _ hy'.ne', mul_right_comm (U / y),
    div_mul_cancel₀ _ hy'.ne'] at h₁
  linarith only [h₁]

/-- A lower bound on the coefficient in the denominator of the third term. -/
def depth (u : ℝ) : ℝ := 1 + (1 - exp (-u)) / u - 0.277 * u

theorem depth_lower {y : ℝ} (hu : 0 < U) (hy : U ≤ y) (h : b ≤ depth y) : b ≤ depth U := by
  unfold depth at *
  linarith only [slope_lower hu hy, hy, h]

theorem depth_first : 1.6 ≤ depth 0.50 := by
  have h : exp (-0.50) < 0.61 := by apply exp_upper (-1) <;> norm_num [lower, series]
  unfold depth
  norm_num at h ⊢
  linarith

theorem depth_second : 1.2 ≤ depth 1.28 := by
  have h : exp (-1.28) < 0.28 := by apply exp_upper (-2) <;> norm_num [lower, series]
  unfold depth
  norm_num at h ⊢
  linarith

theorem depth_short : 1.7 ≤ depth 0.30 := by
  have h : exp (-0.30) < 0.75 := by apply exp_upper (-1) <;> norm_num [lower, series]
  unfold depth
  norm_num at h ⊢
  linarith

theorem scale_first (hl : 0.30 ≤ U) (hr : U ≤ 0.50) : 0.112 * (M' U - 1) ≤ U := by
  have h₁ : M' 0.30 < 1 + 0.30 / 0.112 := by
    unfold M'
    apply exp_upper 1 <;> norm_num [lower, series]
  have h₂ : M' 0.50 < 1 + 0.50 / 0.14 := by
    unfold M'
    apply exp_upper 2 <;> norm_num [lower, series]
  apply chord_lower (by norm_num) (by norm_num : (0.30 : ℝ) < 0.50) _ _ hl hr
  · norm_num at h₁ ⊢
    linarith only [h₁]
  · norm_num at h₂ ⊢
    linarith only [h₂]

theorem scale_second (hl : 0.50 ≤ U) (hr : U ≤ 1.28) : 0.14 * (M' U - 1) ≤ U := by
  have h₁ : M' 0.50 < 1 + 0.50 / 0.14 := by
    unfold M'
    apply exp_upper 2 <;> norm_num [lower, series]
  have h₂ : M' 1.28 < 1 + 1.28 / 0.14 := by
    unfold M'
    apply exp_upper 3 <;> norm_num [lower, series]
  apply chord_lower (by norm_num) (by norm_num : (0.50 : ℝ) < 1.28) _ _ hl hr
  · norm_num at h₁ ⊢
    linarith only [h₁]
  · norm_num at h₂ ⊢
    linarith only [h₂]

/-- The three-term bound cannot hold in the two longer intervals. -/
theorem length_small (hu : 0 < U) (hu' : U ≤ 1.28) (hz : 2 < z) (hL : 0 < L)
    (hden : 0 < denominator U z L d') (h : Three U z L d') (hd : depth U ≤ d') :
    U < 0.30 := by
  by_contra! he
  rcases le_total U 0.50 with hx | hx
  · obtain ⟨t, ht, h₁⟩ := reduce_three hu hz hL hden h (by norm_num)
      (scale_first he hx) ((depth_lower hu hx depth_first).trans hd)
    linarith only [first_row ht, h₁]
  · obtain ⟨t, ht, h₂⟩ := reduce_three hu hz hL hden h (by norm_num)
      (scale_second hx hu') ((depth_lower hu hu' depth_second).trans hd)
    linarith only [second_row ht, h₂]

/-- When `U` is small the second and third terms alone give
`8 L < exp(1+U)-1`. -/
theorem eight_derivative (hu : 0 < U) (hz : 2 < z) (hL : 0 < L)
    (hden : 0 < denominator U z L d') (h : Three U z L d') (hd : 1.7 ≤ d') :
    8 * L < M' U - 1 := by
  have hz' : 0 < z := by linarith
  unfold Three at h
  have ht : z * L / denominator U z L d' ≤ 5.48 - z := by
    linarith only [h, div_pos hu hL]
  have hgap := (div_pos (mul_pos hz' hL) hden).trans_le ht
  have h₁ := (div_le_iff₀ hden).mp ht
  have h₂ : z * (z + 1.7 * (5.48 - z)) * L ≤ (M' U - 1) * ((5.48 - z) * (z - 2)) := by
    have he : z * denominator U z L d' = (M' U - 1) * (z - 2) - z * d' * L := by
      unfold denominator
      field_simp
    linarith only [mul_le_mul_of_nonneg_left h₁ hz'.le,
      congrArg (fun x => (5.48 - z) * x) he,
      mul_le_mul_of_nonneg_right hd (mul_pos (mul_pos hgap hz') hL).le]
  have h₃ : 8 * ((5.48 - z) * (z - 2)) < z * (z + 1.7 * (5.48 - z)) := by
    linarith only [sq_nonneg (14.6 * z - 50.524)]
  apply (mul_lt_mul_iff_left₀ (mul_pos hgap (sub_pos.mpr hz))).mp
  linarith only [h₂, mul_lt_mul_of_pos_right h₃ hL]

theorem derivative_small (hu : 0 < U) (hu' : U ≤ 1.28) (hz : 2 < z) (hL : 0 < L)
    (hden : 0 < denominator U z L d') (h : Three U z L d') (hd : depth U ≤ d') :
    L < 0.34 := by
  have he := length_small hu hu' hz hL hden h hd
  have hb := (depth_lower hu he.le depth_short).trans hd
  have hm : M' U < 3.68 := by
    apply lt_of_le_of_lt (Real.exp_le_exp.mpr (show 1 + U ≤ 1.30 by linarith))
    apply exp_upper 1 <;> norm_num [lower, series]
  linarith only [hm, eight_derivative hu hz hL hden h hb]

/-- Compare the position cost at `L` and at `0.34` by the tangent
inequality for the logarithm of their ratio. -/
theorem position_cost (hL : 0 < L) (hL' : L ≤ 0.34) :
    0.86 < 1 / L + log L - 1 := by
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < 0.34 / L by positivity)
  rw [Real.log_div (by norm_num) hL.ne'] at h₁
  have h₂ : -1.079 < log 0.34 := by apply log_lower (-2) <;> norm_num [lower, series]
  have h₃ : 1.94 ≤ 0.66 / L := by
    rw [le_div_iff₀ hL]
    linarith only [hL']
  rw [div_eq_mul_inv] at h₁ h₃ ⊢
  linarith only [h₁, h₂, h₃]

/-- If the starting position satisfies the bound supplied by the
subdiagonal property of the inverse, the short interval also leads
to a contradiction. -/
theorem exclude_three {p τ : ℝ} (hu : 0 < U) (hu' : U ≤ 1.28) (hz : 2 < z) (hL : 0 < L)
    (hp : 0 < p) (hp' : 2 * p < U) (ht : τ ≤ 5.48)
    (hden : 0 < denominator U z L d') (h : Three U z L d') (hd : depth U ≤ d')
    (hx : L < 1 → 1 - τ * p * L < L - L * log L) : False := by
  have he := length_small hu hu' hz hL hden h hd
  have hl := derivative_small hu hu' hz hL hden h hd
  have h₁ := position_cost hL hl.le
  have h₂ := mul_lt_mul_of_pos_right h₁ hL
  rw [sub_mul, add_mul, div_mul_cancel₀ _ hL.ne'] at h₂
  have h₃ : τ * p < 0.822 := by
    linarith only [he, hp', mul_le_mul_of_nonneg_right ht hp.le]
  linarith only [hx (by linarith), h₂, mul_lt_mul_of_pos_right h₃ hL, hL]

end RealPowers.Last.Before
