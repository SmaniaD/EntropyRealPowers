import EntropyRealPowers.LastRoom

/-!
# Excluding a short interval at the partner

Write `x = K₀ r`. The right side of the first constraint decreases in
`x`. For `U ≤ 0.42` it is already too small at `x = 1`. For the other
lengths the second constraint forces `x > 1.6`. Using this stronger
lower bound in the first constraint gives the contradiction.
-/

noncomputable section

namespace RealPowers.Last.Short

open Real Set Numerics

/-- The factor in the first constraint after removing `D U`. -/
def first (k M x : ℝ) : ℝ := (1 - x / k) * (M - 1 + M * φ x)

/-- The variable factor in the second constraint. -/
def second (k x : ℝ) : ℝ := (1 - x / k) * (1 - 1 / x) ^ 2

variable {k M x y : ℝ}

/-- This polynomial identity replaces the comparison with a cube root.
The coefficient `5` is a convenient common upper bound on `K₀`. -/
theorem derivative_sign (hk : k ≤ 5) (hx : 1 ≤ x) : k ≤ 2 * x + k / x ^ 2 := by
  have hx' := zero_lt_one.trans_le hx
  have h₁ := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (one_le_pow₀ hx (n := 2)))
  have h₂ := mul_nonneg (sq_nonneg (x - 5 / 3)) (show 0 ≤ 2 * x + 5 / 3 by positivity)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith only [h₁, h₂]

theorem deriv_φ (hx : 0 < x) : HasDerivAt φ ((x ^ 2 - 1) / (4 * x ^ 2)) x := by
  have hi := hasDerivAt_id' x
  apply (((hi.sub_const 1).pow 2).div (hi.const_mul 4)
    (mul_pos (by norm_num : (0 : ℝ) < 4) hx).ne').congr_deriv
  norm_num
  field_simp
  ring

theorem deriv_first (hk : 0 < k) (hx : 0 < x) (M : ℝ) :
    HasDerivAt (fun u => -first k M u)
      ((M * (2 * x + k / x ^ 2 - k + 2) - 4) / (4 * k)) x := by
  have hi := hasDerivAt_id' x
  apply ((((hi.div_const k).const_sub 1).mul
    (((deriv_φ hx).const_mul M).const_add (M - 1))).neg).congr_deriv
  unfold φ
  field_simp
  ring

/-- The first constraint becomes weaker when `K₀ r` is decreased,
as long as it remains at least one. -/
theorem first_decreasing (hk : 0 < k) (hk' : k ≤ 5) (hm : 2 ≤ M)
    (hx : 1 ≤ x) (hxy : x ≤ y) : first k M y ≤ first k M x := by
  apply neg_le_neg_iff.mp
  apply le_of_nonneg_deriv hxy (fun u hu =>
    deriv_first hk (zero_lt_one.trans_le (hx.trans hu.1)) M)
  intro u hu
  apply div_nonneg _ (by positivity)
  have h₁ : 2 ≤ 2 * u + k / u ^ 2 - k + 2 := by
    linarith only [derivative_sign hk' (hx.trans hu.1)]
  linarith only [mul_le_mul hm h₁ (by norm_num) (by linarith only [hm])]

theorem deriv_second (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (second k) ((x - 1) * (2 * k - x - x ^ 2) / (k * x ^ 3)) x := by
  have hi := hasDerivAt_id' x
  apply (((hi.div_const k).const_sub 1).mul
    ((((hasDerivAt_const x (1 : ℝ)).div hi hx.ne').const_sub 1).pow 2)).congr_deriv
  norm_num
  field_simp
  ring

theorem second_increasing (hk : 2.1 ≤ k) (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1.6) :
    second k x ≤ second k y := by
  have hk' : 0 < k := by linarith
  apply le_of_nonneg_deriv hxy (fun u hu =>
    deriv_second hk' (zero_lt_one.trans_le (hx.trans hu.1)))
  intro u hu
  have hu' := hx.trans hu.1
  have hu₀ := zero_lt_one.trans_le hu'
  have hu₂ := hu.2.trans hy
  apply div_nonneg (mul_nonneg (sub_nonneg.mpr hu') _) (by positivity)
  linarith only [hk, hu₂, pow_le_pow_left₀ hu₀.le hu₂ 2]

theorem second_upper (hk : 2.1 ≤ k) (hk' : k ≤ 4.7) (hx : 1 ≤ x) (hx' : x ≤ 1.6) :
    second k x ≤ 0.093 := by
  apply (second_increasing hk hx hx' le_rfl).trans
  have h₁ := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1.6 by norm_num)
    (show 0 < k by linarith) hk'
  unfold second
  norm_num at h₁ ⊢
  linarith only [h₁]

/-- A chord for `exp (1+U)` between `0.42` and `0.48`. -/
theorem short_chord {U : ℝ} (hl : 0.42 ≤ U) (hr : U ≤ 0.48) :
    M' U ≤ 4.14 + (4.394 - 4.14) * ((U - 0.42) * 50 / 3) := by
  let t := (U - 0.42) * 50 / 3
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (sub_nonneg.mpr hl) (by norm_num)) (by norm_num)
  have ht' : 0 ≤ 1 - t := by unfold t; linarith
  have h₁ : exp 1.42 < 4.14 := by apply exp_upper 2 <;> norm_num [lower, series]
  have h₂ : exp 1.48 < 4.394 := by apply exp_upper 2 <;> norm_num [lower, series]
  have h₃ := convexOn_exp.2 (mem_univ 1.42) (mem_univ 1.48) ht' ht (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h₃
  rw [show (1 - t) * 1.42 + t * 1.48 = 1 + U by unfold t; ring] at h₃
  change exp (1 + U) ≤ 4.14 + (4.394 - 4.14) * t
  linarith only [h₃, mul_le_mul_of_nonneg_left h₁.le ht', mul_le_mul_of_nonneg_left h₂.le ht]

/-- We use the chord of the exponential and the actual quadratic term.
The desired strict comparison holds all the way to both endpoints. -/
theorem short_ratio {U : ℝ} (hl : 0.42 ≤ U) (hr : U ≤ 0.48) :
    5.56 * (M' U - 1 + U ^ 2 / 2) * 0.093 < 4 * U := by
  linarith only [hl, hr, short_chord hl hr,
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

variable {v : Data} {p : Prefix}

theorem gap_large (h : Bounds v) (e : Estimates v) (a : Constraints v)
    (hl : 0.42 ≤ v.U) (hr : v.U ≤ 0.48) : 1.6 < K₀ v.α * r v := by
  by_contra! hsmall
  have hK := K₀_lower h
  have hK' : 0 < K₀ v.α := by linarith
  have hb := second_upper hK.le e.upper.le a.gap.le hsmall
  rw [second, mul_div_cancel_left₀ _ hK'.ne'] at hb
  have hpos : 0 ≤ M' v.U - 1 + v.U ^ 2 / 2 :=
    add_nonneg (sub_nonneg.mpr (M'_gt h).le) (by positivity)
  have ha := mul_le_mul_of_nonneg_right e.product.le hpos
  have hc := mul_le_mul ha hb (mul_nonneg (sub_nonneg.mpr a.r_lt.le) (sq_nonneg _))
    (mul_nonneg (by norm_num) hpos)
  exact (not_lt_of_ge (a.two.trans hc)) (short_ratio hl hr)

/-- Once we know a lower bound on `K₀ r`, insert it in the first
constraint. The result depends only on `U`, `α` and that lower bound. -/
theorem first_at (h : Bounds v) (e : Estimates v) (a : Constraints v)
    (hx : 1 ≤ x) (hxr : x ≤ K₀ v.α * r v) :
    1 < v.U * (D v.α * (1 - x / K₀ v.α)) * (M' v.U - 1 + M' v.U * φ x) := by
  have hK : 0 < K₀ v.α := by linarith only [K₀_lower h]
  have hM : 2 ≤ M' v.U :=
    (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right h.U_pos.le)))
  have h₁ := first_decreasing hK (show K₀ v.α ≤ 5 by linarith only [e.upper]) hM hx hxr
  rw [first, first, mul_div_cancel_left₀ _ hK.ne'] at h₁
  linarith only [a.one, mul_le_mul_of_nonneg_left h₁ (mul_pos (D_pos h) h.U_pos).le]

theorem exclude_shorter (h : Bounds v) (e : Estimates v) (a : Constraints v)
    (hu : v.U ≤ 0.42) : False := by
  have hf := first_at h e a le_rfl a.gap.le
  have hM : M' v.U < 4.14 := by
    apply lt_of_le_of_lt (Real.exp_le_exp.mpr (show 1 + v.U ≤ 1.42 by linarith))
    apply exp_upper 2 <;> norm_num [lower, series]
  rw [show φ 1 = 0 by norm_num [φ], mul_zero, add_zero] at hf
  have h₁ := mul_le_mul_of_nonneg_left e.first.le h.U_pos.le
  have h₂ : v.U * (D v.α * (1 - 1 / K₀ v.α)) ≤ 0.42 * 0.75 := by
    linarith only [hu, h₁]
  linarith only [hf, hM, mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr (M'_gt h).le)]

theorem exclude_middle (h : Bounds v) (e : Estimates v) (a : Constraints v)
    (hl : 0.42 ≤ v.U) (hu : v.U ≤ 0.48) : False := by
  have hf := first_at h e a (by norm_num) (gap_large h e a hl hu).le
  have hM : M' v.U < 4.394 := by
    apply lt_of_le_of_lt (Real.exp_le_exp.mpr (show 1 + v.U ≤ 1.48 by linarith))
    apply exp_upper 2 <;> norm_num [lower, series]
  rw [show φ 1.6 = 0.05625 by norm_num [φ]] at hf
  have h₁ := mul_le_mul_of_nonneg_left e.second.le h.U_pos.le
  have h₂ : v.U * (D v.α * (1 - 1.6 / K₀ v.α)) ≤ 0.48 * 0.57 := by
    linarith only [hu, h₁]
  have hp : 0 ≤ M' v.U - 1 + M' v.U * 0.05625 := by linarith only [M'_gt h]
  linarith only [hf, hM, mul_le_mul_of_nonneg_right h₂ hp]

/-- **A lower bound for the length** (Lemma 20.3). -/
theorem length_lower (h : Bounds v) (c : Chain v) (hc : Cycle v) (k : PrefixBounds v p) :
    0.48 < v.U := by
  by_contra! hu
  have e := estimates h hu
  have a := constraints h c hc k hu
  rcases le_total v.U 0.42 with h₁ | h₁
  · exact exclude_shorter h e a h₁
  · exact exclude_middle h e a h₁ hu

end RealPowers.Last.Short
