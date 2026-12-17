import EntropyRealPowers.LastTangentIntegral
import EntropyRealPowers.LastCoefficients

/-!
# A quantitative delay before the first meeting of a landing

A landing with derivative at least `1.85` has no meeting up to the
logarithmic length `cut w`. The proof below uses two chords of the
exponential. The endpoint of the second chord is fixed, since above
the first chord the inequality `v ≤ 4/3 + w/2` itself supplies a lower
bound for `w`.
-/

noncomputable section

namespace RealPowers.Last.Landing

open Real Set Numerics

/-- The logarithmic length used for the continuation of the opposite inverse. -/
def cut (w : ℝ) : ℝ := 4 / 3 + min w (9 / 16) / 2

variable {w v α μ z : ℝ}

theorem cut_lower (hw : 0 ≤ w) : 4 / 3 ≤ cut w := by
  unfold cut
  exact le_add_of_nonneg_right (div_nonneg (le_min hw (by norm_num)) (by norm_num))

theorem cut_upper (w : ℝ) : cut w ≤ 155 / 96 := by
  unfold cut
  linarith only [min_le_right w ((9 : ℝ) / 16)]

theorem cut_lt (w : ℝ) : cut w < 2 := by linarith only [cut_upper w]

theorem cut_pos (hw : 0 ≤ w) : 0 < cut w := lt_of_lt_of_le (by norm_num) (cut_lower hw)

/-- Interpolation between the endpoint bounds for an affine function. -/
theorem exp_affine {a b u c d : ℝ} (hab : a < b) (ha : exp a ≤ c + d * a)
    (hb : exp b ≤ c + d * b) (hl : a ≤ u) (hr : u ≤ b) : exp u ≤ c + d * u := by
  let t := (u - a) / (b - a)
  have hd := sub_pos.mpr hab
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hd.le
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))
  have h₁ := convexOn_exp.2 (mem_univ a) (mem_univ b) ht' ht (sub_add_cancel _ _)
  have he : (1 - t) * a + t * b = u := by unfold t; field_simp; ring
  simp only [smul_eq_mul, he] at h₁
  apply h₁.trans
  linarith only [mul_le_mul_of_nonneg_left ha ht', mul_le_mul_of_nonneg_left hb ht,
    congrArg (fun x => d * x) he]

theorem exp_short (hv : 0 ≤ v) (hv' : v ≤ 4 / 3) :
    exp v ≤ 1.85 * (v + 2 / exp 1) := by
  have h₁ : exp (4 / 3) < 3.795 := by
    apply exp_upper 1 <;> norm_num [lower, series]
  have h₂ : 36 / 49 ≤ 2 / exp 1 := by
    rw [le_div_iff₀ (exp_pos _)]
    linarith only [Real.exp_one_lt_d9]
  rw [mul_add, add_comm]
  apply exp_affine (by norm_num : (0 : ℝ) < 4 / 3) _ _ hv hv'
  · rw [Real.exp_zero]
    linarith only [h₂]
  · linarith only [h₁, h₂]

theorem exp_long (hl : 4 / 3 ≤ v) (hr : v ≤ 155 / 96) :
    exp v ≤ 1.85 * (v + 2 / exp 1 + (112 / 81) * (v - 4 / 3)) := by
  have h₁ := exp_short (by norm_num : (0 : ℝ) ≤ 4 / 3) le_rfl
  have h₂ : exp (155 / 96) < 5.05 := by
    apply exp_upper 2 <;> norm_num [lower, series]
  have h₃ : 36 / 49 ≤ 2 / exp 1 := by
    rw [le_div_iff₀ (exp_pos _)]
    linarith only [Real.exp_one_lt_d9]
  have h₄ := exp_affine (c := 1.85 * (2 / exp 1 - 112 / 81 * (4 / 3)))
    (d := 1.85 * (1 + 112 / 81)) (by norm_num : (4 : ℝ) / 3 < 155 / 96)
    (by linarith only [h₁]) (by linarith only [h₂, h₃]) hl hr
  linarith only [h₄]

theorem cut_quadratic (hl : 4 / 3 ≤ v) (hr : v ≤ 155 / 96) :
    56 / 81 ≤ v ^ 2 * (1 - v / 6) / 2 := by
  have h₁ : 0 ≤ -(v ^ 2) + (14 / 3) * v + 56 / 9 := by
    have hv : 0 ≤ v := by linarith
    linarith only [hl, pow_le_pow_left₀ hv hr 2]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) h₁]

theorem exp_cut (hw : 0 ≤ w) (hv : 0 ≤ v) (hv' : v ≤ cut w) :
    exp v ≤ 1.85 * (v + 2 / exp 1 + w * v ^ 2 * (1 - v / 6) / 2) := by
  have ht := hv'.trans (cut_upper w)
  rcases le_total v (4 / 3) with h | h
  · have hp : 0 ≤ 1 - v / 6 := by linarith
    linarith only [exp_short hv h, mul_nonneg (mul_nonneg hw (sq_nonneg v)) hp]
  · have hm : 2 * (v - 4 / 3) ≤ w := by
      unfold cut at hv'
      linarith only [hv', min_le_left w ((9 : ℝ) / 16)]
    linarith only [exp_long h ht, hm, mul_le_mul_of_nonneg_left (cut_quadratic h ht) hw]

/-- A finite meeting at or before the cut would have to satisfy the
opposite of the preceding estimate. -/
theorem delay (hα : 0 < α) (hα' : α ≤ 1) (hμ : 1.85 ≤ μ)
    (hv : 0 < v) (hv' : v ≤ cut (α ^ 2))
    (hz : μ * tangent α v (α ^ 2) < z) (hder : μ ≤ exp 1 * (exp v - z) / 2) :
    False := by
  have he := exp_pos 1
  have h₁ : μ * (2 / exp 1) ≤ exp v - z := by
    rw [← mul_div_assoc, div_le_iff₀ he]
    linarith only [hder]
  have h₂ := tangent_extra hα hα' hv (hv'.trans_lt (cut_lt _))
  have hs : 0 ≤ 1 - v / 6 := by linarith only [hv', cut_lt (α ^ 2)]
  have h₃ := mul_le_mul hμ h₂ (by positivity) (by linarith)
  linarith only [exp_cut (sq_nonneg α) hv.le hv', h₁, h₃, hz,
    mul_le_mul_of_nonneg_right hμ (div_pos (by norm_num : (0 : ℝ) < 2) he).le]

/-- In the low range the image at the cut allows us to continue the
signed inverse past an argument of absolute value one. -/
theorem cut_slope (hw : 0 ≤ w) : 14 / 27 ≤ cut w * (1 - cut w / 6) / 2 := by
  have hl := cut_lower hw
  have hr := cut_upper w
  linarith only [hl, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

theorem log_cut_factor (hw : 0 ≤ w) (hw' : w ≤ 9 / 16) :
    w / 3 ≤ log (1 + 3 * w / 8) := by
  have ht : 1 ≤ 1 + 3 * w / 8 := by linarith
  have hl := tanh_le (div_nonneg (Real.log_nonneg ht) (show (0 : ℝ) ≤ 2 by norm_num))
  rw [tanh_half_log (zero_lt_one.trans_le ht)] at hl
  apply le_trans _ (show 2 * ((1 + 3 * w / 8 - 1) / (1 + 3 * w / 8 + 1)) ≤
    log (1 + 3 * w / 8) by linarith only [hl])
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [hw, mul_le_mul_of_nonneg_left hw' hw]

theorem cut_log (hα : 0 < α) (hα' : α ≤ 1) (hw : α ^ 2 ≤ 9 / 16)
    (hμ : 1.85 ≤ μ) (hs : μ * tangent α (cut (α ^ 2)) (α ^ 2) < z) :
    0.9 + 0.85 * α ^ 2 < log z := by
  let u := cut (α ^ 2)
  let y := 1 - α ^ 2 * u * (1 - u / 6) / 2
  have hu : 0 < u := cut_pos (sq_nonneg _)
  have hu' : u < 2 := cut_lt _
  have hy : 0 < y := by
    unfold y
    linarith only [mul_le_mul_of_nonneg_right hw hu.le, sq_nonneg (α * u), hu']
  have he : 1.85 * u = 37 / 15 * (1 + 3 * α ^ 2 / 8) := by
    unfold u cut
    rw [min_eq_left hw]
    ring
  have hl : 1.85 * (u / y) < z := lt_of_le_of_lt (mul_le_mul hμ
    (tangent_fraction hα hα' hu hu') (div_pos hu hy).le (by linarith)) hs
  rw [← mul_div_assoc, he] at hl
  have hlog := Real.log_lt_log (by positivity) hl
  rw [Real.log_div (by positivity) hy.ne', Real.log_mul (by norm_num) (by positivity)] at hlog
  have h₁ : 0.9 < log (37 / 15) := by
    apply log_lower 1 <;> norm_num [lower, series]
  have h₂ := log_cut_factor (sq_nonneg α) hw
  have h₃ : log y ≤ -(14 / 27 * α ^ 2) := by
    apply le_trans (Real.log_le_sub_one_of_pos hy)
    unfold y u
    linarith only [mul_le_mul_of_nonneg_right (cut_slope (sq_nonneg α)) (sq_nonneg α)]
  linarith only [hlog, h₁, h₂, h₃, sq_nonneg α]

/-- Convert the rational bound on the opposite continuation into
the useful improvement of the logarithmic derivative. -/
theorem coefficient_fraction (hw : 0 ≤ w) (hw' : w ≤ 9 / 16) :
    0.45 + 0.025 * w ≤ (0.9 + 0.85 * w) / (2 + w * (0.9 + 0.85 * w) *
      (1 + (0.9 + 0.85 * w) / 6)) := by
  have h₁ : 0.45 + 0.025 * w ≤ 0.465 := by linarith
  have h₂ : 0.9 + 0.85 * w ≤ 1.38 := by linarith
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by norm_num)
  have h₄ := mul_le_mul h₃ (show 1 + (0.9 + 0.85 * w) / 6 ≤ 1.23 by linarith)
    (by positivity) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hw, mul_le_mul_of_nonneg_left h₄ hw]

end RealPowers.Last.Landing
