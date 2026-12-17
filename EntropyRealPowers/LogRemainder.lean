import EntropyRealPowers.NumericsLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The six-term check in Section 13

For the numerical estimates in the later proofs we use the convenient
seven-term bound in `NumericsLog`. Here we also prove the displayed
six-term estimate of the manuscript. To get the factor 1/13 it suffices
to bound the denominator of the derivative on the whole interval and
keep the numerator as a function of the integration variable.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers.Numerics

open Real

/-- The sum of the first n odd terms before multiplication by two. -/
def oddSum (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, s^(2*i+1) / (2*(i : ℝ)+1)

/-- Bound the remainder by a single power. The difference between
this upper bound and the remainder has nonnegative derivative on [0,s]. -/
theorem odd_remainder {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (n : ℕ) :
    0 ≤ log ((1+s)/(1-s)) - 2*oddSum n s ∧
    log ((1+s)/(1-s)) - 2*oddSum n s ≤
      2*s^(2*n+1) / ((2*(n : ℝ)+1)*(1-s^2)) := by
  have hlow : oddSum n s ≤ 1/2 * log ((1+s)/(1-s)) :=
    Real.sum_range_le_log_div hs hs' n
  have hd : 0 < 1-s^2 := sub_pos.mpr (pow_lt_one₀ hs hs' (by decide))
  let d := (2*(n : ℝ)+1)*(1-s^2)
  let F (x : ℝ) := x^(2*n+1) / d - (1/2 * log ((1+x)/(1-x)) - oddSum n x)
  have hpower (x : ℝ) :
      HasDerivAt (fun u ↦ u^(2*n+1) / d) ((x^2)^n / (1-s^2)) x := by
    apply ((hasDerivAt_pow (2*n+1) x).div_const d).congr_deriv
    rw [Nat.add_sub_cancel, ← pow_mul]
    push_cast
    unfold d
    field_simp
  have hder (x : ℝ) (hx : x ∈ Icc 0 s) :
      HasDerivAt F ((x^2)^n / (1-s^2) - (x^2)^n / (1-x^2)) x :=
    (hpower x).sub (Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range n
      (by linarith [hx.1]) (hx.2.trans_lt hs'))
  have hmono : MonotoneOn F (Icc 0 s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
      (fun x hx ↦ (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hder x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hi : x ∈ Icc 0 s := interior_subset hx
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) hd
      (sub_le_sub_left (pow_le_pow_left₀ hi.1 hi.2 2) _))
  have hz : F 0 = 0 := by simp [F, oddSum]
  have hup := hmono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  rw [hz] at hup
  change 0 ≤ s^(2*n+1) / d - (1/2 * log ((1+s)/(1-s)) - oddSum n s) at hup
  rw [mul_div_assoc]
  exact ⟨by linarith, by dsimp [d] at hup; linarith⟩

/-- The bound in the text, including y = 2. All coefficients are rational. -/
theorem six_terms (y : ℝ) (hy : y ∈ Icc (1 : ℝ) 2) :
    let s := (y-1)/(y+1)
    0 ≤ log y - 2*oddSum 6 s ∧
    log y - 2*oddSum 6 s ≤ 2*s^13 / (13*(1-s^2)) ∧
    2*s^13 / (13*(1-s^2)) ≤ 2 / (13*(1-1/9)*3^13) := by
  let s := (y-1)/(y+1)
  have hd : 0 < y+1 := by linarith [hy.1]
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hy.1) hd.le
  have hb : s ≤ 1/3 := (div_le_iff₀ hd).mpr (by linarith [hy.2])
  have hs' : s < 1 := hb.trans_lt (by norm_num)
  have he : (1+s)/(1-s) = y := by
    apply (div_eq_iff (sub_pos.mpr hs').ne').mpr
    unfold s
    field_simp
    ring
  have h := odd_remainder hs hs' 6
  rw [he] at h
  norm_num at h
  refine ⟨sub_nonneg.mpr h.1,sub_le_iff_le_add.mpr h.2,?_⟩
  calc
    _ ≤ 2*(1/3 : ℝ)^13 / (13*(1-(1/3)^2)) := by
      apply div_le_div₀ (by norm_num)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hb 13) (by norm_num)) (by norm_num)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hs hb 2) _) (by norm_num)
    _ = _ := by norm_num

/-- With k = 2 and y = 137/100, the lower sums alone suffice. -/
theorem exponential_example : exp 1.696 < 5.48 := by
  have h₁ := (six_terms (137/100) (by norm_num)).1
  have h₂ := (six_terms 2 (by norm_num)).1
  have he : log 5.48 = log (137/100) + 2 * log 2 := by
    rw [show (5.48 : ℝ) = 137/100 * 2^2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 5.48)).mp
  rw [he]
  norm_num [oddSum, Finset.sum_range_succ] at h₁ h₂
  linarith

end RealPowers.Numerics
