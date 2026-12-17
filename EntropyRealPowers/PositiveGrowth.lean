import EntropyRealPowers.PositiveEndpoint

/-!
# Increasing the total length while keeping the proportions fixed

We compare the logarithmic derivatives by keeping all denominators
positive and differentiating an ordinary quotient. The common comparison
rate is `2/L + (1+α²)/4`. It is at least both one and the number
`a_L` on the interval of lengths in question.

The bound for W in the manuscript has two expressions. We use the first
one all the way to the final length when it is valid at the starting
point. Its derivative estimate remains valid even if a_L crosses one.
The second expression is used only if a_L is already below one.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Positive

open Real Last

variable {F G : ℝ → ℝ} {x y r p q α L k l : ℝ}

/-- A positive function with logarithmic derivative bounded from below. -/
def LowerRate (F : ℝ → ℝ) (x r : ℝ) :=
  0 < F x ∧ ∃ d, HasDerivAt F d x ∧ r * F x ≤ d

/-- A positive function with logarithmic derivative bounded from above. -/
def UpperRate (F : ℝ → ℝ) (x r : ℝ) :=
  0 < F x ∧ ∃ d, HasDerivAt F d x ∧ d ≤ r * F x

theorem LowerRate.mul (hF : LowerRate F x p) (hG : LowerRate G x q) :
    LowerRate (fun y ↦ F y * G y) x (p+q) := by
  obtain ⟨hf, a, ha, h₁⟩ := hF
  obtain ⟨hg, b, hb, h₂⟩ := hG
  refine ⟨mul_pos hf hg, _, ha.fun_mul hb, ?_⟩
  linarith only [mul_le_mul_of_nonneg_right h₁ hg.le, mul_le_mul_of_nonneg_left h₂ hf.le]

theorem UpperRate.add (hF : UpperRate F x r) (hG : UpperRate G x r) :
    UpperRate (fun y ↦ F y + G y) x r := by
  obtain ⟨hf, a, ha, h₁⟩ := hF
  obtain ⟨hg, b, hb, h₂⟩ := hG
  exact ⟨add_pos hf hg, _, ha.fun_add hb, by rw [mul_add]; exact add_le_add h₁ h₂⟩

/-- For a common comparison rate, the quotient is nondecreasing.
Thus the right endpoint suffices for a comparison on the whole interval. -/
theorem compare_rates {R : ℝ → ℝ} (hxy : x ≤ y)
    (hF : ∀ z ∈ Icc x y, LowerRate F z (R z))
    (hG : ∀ z ∈ Icc x y, UpperRate G z (R z))
    (hend : F y ≤ G y) : F x ≤ G x := by
  have hp (z : ℝ) (hz : z ∈ Icc x y) :
      ∃ d, HasDerivAt (fun u ↦ F u / G u) d z ∧ 0 ≤ d := by
    obtain ⟨hf, a, ha, h₁⟩ := hF z hz
    obtain ⟨hg, b, hb, h₂⟩ := hG z hz
    refine ⟨_, ha.fun_div hb hg.ne', div_nonneg ?_ (sq_nonneg _)⟩
    linarith only [mul_le_mul_of_nonneg_right h₁ hg.le, mul_le_mul_of_nonneg_left h₂ hf.le]
  have hmono : MonotoneOn (fun u ↦ F u / G u) (Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun z hz ↦ (hp z hz).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun z hz ↦ (hp z (interior_subset hz)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro z hz
      obtain ⟨d, hd, h⟩ := hp z (interior_subset hz)
      rwa [hd.deriv]
  have hx := left_mem_Icc.mpr hxy
  have hy := right_mem_Icc.mpr hxy
  exact (div_le_one (hG x hx).1).mp ((hmono hx hy hxy).trans ((div_le_one (hG y hy).1).mpr hend))

def rate (α L : ℝ) := 2/L + (1+α^2)/4

theorem rate_one (α : ℝ) (hL : 0 < L) (hL' : L ≤ 8/3) : 1 ≤ rate α L := by
  have h : 3/4 ≤ 2/L := (le_div_iff₀ hL).mpr (by linarith)
  unfold rate
  linarith only [h, sq_nonneg α]

theorem rate_d (hα : 0 < α) (hα' : α < 1) (hL : 0 < L) (hL' : L ≤ 8/3) :
    d α L ≤ rate α L := by
  apply (d_upper hα hL).trans
  unfold rate
  linarith only [mul_le_mul_of_nonneg_left hL' (sq_nonneg α), pow_le_one₀ hα.le hα'.le (n := 2)]

/-- The exponential difference of each part has logarithmic derivative
at least `1/L` plus half the corresponding proportion. -/
theorem exp_lower_rate (hk : 0 < k) (hL : 0 < L) :
    LowerRate (fun u ↦ exp (k*u)-1) L (1/L+k/2) := by
  have h := mul_pos hk hL
  have he := exp_pos (k*L)
  have h₁ := d_lower one_pos h
  rw [d_exp, one_mul, one_mul, exp_neg, div_le_div_iff₀ h
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_exp_iff.mpr h)))] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ he.le
  rw [mul_right_comm _ (k*L), add_mul, mul_assoc 2, sub_mul, inv_mul_cancel₀ he.ne'] at h₂
  refine ⟨sub_pos.mpr (one_lt_exp_iff.mpr h), _,
    (((hasDerivAt_id' L).const_mul k).exp.sub_const 1), ?_⟩
  field_simp
  rw [mul_comm k L] at h₂
  linarith only [h₂]

theorem tanh_deriv (u : ℝ) : HasDerivAt tanh (1 / cosh u ^ 2) u := by
  rw [show tanh = (fun v ↦ sinh v / cosh v) from funext tanh_eq_sinh_div_cosh]
  apply ((hasDerivAt_sinh u).fun_div (hasDerivAt_cosh u) (cosh_pos u).ne').congr_deriv
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq]

/-- The negative contribution from the shorter piece is at most
`(1-α²)/4` times the factor itself. -/
theorem factor_lower_rate (hα : 0 < α) (hα' : α < 1)
    (hk : 0 < k) (hl : 0 < l) (hl' : l ≤ 1/2) (hL : 0 < L) :
    LowerRate (fun u ↦ factor α (k*u) (l*u)) L (-(1-α^2)/4) := by
  have hs := mul_pos hk hL
  have ht := mul_pos hl hL
  have hδ := sub_nonneg.mpr (pow_le_one₀ hα.le hα'.le (n := 2))
  have hbound : exp (-(l*L)) ≤ factor α (k*L) (l*L) := by
    unfold factor
    linarith only [mul_nonneg hα.le (tanh_nonneg (half_pos (mul_pos hα hs)).le),
      mul_nonneg (sq_nonneg α) (sub_pos.mpr (exp_neg_lt ht)).le, exp_neg_lt ht]
  have h₁ : (1-α^2)/2 * (exp (-(l*L)) * l) ≤ (1-α^2)/4 * factor α (k*L) (l*L) := by
    linarith only [mul_le_mul_of_nonneg_left hbound hδ,
      mul_le_mul_of_nonneg_left hl' (mul_nonneg hδ (exp_pos (-(l*L))).le)]
  have h₂ : 0 ≤ α * (1 / cosh (α*(k*L)/2)^2 * (α*k/2)) := by positivity
  have hi := hasDerivAt_id' L
  have htan := (tanh_deriv _).comp L (((hi.const_mul k).const_mul α).div_const 2)
  have hexp := ((hi.const_mul l).neg.exp.const_sub 1).const_mul ((1-α^2)/2)
  refine ⟨factor_pos hα hα' hs ht, _, ((htan.const_mul α).const_add 1).sub hexp, ?_⟩
  simp only [Pi.neg_apply, mul_one]
  linarith only [h₁, h₂]

theorem rhs_lower_rate (hα : 0 < α) (hα' : α < 1) (hl : 0 < l)
    (hlk : l ≤ k) (htotal : k+l=1) (hL : 0 < L) :
    LowerRate (fun u ↦ rhs α (k*u) (l*u)) L (rate α L) := by
  have hk := hl.trans_le hlk
  have h₁ := (exp_lower_rate hk hL).mul (exp_lower_rate hl hL)
  have h₂ := h₁.mul (factor_lower_rate hα hα' hk hl (by linarith) hL)
  rw [show 1/L+k/2+(1/L+l/2)+(-(1-α^2)/4) = rate α L by
    unfold rate
    linear_combination htotal/2] at h₂
  exact h₂

/-- For the reciprocal of a positive function we need a lower bound
for the derivative of its denominator. -/
theorem reciprocal_rate {d : ℝ} (hx : 0 < F x) (hd : HasDerivAt F d x)
    (hr : -d ≤ r * F x) : UpperRate (fun y ↦ 4/F y) x r := by
  refine ⟨by positivity, _, (hasDerivAt_const x (4:ℝ)).fun_div hd hx.ne', ?_⟩
  field_simp
  linarith only [hr]

/-- The square of the shorter length has rate `2/L`. -/
theorem square_rate (α : ℝ) (hl : 0 < l) (hL : 0 < L) :
    UpperRate (fun u ↦ (l*u)^2) L (rate α L) := by
  refine ⟨by positivity, _, ((hasDerivAt_id' L).const_mul l).fun_pow 2, ?_⟩
  have h : 2/L ≤ rate α L := le_add_of_nonneg_right (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  norm_num
  field_simp

/-- In the first case the rate of the comparison function is exactly
`a_L`, on either side of the value one. -/
theorem first_rate (hα : 0 < α) (hα' : α < 1) (hL : 0 < L) (hL' : L ≤ 8/3) :
    UpperRate (fun u ↦ 4/(d α u^2 - α^2)) L (rate α L) := by
  have hp := d_sq_pos hα hL
  refine reciprocal_rate hp (((d_deriv hα hL).fun_pow 2).sub_const (α^2)) ?_
  norm_num
  linarith only [mul_le_mul_of_nonneg_right (rate_d hα hα' hL hL') hp.le]

/-- In the second case the denominator differs from `a_L²-α²` by
the nonnegative product `(1-a_L)(a_L-a_{8/3})`. The derivative of
its reciprocal is at most the reciprocal itself. -/
theorem second_rate (hα : 0 < α) (hL : 0 < L) (hL' : L ≤ 8/3) (hd : d α L ≤ 1) :
    UpperRate (fun u ↦ 4/(1-α^2 + (d α u-1)*(1+d α (8/3)))) L (rate α L) := by
  have hp := d_sq_pos hα hL
  have hle := d_antitone hα hL hL'
  have hcomp : d α L^2-α^2 ≤ 1-α^2 + (d α L-1)*(1+d α (8/3)) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hle)]
  have hp' := hp.trans_le hcomp
  have h := (((d_deriv hα hL).sub_const 1).mul_const (1+d α (8/3))).const_add (1-α^2)
  refine reciprocal_rate hp' h ?_
  linarith only [hcomp, mul_le_mul_of_nonneg_right (hle.trans hd) hp.le,
    mul_le_mul_of_nonneg_right (rate_one α hL hL') hp'.le]

/-- Keep the proportions `k,l` fixed. For either lower bound on W
the endpoint estimate propagates down to each shorter length. -/
theorem fixed_proportions (hα : 0 < α) (hα' : α < 1) (hl : 0 < l)
    (hlk : l ≤ k) (htotal : k+l=1) (hL : 0 < L) (hL' : L ≤ 8/3)
    {B : ℝ} (hlarge : 1 ≤ d α L → 4/(d α L^2-α^2) ≤ B)
    (hsmall : d α L < 1 → 4/(1-α^2 + (d α L-1)*(1+d α (8/3))) ≤ B) :
    rhs α (k*L) (l*L) ≤ B + (l*L)^2 := by
  have hF (u : ℝ) (hu : u ∈ Icc L (8/3)) :=
    rhs_lower_rate hα hα' hl hlk htotal (hL.trans_le hu.1)
  have hend := endpoint hα hα' hl hlk htotal
  rcases le_or_gt 1 (d α L) with hd | hd
  · have hG (u : ℝ) (hu : u ∈ Icc L (8/3)) :=
      (first_rate hα hα' (hL.trans_le hu.1) hu.2).add (square_rate α hl (hL.trans_le hu.1))
    exact (compare_rates hL' hF hG hend).trans (add_le_add (hlarge hd) le_rfl)
  · have hG (u : ℝ) (hu : u ∈ Icc L (8/3)) :=
      (second_rate hα (hL.trans_le hu.1) hu.2 ((d_antitone hα hL hu.1).trans hd.le)).add
        (square_rate α hl (hL.trans_le hu.1))
    rw [show d α (8/3)^2-α^2 = 1-α^2 + (d α (8/3)-1)*(1+d α (8/3)) by ring] at hend
    exact (compare_rates hL' hF hG hend).trans (add_le_add (hsmall hd) le_rfl)

theorem ordered_lengths {s t B : ℝ} (hα : 0 < α) (hα' : α < 1)
    (ht : 0 < t) (hts : t ≤ s) (hL : s+t ≤ 8/3)
    (hlarge : 1 ≤ d α (s+t) → 4/(d α (s+t)^2-α^2) ≤ B)
    (hsmall : d α (s+t) < 1 → 4/(1-α^2 + (d α (s+t)-1)*(1+d α (8/3))) ≤ B) :
    rhs α s t ≤ B + t^2 := by
  have hp := add_pos (ht.trans_le hts) ht
  have htotal : s/(s+t) + t/(s+t) = 1 := by rw [← add_div, div_self hp.ne']
  have h := fixed_proportions hα hα' (div_pos ht hp)
    (div_le_div_of_nonneg_right hts hp.le) htotal hp hL hlarge hsmall
  rwa [div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne'] at h

/-- Interchanging the two lengths when the first one is shorter can
only increase the right side and reduce the correction to W. -/
theorem short_comparison {s t B : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hs : 0 < s) (ht : 0 < t) (hL : s+t ≤ 8/3)
    (hlarge : 1 ≤ d α (s+t) → 4/(d α (s+t)^2-α^2) ≤ B)
    (hsmall : d α (s+t) < 1 → 4/(1-α^2 + (d α (s+t)-1)*(1+d α (8/3))) ≤ B) :
    rhs α s t ≤ B + t^2 := by
  rcases le_total t s with hts | hst
  · exact ordered_lengths hα hα' ht hts hL hlarge hsmall
  rw [add_comm s t] at hL hlarge hsmall
  have h := ordered_lengths hα hα' hs hst hL hlarge hsmall
  have hfac : factor α s t ≤ factor α t s := by
    unfold factor
    have hδ := sub_nonneg.mpr (pow_le_one₀ hα.le hα'.le (n := 2))
    have h₁ := tanh_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      hst hα.le) two_pos.le)
    have h₂ := exp_le_exp.mpr (neg_le_neg hst)
    linarith only [mul_le_mul_of_nonneg_left h₁ hα.le,
      mul_le_mul_of_nonneg_left h₂ hδ]
  refine le_trans ?_ (h.trans (add_le_add le_rfl (pow_le_pow_left₀ hs.le hst 2)))
  rw [rhs, rhs, mul_comm (exp t-1) (exp s-1)]
  exact mul_le_mul_of_nonneg_left hfac (mul_nonneg
    (sub_pos.mpr (one_lt_exp_iff.mpr hs)).le (sub_pos.mpr (one_lt_exp_iff.mpr ht)).le)

end Positive

end RealPowers
