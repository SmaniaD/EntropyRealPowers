import EntropyRealPowers.FirstChoice
import EntropyRealPowers.LogCoordinates

/-!
# The first displacement in logarithmic coordinates

We derive all the scalar conclusions of Lemma 16.2 from the tangent
bounds at x and one. The tangent estimate for the logarithmic
derivative gives u ≥ l. In particular x > exp(−L₀) follows without a
separate inversion of the transfer bound.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real

variable {α u v l t x y z : ℝ}

variable {d c r m ξ : ℝ}

/-- The tangent at the smaller endpoint makes the new argument u−l
nonnegative. The estimate c ≤ 1 comes from the comparison at the
meeting. -/
theorem remaining_argument (hα : 0 < α) (ha : α < 1) (hu : 0 < u)
    (hc : c ≤ 1) (h : LogBounds α l (ρ α u) c r m z) :
    0 ≤ u-l ∧ ρ α (u-l) ≤ c := by
  have ht := h.pos
  rw [tangent_eq hα hu.le] at ht
  rw [lt_div_iff₀ (W_pos hα hu.le),zero_mul] at ht
  have he := (div_le_iff₀ h.pos).mpr h.coefficient
  rw [tangent_ratio hα hu.le ht] at he
  exact ⟨nonneg_of_ρ_le hα ha ht (he.trans hc),he⟩

theorem ratio_as_ρ (hα : 0 < α) (ha : α < 1) (hu : 0 < u) :
    (1-ρ α u)/(1-α^2) = B α u/W α u := by
  have hw := W_pos hα hu.le
  have ht : 0 < 1-α^2 := by nlinarith
  rw [ρ]
  field_simp
  rw [W]
  ring

/-- The first part of the displacement is the gap from x to one. The
derivative comparison bounds its quotient by the speed at one. -/
theorem first_gap (hα : 0 < α) (ha : α < 1) (hu : 0 < u) (hl : 0 < l)
    (hx : 0 < x) (he : x*exp (2*l) = 1) (hm : 0 < m)
    (hr : (1-ρ α u)/(1-α^2) ≤ r) (h : LogBounds α l (ρ α u) c (x*r) m z) :
    (1-x)/m ≤ (exp (2*l)-1) * W α (u-l)^2 / (B α u * W α u) := by
  rw [ratio_as_ρ hα ha hu] at hr
  have ht := h.deriv
  rw [tangent_eq hα hu.le] at ht
  have hw := W_pos hα hu.le
  have hb := B_pos hα hu
  have hp : x*B α u*W α u ≤ m*W α (u-l)^2 := by
    have hh := (mul_le_mul_of_nonneg_left hr hx.le).trans ht
    field_simp at hh
    linarith only [hh]
  have hq := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity : 0 < 2*l))
  rw [div_le_div_iff₀ hm (mul_pos hb hw)]
  linarith only [mul_le_mul_of_nonneg_left hp hq.le,
    congrArg (fun t ↦ t * B α u * W α u) he]

/-- Scalar form of the first displacement estimate. The parameter v
is determined by the coefficient at the original minimum and the
distance to the meeting. -/
theorem first_displacement (hα : 0 < α) (ha : α < 1)
    (hl : 0 < l) (hx : 0 < x) (he : x*exp (2*l) = 1)
    (hm : 0 < m) (hd : ρ₀ α < d) (hd' : d < 1) (hc : c ≤ 1)
    (hr : (1-d)/(1-α^2) ≤ r) (h : LogBounds α l d c (x*r) m (x-ξ)) :
    exp (-(L₀ α)) < x ∧ (x-ξ)/m ≤ κ₀ α ∧
      ∃ v ∈ Icc 0 (L₀ α/2), ρ α v ≤ c ∧ (1-ξ)/m ≤ Ω α * E α v ^ 2 := by
  obtain ⟨u,⟨hu,heq⟩,_⟩ := exists_ρ hα ha hd hd'
  subst d
  obtain ⟨hv,hc'⟩ := remaining_argument hα ha hu.1 hc h
  have hg := h.upper_speed hα hl hm.le
  rw [← div_le_iff₀ hm] at hg
  refine ⟨?_,hg.trans (factor_le_κ hα ha hd.le l),u-l,⟨hv,by linarith [hu.2]⟩,hc',?_⟩
  · have hx' : x = exp (-(2*l)) := by
      apply mul_right_cancel₀ (exp_pos (2*l)).ne'
      rw [he,← exp_add,neg_add_cancel,exp_zero]
    rw [hx', exp_lt_exp]
    linarith [hu.2]
  · have h₁ := first_gap hα ha hu.1 hl hx he hm hr h
    rw [tangent_eq hα hu.1.le] at hg
    have h₂ := choice_le hα ha hu.1 hu.2.le hv
    rw [sub_sub_cancel] at h₂
    exact (show (1-ξ)/m = (1-x)/m + (x-ξ)/m by ring).trans_le
      ((add_le_add h₁ hg).trans h₂)

end Displacement

end RealPowers
