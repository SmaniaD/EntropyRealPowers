import EntropyRealPowers.ComparisonOneVisit
import EntropyRealPowers.ComparisonPower

/-!
# The displacement in two turns

We keep separate the parameter `k` of the tangent at one and a
possibly larger value used as an upper bound. The lower bound for
the next argument decreases when `k` increases. In the estimate for
the return displacement the same parameter occurs a second time,
in a denominator. The comparison of reciprocal displacements from
`ComparisonPower` allows the two substitutions simultaneously.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

variable {α p k k₀ t w C Y : ℝ} {G : ℝ → ℝ}

/-- The lower bound for the next orbit point before taking the
inverse power. -/
def nextPoint (α p k t : ℝ) := 1 + (p/α)*(1+t)/(1+k*(1+t))

/-- The function called `f_k` in Section 12. -/
def nextArgument (α p k t : ℝ) := (nextPoint α p k t)^α

/-- The two displacements. The next point is `w`, and `Y` is one
minus the image of its signed argument on the decreasing branch. -/
structure Displacement (α p k t w Y : ℝ) : Prop where
  pos : 0 < 1+k*(1+t)
  gt : 1 < nextArgument α p k t
  grow : nextArgument α p k t ≤ w^α
  den : 0 < 1 - k*(nextArgument α p k t - 1)
  shrink : (p/α)*(nextArgument α p k t - 1) /
    (1 - k*(nextArgument α p k t - 1)) ≤ Y

theorem nextPoint_gt_one (hα : 0 < α) (hp : 0 < p) (ht : 0 < t)
    (hk : 0 < 1+k*(1+t)) : 1 < nextPoint α p k t := by
  unfold nextPoint
  exact lt_add_of_pos_right _ (by positivity)

theorem nextArgument_gt_one (hα : 0 < α) (hp : 0 < p) (ht : 0 < t)
    (hk : 0 < 1+k*(1+t)) : 1 < nextArgument α p k t :=
  Real.one_lt_rpow (nextPoint_gt_one hα hp ht hk) hα

private theorem reciprocal_next (hα : 0 < α) (hp : 0 < p) (ht : 0 < t) (k : ℝ) :
    (p/α)/(nextPoint α p k t-1) = k + 1/(1+t) := by
  rw [nextPoint, add_sub_cancel_left]
  field_simp
  ring

private theorem reciprocal_shrink {x : ℝ} (hx : 1 < x) (p α k : ℝ) :
    (p/α)*(x-1) / (1-k*(x-1)) = (p/α)/(1/(x-1)-k) := by
  have hxp := sub_pos.mpr hx
  rw [show 1/(x-1)-k = (1-k*(x-1))/(x-1) by field_simp, div_div_eq_mul_div]

/-- The algebraic part of the substitution of a larger tangent
coefficient in both bounds. -/
theorem displacement_of_tangent (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (hp' : p ≤ 1) (ht : 0 < t) (hk : 0 < 1+k*(1+t)) (hkk : k ≤ k₀)
    (hw : nextPoint α p k t ≤ w) (hd : 0 < 1-k*(w^α-1))
    (hy : (p/α)*(w^α-1)/(1-k*(w^α-1)) ≤ Y) :
    Displacement α p k₀ t w Y := by
  have hkt := mul_le_mul_of_nonneg_right hkk (show 0 ≤ 1+t by positivity)
  have hk₀ : 0 < 1+k₀*(1+t) := by linarith
  have hn : nextPoint α p k₀ t ≤ w := by
    apply le_trans _ hw
    exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) hk
      (add_le_add_right hkt _)) _
  have hw' := (nextPoint_gt_one hα hp ht hk).trans_le hw
  have hwα := Real.one_lt_rpow hw' hα
  have hN := nextArgument_gt_one hα hp ht hk₀
  have hD : 0 < 1/(w^α-1) - k := by
    rw [sub_pos, lt_div_iff₀ (sub_pos.mpr hwα)]
    exact sub_pos.mp hd
  have hcomp : 1/(w^α-1) - k ≤ 1/(nextArgument α p k₀ t - 1) - k₀ := by
    have hanti := reciprocal_power_antitone hα hα'.le hp'
      (mem_Ioi.mpr (nextPoint_gt_one hα hp ht hk₀)) (mem_Ioi.mpr hw') hn
    have hr := div_le_div_of_nonneg_left (div_pos hp hα).le
      (sub_pos.mpr (nextPoint_gt_one hα hp ht hk)) (sub_le_sub_right hw 1)
    rw [reciprocal_next hα hp ht k] at hr
    dsimp only at hanti
    rw [reciprocal_next hα hp ht k₀] at hanti
    unfold nextArgument
    linarith only [hr, hanti]
  have hd₀ := hD.trans_le hcomp
  rw [sub_pos, lt_div_iff₀ (sub_pos.mpr hN)] at hd₀
  have hd₀' := sub_pos.mpr hd₀
  refine ⟨hk₀, hN, Real.rpow_le_rpow
    (zero_lt_one.trans (nextPoint_gt_one hα hp ht hk₀)).le hn hα.le, hd₀', ?_⟩
  rw [reciprocal_shrink hwα _ _ _] at hy
  rw [reciprocal_shrink hN _ _ _]
  exact (div_le_div_of_nonneg_left (div_pos hp hα).le hD hcomp).trans hy

/-- Apply the tangent twice to the actual map. The two signs of the
displacements follow from the decrease of the signed inverse. -/
theorem displacement (hα : 0 < α) (hα' : α < 1) (hp : 0 < p)
    (hp' : p ≤ 1) (ht : 0 < t) (hk : halfN G 1 ≤ k₀)
    (hG : G 1 = 1) (hd : |deriv G 1| = p/α)
    (hw : 1 < G (-t)) (hy : G (G (-t)^α) < 1)
    (hleft : TangentBounds G 1 (-t)) (hright : TangentBounds G 1 (G (-t)^α)) :
    Displacement α p k₀ t (G (-t)) (1 - G (G (-t)^α)) := by
  have hD : tangentFactor G 1 (-t) = 1 + halfN G 1 * (1+t) := by
    unfold tangentFactor
    ring
  have h₁ := hleft.chord_lower
  have h₂ := hright.chord_lower
  rw [hd, hG, hD, abs_of_pos (sub_pos.mpr hw),
    abs_of_neg (show -t-1 < 0 by linarith), show -(-t-1) = 1+t by ring] at h₁
  rw [hd, hG, abs_of_neg (sub_neg.mpr hy), neg_sub,
    abs_of_pos (sub_pos.mpr (Real.one_lt_rpow hw hα)), tangentFactor,
    mul_comm ((G (-t))^α-1)] at h₂
  have hpos := hleft.pos
  have hpos' := hright.pos
  rw [hD] at hpos
  rw [tangentFactor, mul_comm ((G (-t))^α-1)] at hpos'
  apply displacement_of_tangent hα hα' hp hp' ht hpos hk _ hpos' h₂
  unfold nextPoint
  linarith

theorem Displacement.grow_linear (h : Displacement α p (σ α*(1-C)) t w Y)
    (hα : 0 < α) (hα' : α < 1) (hp : 0 < p) (ht : 0 < t) :
    1 + p*(1+t)/(1+σ α*(1-C+p)*(1+t)) ≤ nextArgument α p (σ α*(1-C)) t := by
  have hk := h.pos
  have hs := σ_pos hα hα'
  have h' : 0 < 1+σ α*(1-C+p)*(1+t) := by
    linarith only [hk, mul_pos (mul_pos hs hp) (show 0 < 1+t by positivity)]
  let d := (p/α)*(1+t)/(1+σ α*(1-C)*(1+t))
  have hd : 0 < d := by unfold d; positivity
  have he : p*(1+t)/(1+σ α*(1-C+p)*(1+t)) = α*d/(1+(1-α)*d/2) := by
    have hδ := sub_pos.mpr hα'
    have hd' : 0 < 1+(1-α)*d/2 := by positivity
    have dh : α*d*(1+σ α*(1-C)*(1+t)) = p*(1+t) := by
      unfold d
      rw [mul_assoc, div_mul_cancel₀ _ hk.ne']
      field_simp
    rw [div_eq_div_iff h'.ne' hd'.ne', ← two_mul_σ hα]
    linear_combination -dh
  rw [he]
  exact power_lower hα hα'.le hd.le

theorem tangent_R (hα : 0 < α) (C : ℝ) :
    1 + σ α*(1-C)*(1+1) = R α C / α := by
  unfold R σ
  field_simp
  ring

theorem Displacement.R_pos (h : Displacement α p (σ α*(1-C)) 1 w Y)
    (hα : 0 < α) : 0 < R α C := by
  have hk := h.pos
  rw [tangent_R hα, lt_div_iff₀ hα, zero_mul] at hk
  exact hk

theorem Displacement.first_grow (h : Displacement α p (σ α*(1-C)) 1 w Y)
    (hα : 0 < α) (hα' : α < 1) (hp : 0 < p) :
    1 + 2*α*p/(R α C + (1-α)*p) ≤ nextArgument α p (σ α*(1-C)) 1 := by
  have hg := h.grow_linear hα hα' hp zero_lt_one
  rw [show 1+σ α*(1-C+p)*(1+1) = (R α C+(1-α)*p)/α by
    unfold σ R
    field_simp
    ring, div_div_eq_mul_div, show p*(1+1)*α = 2*α*p by ring] at hg
  exact hg

/-- A convenient weakening for cycles with H at least the inverse
multiplier. -/
theorem Displacement.first_grow_simple (h : Displacement α p (σ α*(1-C)) 1 w Y)
    (hα : 0 < α) (hα' : α < 1) (hp : 0 < p) (hC : p ≤ C) :
    1+2*α*p ≤ w^α := by
  have hr := h.R_pos hα
  have hd := sub_pos.mpr hα'
  apply le_trans _ ((h.first_grow hα hα' hp).trans h.grow)
  apply add_le_add_right
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (by unfold R; linarith [mul_le_mul_of_nonneg_left hC hd.le])

/-- Equation (12.4). This estimate applies even if the inverse at the
new argument has become negative. -/
theorem Displacement.gap (h : Displacement α p (σ α*(1-C)) 1 w Y)
    (hα : 0 < α) (hα' : α < 1) (hp : 0 < p) (hp' : p < 1) (hC : 0 < C) :
    2*p^2 ≤ 2*p^2/(1-(1-α)*C*(1-p)) ∧ 2*p^2/(1-(1-α)*C*(1-p)) ≤ Y := by
  have hr := h.R_pos hα
  have hδ := sub_pos.mpr hα'
  have h₁ : 0 < 1-(1-α)*C*(1-p) := by
    unfold R at hr
    linarith [mul_pos (mul_pos hδ hC) hp]
  refine ⟨?_, le_trans ?_ h.shrink⟩
  · rw [le_div_iff₀ h₁]
    exact mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (mul_nonneg (mul_pos hδ hC).le (sub_nonneg.mpr hp'.le)))
  · let x := nextArgument α p (σ α*(1-C)) 1 - 1
    have hx : 0 < x := sub_pos.mpr h.gt
    have h₂ : 2*α*p ≤ x*(R α C + (1-α)*p) :=
      (div_le_iff₀ (by positivity)).mp (le_sub_iff_add_le'.mpr (h.first_grow hα hα' hp))
    rw [div_le_div_iff₀ h₁ h.den]
    change 2*p^2*(1-σ α*(1-C)*x) ≤ p/α*x*(1-(1-α)*C*(1-p))
    unfold σ
    field_simp
    unfold R at h₂
    linarith only [h₂]

end Comparison

end RealPowers
