import EntropyRealPowers.LastLengths
import EntropyRealPowers.Tangent

/-!
# From signed tangents to ordinary displacements

The two arguments `1` and `-1` of a signed inverse have different
logarithmic derivatives. Keeping the sign in the formula for the
coefficient lets us use the very same proof on both sides. The
normalization here is that the smaller terminal value is one.
-/

noncomputable section

namespace RealPowers.Last

open Real Set

/-- The signed argument at a terminal point whose logarithm is `U`. -/
def power (α U : ℝ) : ℝ := exp (α * U)

/-- The logarithmic derivative `1 - δ H` at a signed argument of
absolute value one, expressed in terms of the signed inverse. -/
def coefficient (α : ℝ) (G : ℝ → ℝ) (s : ℝ) : ℝ := α * (1 + 2 * s * halfN G s)

/-- Absolute inverse derivative in the ordinary coordinate at one. -/
def speed (α : ℝ) (G : ℝ → ℝ) (s : ℝ) : ℝ := α * |deriv G s|

variable {α U s : ℝ} {G : ℝ → ℝ}

theorem power_gt (hα : 0 < α) (hu : 0 < U) : 1 < power α U :=
  Real.one_lt_exp_iff.mpr (mul_pos hα hu)

theorem d_power (hα : 0 < α) (hu : 0 < U) :
    d α U = α * (power α U + 1) / (power α U - 1) := by
  have hv : 0 < α * U / 2 := by positivity
  have hs := sinh_pos_iff.mpr hv
  have he : exp (α * U / 2) * exp (α * U / 2) = power α U := by
    rw [← Real.exp_add, add_halves, power]
  rw [d, div_eq_div_iff hs.ne' (sub_pos.mpr (power_gt hα hu)).ne', ← he,
    Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  field_simp

/-- This identity turns the signed chord denominator into `d - c`. -/
theorem factor_eq (hα : 0 < α) (hu : 0 < U) (G : ℝ → ℝ) (s : ℝ) :
    d α U - coefficient α G s =
      2 * α * tangentFactor G s (s * power α U) / (power α U - 1) := by
  have hx := sub_pos.mpr (power_gt hα hu)
  rw [d_power hα hu, coefficient, tangentFactor]
  field_simp
  ring

/-- Apply the signed tangent from either sign to a terminal point
farther from zero on the same side. The strict denominator bound is
needed before the comparison of the two displacements. -/
theorem signed_area (hα : 0 < α) (hu : 0 < U) (hs : |s| = 1)
    (ht : TangentBounds G s (s * power α U)) :
    coefficient α G s < d α U ∧
      speed α G s * tangent α U (coefficient α G s) ≤ |G (s * power α U) - G s| := by
  have hx := sub_pos.mpr (power_gt hα hu)
  have hf := ht.pos
  constructor
  · apply sub_pos.mp
    rw [factor_eq hα hu]
    positivity
  · apply le_trans _ ht.chord_lower
    rw [show s * power α U - s = s * (power α U - 1) by ring, abs_mul, hs, one_mul,
      abs_of_pos hx, tangent, factor_eq hα hu, speed]
    exact le_of_eq (by field_simp)

/-- The tangent to the common signed point zero. -/
theorem signed_zero (hα : 0 < α) (hs : |s| = 1) (ht : TangentBounds G s 0) :
    2 * speed α G s / (coefficient α G s + α) ≤ |G 0 - G s| := by
  have he : coefficient α G s + α = 2 * α * tangentFactor G s 0 := by
    unfold coefficient tangentFactor
    ring
  have hf := ht.pos
  apply le_trans _ ht.chord_lower
  rw [he, speed, zero_sub, abs_neg, hs]
  exact le_of_eq (by field_simp)

/-- The opposite sign gives both positivity of the logarithmic
derivative and a lower bound on the displacement. -/
theorem signed_opposite (hα : 0 < α) (hs : |s| = 1) (ht : TangentBounds G s (-s)) :
    0 < coefficient α G s ∧ 2 * speed α G s / coefficient α G s ≤ |G (-s) - G s| := by
  have he : coefficient α G s = α * tangentFactor G s (-s) := by
    unfold coefficient tangentFactor
    ring
  have hf := ht.pos
  rw [he]
  refine ⟨mul_pos hα hf, ?_⟩
  apply le_trans _ ht.chord_lower
  rw [show -s - s = -(2 * s) by ring, abs_neg, abs_mul, hs, abs_of_pos (by norm_num :
    (0 : ℝ) < 2), speed]
  exact le_of_eq (by field_simp)

/-- The version with an arbitrary signed argument is used at every
point of the interval when appending a complete turn. -/
theorem signed_opposite_at (hα : 0 < α) (ht : TangentBounds G s (-s))
    (hg : G (-s) < G s) :
    2 * α * |s| * |deriv G s| / (G s - G (-s)) ≤ coefficient α G s := by
  have he : coefficient α G s = α * tangentFactor G s (-s) := by
    unfold coefficient tangentFactor
    ring
  have h₁ := ht.chord_lower
  rw [show -s - s = -(2 * s) by ring, abs_neg, abs_mul, abs_of_pos (by norm_num :
    (0 : ℝ) < 2), abs_of_neg (sub_neg.mpr hg), div_le_iff₀ ht.pos] at h₁
  rw [he, div_le_iff₀ (sub_pos.mpr hg)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hα.le]

/-- Data provided by the decreasing signed inverse. The derivative
information can be obtained by applying the chain rule to the positive
and negative powers of the terminal coordinate. -/
structure SignedValues (v : Data) (G : ℝ → ℝ) : Prop where
  α_pos : 0 < v.α
  U_pos : 0 < v.U
  one : G 1 = 1
  far : G (-power v.α v.U) = exp v.U
  anti : StrictAntiOn G (Icc (-power v.α v.U) (power v.α v.U))
  tangent : ∀ u ∈ Icc (-power v.α v.U) (power v.α v.U),
    ∀ z ∈ Icc (-power v.α v.U) (power v.α v.U), TangentBounds G u z
  pos_speed : speed v.α G 1 = v.p
  neg_speed : speed v.α G (-1) = G (-1) * v.barΛ
  pos_coeff : coefficient v.α G 1 = v.c
  neg_coeff : coefficient v.α G (-1) = v.cNeg

namespace SignedValues

variable {v : Data} (a : SignedValues v G)

include a

theorem power_one : 1 < power v.α v.U := power_gt a.α_pos a.U_pos

theorem mem (x : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) :
    x ∈ Icc (-power v.α v.U) (power v.α v.U) :=
  ⟨(neg_le_neg a.power_one.le).trans hx, hx'.trans a.power_one.le⟩

theorem zero_mem : 0 ∈ Icc (-power v.α v.U) (power v.α v.U) :=
  a.mem 0 (by norm_num) (by norm_num)

theorem one_mem : 1 ∈ Icc (-power v.α v.U) (power v.α v.U) :=
  a.mem 1 (by norm_num) le_rfl

theorem neg_mem : -1 ∈ Icc (-power v.α v.U) (power v.α v.U) :=
  a.mem (-1) le_rfl (by norm_num)

theorem far_mem : -power v.α v.U ∈ Icc (-power v.α v.U) (power v.α v.U) :=
  left_mem_Icc.mpr (by linarith only [a.power_one])

theorem power_mem : power v.α v.U ∈ Icc (-power v.α v.U) (power v.α v.U) :=
  right_mem_Icc.mpr (by linarith only [a.power_one])

theorem zero_gt : 1 < G 0 := by
  simpa only [a.one] using a.anti a.zero_mem a.one_mem zero_lt_one

theorem neg_gt : G 0 < G (-1) := a.anti a.neg_mem a.zero_mem (by norm_num)

theorem neg_pos : 0 < G (-1) := (zero_lt_one.trans a.zero_gt).trans a.neg_gt

theorem neg_far : G (-1) < exp v.U := by
  simpa only [a.far] using a.anti a.far_mem a.neg_mem (neg_lt_neg a.power_one)

/-- The tangent from `-1` to `1` is stronger than the tangent to zero. -/
theorem neg_ge : 2 * v.barΛ < v.cNeg := by
  have ht := a.tangent _ a.neg_mem _ a.one_mem
  have hs := signed_opposite a.α_pos (s := -1) (by norm_num) (by simpa using ht)
  rw [a.neg_coeff] at hs
  have h₂ := hs.2
  rw [neg_neg, a.neg_speed, a.one, abs_of_neg (by linarith only [a.neg_gt, a.zero_gt] :
    1 - G (-1) < 0), div_le_iff₀ hs.1] at h₂
  apply (mul_lt_mul_iff_right₀ a.neg_pos).mp
  linarith only [h₂, hs.1]

theorem left_area : v.c < d v.α v.U ∧ v.E ≤ 1 - G (power v.α v.U) := by
  have ht := a.tangent _ a.one_mem _ a.power_mem
  have hs := signed_area a.α_pos a.U_pos (s := 1) (by norm_num) (by simpa using ht)
  have hg := a.anti a.one_mem a.power_mem a.power_one
  rw [a.pos_coeff, a.pos_speed, one_mul, abs_of_neg (sub_neg.mpr hg), neg_sub, a.one] at hs
  exact hs

theorem right_length : v.cNeg < d v.α v.U ∧
    1 + 2 * v.barΛ / (d v.α v.U - v.cNeg) ≤ exp v.U / G (-1) := by
  have ht := a.tangent _ a.neg_mem _ a.far_mem
  have hs := signed_area a.α_pos a.U_pos (s := -1) (by norm_num) (by simpa using ht)
  rw [a.neg_coeff, a.neg_speed, neg_one_mul, a.far,
    abs_of_pos (sub_pos.mpr a.neg_far)] at hs
  refine ⟨hs.1, ?_⟩
  rw [le_div_iff₀ a.neg_pos, add_mul, one_mul, div_mul_eq_mul_div]
  have he : 2 * v.barΛ * G (-1) / (d v.α v.U - v.cNeg) =
      G (-1) * v.barΛ * Last.tangent v.α v.U v.cNeg := by unfold Last.tangent; ring
  rw [he]
  linarith only [hs.2]

/-- The three signed tangent hypotheses in `ThreeTangents` are now
deduced from the chord inequalities of the Schwarzian lemma. -/
theorem three : ThreeTangents v (G 0) (G (-1)) := by
  refine ⟨a.neg_pos, ?_, ?_, a.right_length.2⟩
  · have h := signed_zero a.α_pos (s := 1) (by norm_num) (a.tangent _ a.one_mem _ a.zero_mem)
    rw [a.pos_coeff, a.pos_speed, a.one, abs_of_pos (sub_pos.mpr a.zero_gt)] at h
    linarith only [h]
  · have h := signed_zero a.α_pos (s := -1) (by norm_num) (a.tangent _ a.neg_mem _ a.zero_mem)
    rw [a.neg_coeff, a.neg_speed, abs_of_neg (sub_neg.mpr a.neg_gt), neg_sub] at h
    rw [div_le_iff₀ a.neg_pos, sub_mul, one_mul, div_mul_eq_mul_div,
      show 2 * v.barΛ * G (-1) = 2 * (G (-1) * v.barΛ) by ring]
    linarith only [h]

end SignedValues

end RealPowers.Last
