import EntropyRealPowers.LastPartnerStep
import EntropyRealPowers.LastSigned

/-!
# Tangent and junction estimates for the earlier meeting

We derive the lower bound on the coefficient `a₁` directly from the
signed chord of the positive turns. The derivative and position of the
junction play different roles. Their quotient controls the logarithmic
distance from the junction to the partner.
-/

noncomputable section

namespace RealPowers.Last.Before

open Real Set

variable {α U p β y P B L E : ℝ}

/-- The elementary lower bound on `tanh` used below. -/
theorem tanh_small {x : ℝ} (hx : 0 ≤ x) : x ≤ (1 + x ^ 2 / 3) * tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc, le_div_iff₀ (cosh_pos _)]
  exact coth_upper_mul hx

theorem tanh_mono : Monotone Real.tanh := by
  intro x y hxy
  exact le_of_nonneg_deriv hxy (fun x _ => hasDerivAt_tanh x) (fun _ _ => by positivity)

/-- Here the earlier length bounds `U ≤ 5.48 p` and `2p ≤ log β`
suffice. The estimate uses only a small argument of the hyperbolic tangent. -/
theorem tanh_partner (hα : 0 < α) (hα' : α ≤ 1) (hu : 0 < U) (hu' : U ≤ 1.28)
    (hp : U ≤ 5.48 * p) (hβ : 2 * p ≤ log β) :
    α ^ 2 * U / 6 ≤ α * tanh (α * log β / 2) := by
  let x := α * U / 5.48
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 / 4 := by
    unfold x
    rw [div_le_iff₀ (by norm_num)]
    linarith only [hu', mul_le_mul_of_nonneg_right hα' hu.le]
  have ht : x ≤ α * log β / 2 := by
    unfold x
    rw [div_le_iff₀ (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hp hα.le,
      mul_le_mul_of_nonneg_left hβ hα.le]
  have hc : (1 + x ^ 2 / 3) * (α * U / 6) ≤ x := by
    have he : α * U = 5.48 * x := by unfold x; ring
    rw [he]
    linarith only [hx, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hx' 2) hx.le]
  have hl := (mul_le_mul_iff_right₀ (by positivity : 0 < 1 + x ^ 2 / 3)).mp
    (hc.trans (tanh_small hx.le))
  linarith only [mul_le_mul_of_nonneg_left (hl.trans (tanh_mono ht)) hα.le]

theorem distance_ratio (hβ : 0 < β) (hy : β < y) :
    2 / log (y / β) ≤ (y + β) / (y - β) := by
  have hr := (one_lt_div hβ).mpr hy
  have hl := Real.log_pos hr
  have ht := tanh_le (show 0 ≤ log (y / β) / 2 by positivity)
  rw [tanh_half_log (zero_lt_one.trans hr)] at ht
  have he : (y / β - 1) / (y / β + 1) = (y - β) / (y + β) := by
    have hy' := hβ.trans hy
    field_simp
  rw [he, div_le_iff₀ (add_pos (hβ.trans hy) hβ)] at ht
  rw [div_le_div_iff₀ hl (sub_pos.mpr hy)]
  linarith only [ht]

/-- The tangent from the point one to the opposite sign of the partner.
The hypothesis `β ≤ G(-β^α)` will come from separation of the minima. -/
theorem partner_chord {G : ℝ → ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : TangentBounds G 1 (-(β ^ α))) (hl : β ≤ G (-(β ^ α))) (hr : G (-(β ^ α)) ≤ G 1) :
    2 * speed α G 1 ≤ (G 1 - β) * (coefficient α G 1 - α * tanh (α * log β / 2)) := by
  have hb := Real.rpow_pos_of_pos hβ α
  have hh := ht.chord_lower
  rw [abs_of_neg (by linarith only [hb] : -(β ^ α) - 1 < 0),
    abs_of_nonpos (sub_nonpos.mpr hr), div_le_iff₀ ht.pos] at hh
  have hlim : |deriv G 1| * (β ^ α + 1) ≤ (G 1 - β) * tangentFactor G 1 (-(β ^ α)) := by
    linarith only [hh, mul_le_mul_of_nonneg_right hl ht.pos.le]
  have he : tanh (α * log β / 2) = (β ^ α - 1) / (β ^ α + 1) := by
    rw [← tanh_half_log hb, Real.log_rpow hβ, mul_comm α]
  rw [he, speed, coefficient]
  unfold tangentFactor at hlim
  field_simp
  linarith only [hlim]

/-- Combining the derivative of the junction with the tangent and
the prefix controls the coefficient of the full branch. -/
theorem coefficient_lower {a b k : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (hu : 0 < U) (hu' : U ≤ 1.28) (hp : U ≤ 5.48 * p)
    (hβ : 0 < β) (hβ' : 2 * p ≤ log β) (hy : β < y)
    (hP : 0 < P) (hE : 0 < E)
    (hprod : L = B * P) (hB : y * B ≤ E)
    (ht : 2 * P ≤ (y - β) * (b - α * tanh (α * log β / 2)))
    (hk : k ≤ 1) (ha : a = b - P / y * k) :
    α ^ 2 * U / 6 + 2 * (L / E) / log (y / β) ≤ a := by
  have hy' := hβ.trans hy
  have hd := sub_pos.mpr hy
  have hr : L / E ≤ P / y := by
    rw [div_le_div_iff₀ hE hy', hprod]
    linarith only [mul_le_mul_of_nonneg_right hB hP.le]
  have h₁ : P / y * (1 + (y + β) / (y - β)) ≤ b - α * tanh (α * log β / 2) := by
    rw [show P / y * (1 + (y + β) / (y - β)) = 2 * P / (y - β) by field_simp; ring,
      div_le_iff₀ hd]
    linarith only [ht]
  have h₂ := mul_le_mul hr (distance_ratio hβ hy)
    (div_pos (by norm_num : (0 : ℝ) < 2) (log_pos ((one_lt_div hβ).mpr hy))).le
    (div_pos hP hy').le
  rw [show 2 * (L / E) / log (y / β) = L / E * (2 / log (y / β)) by ring]
  linarith only [h₁, h₂, ha, mul_le_mul_of_nonneg_left hk (div_pos hP hy').le,
    tanh_partner hα hα' hu hu' hp hβ']

/-- The chord from the junction to the meeting bounds the other
logarithmic distance. Here `P` and `B` are the derivatives of the
turns and of the prefix at the meeting. -/
theorem junction_lower (hu : 0 < U) (hy : 0 < y) (hP : 0 < P) (hE : 0 < E)
    (ht : (exp U - 1) * P ≤ exp U - y)
    (hg : L ≤ exp U * (B * P)) (hb : exp U * B ≤ E) :
    (1 - exp (-U)) * (L / E) ≤ log (exp U / y) := by
  have he := exp_pos U
  have ht' := Real.one_lt_exp_iff.mpr hu
  have hp : L / E ≤ P := by
    rw [div_le_iff₀ hE]
    linarith only [hg, mul_le_mul_of_nonneg_right hb hP.le]
  have h₁ : (1 - exp (-U)) * (L / E) ≤ (exp U - y) / exp U := by
    rw [Real.exp_neg, show (1 - (exp U)⁻¹) * (L / E) =
      (exp U - 1) * (L / E) / exp U by field_simp]
    apply (div_le_div_iff_of_pos_right he).mpr
    exact (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht'.le)).trans ht
  have h₂ := Real.one_sub_inv_le_log_of_pos (div_pos he hy)
  rw [inv_div] at h₂
  apply h₁.trans
  rw [sub_div, div_self he.ne']
  exact h₂

/-- A subdiagonal inverse with `y g'(y) ≤ L` cannot start too far to
the right. The derivative bound is needed only if `g(1) > 0`. -/
theorem start_upper {g g' : ℝ → ℝ} (hL : 0 < L) (hL' : L < 1)
    (hdiag : g L < L) (hg : ∀ y ∈ Icc L 1, HasDerivAt g (g' y) y)
    (hd : 0 < g 1 → ∀ y ∈ Icc L 1, y * g' y ≤ L) :
    g 1 < L - L * log L := by
  rcases le_or_gt (g 1) 0 with hx | hx
  · have hl := Real.log_nonpos hL.le hL'.le
    linarith only [hx, hL, mul_nonpos_of_nonneg_of_nonpos hL.le hl]
  have hm := le_of_nonneg_deriv (f := fun y => L * log y - g y)
    (d := fun y => L * (1 / y) - g' y) hL'.le (by
      intro y hy
      exact (((hasDerivAt_id' y).log (hL.trans_le hy.1).ne').const_mul L).sub (hg y hy)) (by
      intro y hy
      rw [sub_nonneg, ← mul_div_assoc, mul_one, le_div_iff₀ (hL.trans_le hy.1), mul_comm]
      exact hd hx y hy)
  simp only [Real.log_one] at hm
  linarith only [hm, hdiag]

end RealPowers.Last.Before
