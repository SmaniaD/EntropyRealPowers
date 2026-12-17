import EntropyRealPowers.CriticalPeriod
import EntropyRealPowers.MovingPreimage

/-!
# The short preimages in Section 1

The negative preimage of zero gives both the first collision and the
first two different distances for a single parameter. We then compute the
polynomial in period three directly from the critical relation.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Examples

variable {ℓ c x a : ℝ}

/-- The two choices of the last sign before a hit of zero. -/
theorem preimages_of_zero (hℓ : 1 < ℓ) (hc : c < 0) :
    family ℓ c x = 0 ↔ x = (-c) ^ alpha ℓ ∨ x = -((-c) ^ alpha ℓ) := by
  have hp := Real.rpow_pos_of_pos (neg_pos.mpr hc) (alpha ℓ)
  constructor
  · intro h
    have he : |x| ^ ℓ = -c := eq_neg_of_add_eq_zero_left h
    have hx : |x| = (-c) ^ alpha ℓ := by rw [← he, pow_root hℓ (abs_nonneg _)]
    rcases le_or_gt 0 x with h | h
    · exact .inl ((abs_of_nonneg h).symm.trans hx)
    · exact .inr (by rw [← hx, abs_of_neg h, neg_neg])
  · rintro (rfl | rfl) <;>
      simp only [family, abs_neg, abs_of_pos hp, root_pow hℓ (neg_pos.mpr hc).le, neg_add_cancel]

/-- The next inverse step can be taken on the negative side precisely
to the left of the parameter of period two. -/
theorem negative_preimage_above (hℓ : 1 < ℓ) (hc : c < 0) :
    c < -((-c) ^ alpha ℓ) ↔ c < -1 := by
  constructor
  · intro h
    by_contra! h'
    have hle := Real.rpow_le_rpow_of_exponent_ge (neg_pos.mpr hc)
      (show -c ≤ 1 by linarith) (alpha_lt_one hℓ).le
    rw [Real.rpow_one] at hle
    linarith
  · intro h
    have := Real.rpow_lt_self_of_one_lt (show 1 < -c by linarith) (alpha_lt_one hℓ)
    linarith

/-- The derivative of the signed distance from the moving critical value. -/
theorem negative_preimage_deriv (ℓ : ℝ) (hc : c < 0) :
    HasDerivAt (fun u : ℝ ↦ -((-u) ^ alpha ℓ) - u)
      (alpha ℓ * (-c) ^ (alpha ℓ - 1) - 1) c := by
  have hd := (hasDerivAt_id' c).neg.rpow_const (p := alpha ℓ)
    (Or.inl (neg_pos.mpr hc).ne')
  apply (hd.neg.sub (hasDerivAt_id' c)).congr_deriv
  simp only [Pi.neg_apply]
  ring

/-- At the collision the distance vanishes and its derivative is negative. -/
theorem first_collision (hℓ : 1 < ℓ) :
    minimalPeriod (family ℓ (-1)) 0 = 2 ∧
    deriv (fun u : ℝ ↦ -((-u) ^ alpha ℓ) - u) (-1) = alpha ℓ - 1 ∧
    alpha ℓ - 1 < 0 := by
  refine ⟨(firstHit_iff_minimalPeriod hℓ (n := 1)).mp ⟨?_, ?_⟩, ?_,
    sub_neg.mpr (alpha_lt_one hℓ)⟩
  · simp [family]
  · intro i hi
    rw [show i = 0 by omega]
    simp
  · simpa using (negative_preimage_deriv ℓ (c := -1) (by norm_num)).deriv

/-- At one parameter, depth one and depth two give distinct positive
distances. Only the negative preimage has the required ordering at depth two. -/
theorem two_distances (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c) :
    Preimage ℓ c (-c) 1 ∧ Preimage ℓ c (-c - (-c) ^ alpha ℓ) 2 ∧
    -c - (-c) ^ alpha ℓ < -c := by
  have hp := Real.rpow_pos_of_pos hc.pos (alpha ℓ)
  have hlt := sub_lt_self (-c) hp
  have hs := Real.rpow_lt_self_of_one_lt hc.one_lt (alpha_lt_one hℓ)
  have he : T ℓ c (-c - (-c) ^ alpha ℓ) = -c := by
    rw [T, show -c - (-c) ^ alpha ℓ + c = -((-c) ^ alpha ℓ) by ring,
      abs_neg, abs_of_pos hp, root_pow hℓ hc.pos.le]
  refine ⟨⟨hc.pos, hc.lt_M hℓ, by decide, T_critical hℓ c, by omega⟩,
    ⟨sub_pos.mpr hs, hlt.trans (hc.lt_M hℓ), by decide, ?_, ?_⟩, hlt⟩
  · rw [show 2 = 1+1 by rfl, iterate_succ_apply, he, iterate_one, T_critical hℓ]
  · intro i hi hi'
    rw [show i = 1 by omega, iterate_one, he]
    exact hlt

/-- At depths one and two the order condition determines the distance
uniquely. At depth two it excludes the positive preimage of zero. -/
theorem short_distances (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c) (s : ℝ) :
    (Preimage ℓ c s 1 ↔ s = -c) ∧
    (Preimage ℓ c s 2 ↔ s = -c - (-c)^alpha ℓ) := by
  obtain ⟨h₁, h₂, _⟩ := two_distances hℓ hc
  refine ⟨⟨fun h ↦ ?_, fun e ↦ e.symm ▸ h₁⟩, ⟨fun h ↦ ?_, fun e ↦ e.symm ▸ h₂⟩⟩
  · exact eq_neg_of_add_eq_zero_left ((T_eq_zero_iff hℓ).mp h.hit)
  · have hy : T ℓ c s = -c := eq_neg_of_add_eq_zero_left ((T_eq_zero_iff hℓ).mp h.hit)
    have hs : s < -c := (h.above 1 (by decide) (by decide)).trans_eq hy
    have hz : family ℓ c (s+c) = 0 := (h.firstHit hℓ).hit
    rcases (preimages_of_zero hℓ hc.neg).mp hz with hpos | hneg
    · linarith [Real.rpow_pos_of_pos hc.pos (alpha ℓ)]
    · linarith

/-- The positive solution of the second inverse equation. We evaluate
this formula for c ≤ −1, where the argument of the power is nonnegative. -/
def collisionRoot (ℓ c : ℝ) : ℝ := (-((-c)^alpha ℓ) - c)^alpha ℓ

/-- Before the collision the negative preimage has two distinct
preimages of its own. Both signs have the same absolute value. -/
theorem before_collision (hℓ : 1 < ℓ) (hc : c < -1) :
    0 < collisionRoot ℓ c ∧
    ∀ y, family ℓ c y = -((-c)^alpha ℓ) ↔
      y = collisionRoot ℓ c ∨ y = -collisionRoot ℓ c := by
  have h := (negative_preimage_above hℓ (by linarith : c < 0)).mpr hc
  refine ⟨Real.rpow_pos_of_pos (sub_pos.mpr h) _, fun y ↦ ?_⟩
  have he : family ℓ c y = -((-c)^alpha ℓ) ↔ family ℓ (c+(-c)^alpha ℓ) y = 0 := by
    rw [family, family]
    constructor <;> intro hy <;> linarith
  rw [he, preimages_of_zero hℓ (by linarith : c+(-c)^alpha ℓ < 0), collisionRoot,
    show -(c+(-c)^alpha ℓ) = -((-c)^alpha ℓ) - c by ring]

/-- At c = −1 the two solutions have the same limit. The equation
at the limiting parameter has exactly one solution. -/
theorem coalescence (hℓ : 1 < ℓ) :
    Tendsto (collisionRoot ℓ) (𝓝[<] (-1)) (𝓝 0) ∧
    Tendsto (fun c ↦ -collisionRoot ℓ c) (𝓝[<] (-1)) (𝓝 0) ∧
    ∀ y, family ℓ (-1) y = -1 ↔ y = 0 := by
  have hc : Continuous (collisionRoot ℓ) :=
    ((continuous_id.neg.rpow_const (fun _ ↦ Or.inr (alpha_pos hℓ).le)).neg.sub
      continuous_id).rpow_const (fun _ ↦ Or.inr (alpha_pos hℓ).le)
  have h₀ : collisionRoot ℓ (-1) = 0 := by
    simp [collisionRoot, Real.zero_rpow (alpha_pos hℓ).ne']
  have h : Tendsto (collisionRoot ℓ) (𝓝[<] (-1)) (𝓝 0) := by
    simpa only [h₀] using hc.continuousWithinAt (s := Iio (-1)) (x := -1) |>.tendsto
  refine ⟨h, by simpa using h.neg, fun y ↦ ?_⟩
  constructor
  · intro he
    by_contra hne
    have hp := Real.rpow_pos_of_pos (abs_pos.mpr hne) ℓ
    rw [family] at he
    linarith
  · rintro rfl
    exact family_zero hℓ _

/-- The parameter in the formula from Section 1 varies after the word has
been fixed. The formula is an identity even away from its interval of validity. -/
theorem movingDistance_two (hc : InteriorParam ℓ c) :
    movingDistance ℓ c (-c - (-c) ^ alpha ℓ) 2 =
    fun u ↦ -((-u) ^ alpha ℓ) - u := by
  have hp := Real.rpow_pos_of_pos hc.pos (alpha ℓ)
  have hs : -c - (-c) ^ alpha ℓ + c < 0 := by linarith
  funext u
  simp [movingDistance, branchDist, itinerary, invF, signed, hs]

/-- At period three the second point of the orbit is positive. Its
sign determines the second summand after the constant term. -/
theorem period_three_relation (hℓ : 1 < ℓ)
    (hp : minimalPeriod (family ℓ (-a)) 0 = 3) :
    1 < a ∧ a ^ ℓ - a = a ^ alpha ℓ := by
  have h := (firstHit_iff_minimalPeriod hℓ (n := 2)).mpr hp
  have hc : InteriorParam ℓ (-a) := by
    rcases h.param_cases hℓ with h' | h' | h'
    · omega
    · omega
    · exact h'
  have ha : 1 < a := by simpa using hc.one_lt
  have ha' := zero_lt_one.trans ha
  have he : family ℓ (-a) (family ℓ (-a) (-a)) = 0 := h.hit
  have hx := Real.self_lt_rpow_of_one_lt ha hℓ
  have he' : family ℓ (-a) (-a) = a ^ ℓ - a := by
    rw [family, abs_neg, abs_of_pos ha', sub_eq_add_neg]
  rw [he'] at he
  rcases (preimages_of_zero hℓ hc.neg).mp he with h' | h'
  · exact ⟨ha, by simpa using h'⟩
  · have := Real.rpow_pos_of_pos hc.pos (alpha ℓ)
    linarith

/-- Euler's identity for one inverse derivative, now in the original
coordinate. We use it at the two nonzero points of the orbit. -/
theorem inverse_derivative (hℓ : 1 < ℓ) (c x : ℝ) :
    (deriv (family ℓ c) x)⁻¹ = alpha ℓ * x / |x| ^ ℓ := by
  have h := T_inv_formula hℓ 0 x
  rw [T_deriv hℓ, T, add_zero, ← family_deriv hℓ c] at h
  exact h

/-- The first expression displays the coefficients. The second groups
the contributions from the two points of the orbit. This proof of the
sign uses only the short critical relation. -/
theorem period_three_polynomial (hℓ : 1 < ℓ)
    (hp : minimalPeriod (family ℓ (-a)) 0 = 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    C (family ℓ (-a)) (-a) 3 t =
        1 - alpha ℓ * a / a^ℓ * t - (alpha ℓ)^2 * a^(alpha ℓ) / a^ℓ * t^2 ∧
    C (family ℓ (-a)) (-a) 3 t =
        (a * (1 - alpha ℓ * t) + a^(alpha ℓ) * (1 - (alpha ℓ)^2 * t^2)) / a^ℓ ∧
    0 < C (family ℓ (-a)) (-a) 3 t := by
  obtain ⟨ha, he⟩ := period_three_relation hℓ hp
  have ha' := zero_lt_one.trans ha
  have hM := Real.rpow_pos_of_pos ha' ℓ
  have hr := Real.rpow_pos_of_pos ha' (alpha ℓ)
  have h1 : family ℓ (-a) (-a) = a ^ alpha ℓ := by
    rw [family, abs_neg, abs_of_pos ha', ← sub_eq_add_neg, he]
  have h2 : C (family ℓ (-a)) (-a) 3 t =
      1 - alpha ℓ * a / a^ℓ * t - (alpha ℓ)^2 * a^(alpha ℓ) / a^ℓ * t^2 := by
    rw [C_succ, C_succ, C_one, P_succ (family_differentiable hℓ _) _ 1, P_one,
      iterate_one, h1, inverse_derivative hℓ, inverse_derivative hℓ,
      abs_neg, abs_of_pos ha', abs_of_pos hr, root_pow hℓ ha'.le]
    field_simp
    ring
  refine ⟨h2, ?_⟩
  have h3 : C (family ℓ (-a)) (-a) 3 t =
      (a * (1 - alpha ℓ * t) + a^(alpha ℓ) * (1 - (alpha ℓ)^2 * t^2)) / a^ℓ := by
    rw [h2]
    field_simp
    linear_combination he
  refine ⟨h3, ?_⟩
  rw [h3]
  have hsmall : alpha ℓ * t < 1 :=
    (mul_le_of_le_one_right (alpha_pos hℓ).le ht.2).trans_lt (alpha_lt_one hℓ)
  have hsq : (alpha ℓ)^2 * t^2 < 1 := by
    rw [← mul_pow]
    exact pow_lt_one₀ (mul_nonneg (alpha_pos hℓ).le ht.1) hsmall (by decide)
  exact div_pos (add_pos (mul_pos ha' (sub_pos.mpr hsmall)) (mul_pos hr (sub_pos.mpr hsq))) hM

end Examples

end RealPowers
