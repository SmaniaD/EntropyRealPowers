import EntropyRealPowers.Partner
import EntropyRealPowers.ScaleBound
import Mathlib.Tactic.LinearCombination

/-!
# Two examples of the signed inverse

Two negative steps give an inverse whose signed argument passes through
zero. For a quadratic fixed point we can compute the partner explicitly.
The value on the other side of the signed interval is negative. This
explains the need for a witness in Proposition 5.3 even when the target
is a positive periodic minimum.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Examples

/-- The example with word (−,−) in Section 9. The final output can be
negative, and the domain is determined only by the intermediate point. -/
theorem two_negative_steps {ℓ c : ℝ} (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (u : ℝ) :
    (originalModel hℓ hc hr).G [true,true] u = -c - (-c-u)^alpha ℓ ∧
    ((originalModel hℓ hc hr).SignedDomain [true,true] u ↔ u < -c) := by
  simp [originalModel, Model.G, Model.SignedDomain, Model.Domain, Model.g, Model.a,
    Model.rootFactor, Model.α, Model.seed, lastSign, signed, sub_eq_add_neg]

/-- Choose the fixed point on the decreasing branch of the quadratic map. -/
theorem exists_left_fixed {a : ℝ} (hl : 1 < a) (hu : a < 2) :
    ∃ r ∈ Ioo (1/4 : ℝ) 1, a = r + √r := by
  have hf : Continuous (fun x : ℝ ↦ x + √x) := continuous_id.add Real.continuous_sqrt
  have hlo : 1/4 + √(1/4 : ℝ) < a := by
    have hs : √(1/4 : ℝ) < 3/4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hhi : a < 1 + √(1:ℝ) := by simpa [one_add_one_eq_two] using hu
  obtain ⟨r,hr,he⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ)/4 ≤ 1)
    hf.continuousOn (show a ∈ Ioo _ _ from ⟨hlo,hhi⟩)
  exact ⟨r,hr,he.symm⟩

namespace FixedPoint

variable {D : Model}

/-- Here the unit is the fixed point r, so the relation on the original
parameter is −c = r + √r. -/
theorem inverse (h₂ : D.ℓ = 2) (ha : -D.c = D.r + √D.r) (u : ℝ) :
    D.G [true] u = 1 + (1-u) / √D.r := by
  have hr := D.unit_pos
  have hs := Real.sqrt_pos_of_pos hr
  have hα : D.α = 1 / 2 := by rw [Model.α, alpha, h₂, one_div]
  simp only [Model.G, List.dropLast_singleton, Model.g_nil, Model.seed, Model.a,
    Model.rootFactor, hα, ← Real.sqrt_eq_rpow, ha]
  change (D.r + √D.r)/D.r + -(√D.r/D.r * u) = _
  field_simp
  linear_combination (1-u) * Real.sq_sqrt hr.le

theorem forward (h₂ : D.ℓ = 2) (ha : -D.c = D.r + √D.r) (y : ℝ) :
    D.f y = (1 + √D.r * (1-y))^2 := by
  have hr := D.unit_pos
  have e : D.r*y + D.c = -√D.r * (1 + √D.r * (1-y)) := by
    linear_combination -ha + (1-y) * Real.sq_sqrt hr.le
  rw [Model.f, T, h₂, Real.rpow_two, sq_abs, e, mul_pow, neg_sq, Real.sq_sqrt hr.le,
    mul_div_cancel_left₀ _ hr.ne']

theorem negative (h₂ : D.ℓ = 2) (ha : -D.c = D.r + √D.r) :
    D.NegativeCycle [true] 1 := by
  have hd : D.Domain [true] 1 := ⟨trivial, one_pos⟩
  have he : D.g [true] 1 = 1 := by
    rw [← D.G_one (by decide : [true] ≠ []), inverse h₂ ha]
    simp
  refine ⟨⟨⟨hd,he⟩, by decide, one_pos, ?_⟩,hd.orientation_neg.mpr ?_⟩
  · intro i hi hi'
    simp only [List.length_cons,List.length_nil] at hi'
    omega
  · simp [orientation,signed]

/-- Solve G(−b) = b² using the positive root b at the partner. -/
theorem partner_root (h₂ : D.ℓ = 2) (ha : -D.c = D.r + √D.r) :
    D.partner [true] 1 ^ D.α = 1 + 1 / √D.r := by
  have hn := negative h₂ ha
  let b := D.partner [true] 1 ^ D.α
  have hb : 0 < b := hn.argument_pos
  have he : b^2 = D.partner [true] 1 := by
    have h := root_pow D.order hn.partner_pos.le
    change b ^ D.ℓ = _ at h
    rwa [h₂, Real.rpow_two] at h
  have h := hn.partner_left
  rw [inverse h₂ ha] at h
  change 1 + (1- -b) / √D.r = D.partner [true] 1 at h
  rw [← he] at h
  apply mul_left_cancel₀ (show 1+b ≠ 0 by positivity)
  change (1+b) * b = _
  linear_combination -h

/-- The start S of the opposite branch and the five ordered values
S, 1, G(0), Z and β from Section 11. -/
theorem signed_order (h₂ : D.ℓ = 2) (ha : -D.c = D.r + √D.r) (hr : D.r < 1) :
    let G := D.G [true]
    let β := D.partner [true] 1
    G (β ^ D.α) = 1 - 1 / D.r ∧ G (β ^ D.α) < 0 ∧
    1 < G 0 ∧ G 0 < G (-1) ∧ G (-1) < β := by
  have hr' := D.unit_pos
  have hs := Real.sqrt_pos_of_pos hr'
  have hb := partner_root h₂ ha
  have hβ := (negative h₂ ha).partner_left
  have hS : D.G [true] (D.partner [true] 1 ^ D.α) = 1 - 1 / D.r := by
    rw [inverse h₂ ha, hb]
    field_simp
    linear_combination Real.sq_sqrt hr'.le
  refine ⟨hS, ?_, ?_, ?_, ?_⟩
  · rw [hS]
    exact sub_neg.mpr ((lt_div_iff₀ hr').mpr (by simpa))
  · rw [inverse h₂ ha, sub_zero]
    exact lt_add_of_pos_right _ (one_div_pos.mpr hs)
  · rw [inverse h₂ ha, inverse h₂ ha]
    exact add_lt_add_right (div_lt_div_of_pos_right (by norm_num) hs) _
  · apply lt_of_lt_of_eq _ hβ
    rw [inverse h₂ ha, inverse h₂ ha, hb]
    have hp := one_div_pos.mpr hs
    exact add_lt_add_right (div_lt_div_of_pos_right (by linarith) hs) _

/-- The hypotheses on the unit of length can always be realized in
the quadratic family in the interval of the induction. -/
theorem choose_unit {c : ℝ} (hc : InteriorParam 2 c) (hp : RepelsPositive (T 2 c)) :
    ∃ D : Model, D.ℓ = 2 ∧ D.c = c ∧ D.r ∈ Ioo (1/4 : ℝ) 1 ∧
      -D.c = D.r + √D.r ∧ D.NegativeCycle [true] 1 ∧
      D.G [true] (D.partner [true] 1 ^ D.α) < 0 := by
  have he : aStar 2 = 2 := by norm_num [aStar]
  obtain ⟨r,hr,ha⟩ := exists_left_fixed hc.one_lt (hc.lt_aStar.trans_eq he)
  let D : Model := ⟨2,c,r,by norm_num,hc,by linarith [hr.1],hp⟩
  exact ⟨D,rfl,rfl,hr,ha,negative rfl ha,(signed_order (D := D) rfl ha hr.2).2.1⟩

end FixedPoint
end Examples

end RealPowers
