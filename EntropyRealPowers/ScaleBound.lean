import EntropyRealPowers.IntermediateScale

/-!
# The smallest intermediate point in the original unit

This is Proposition 6.2. We state the estimate for any positive lower
bound b on the intermediate positions. This includes the actual minimum
and also the lower bounds needed after cutting at one of the records in
Section 7. A zero terminal value needs no regular inverse at the last step.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c x b : ℝ} {m : ℕ}

/-- The translated map with the unit of length used in the original
statement of Theorem 5.1. -/
def originalModel (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) : Model := ⟨ℓ,c,1,hℓ,hc,one_pos,hr⟩

@[simp] theorem originalModel_f (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) : (originalModel hℓ hc hr).f = T ℓ c := by
  funext z
  simp [Model.f, originalModel]

@[simp] theorem originalModel_a (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) : (originalModel hℓ hc hr).a = -c := by
  simp [Model.a, originalModel]

theorem smallest_intermediate (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hs : (originalModel hℓ hc hr).SignThrough m)
    (hm : 0 < m) (hx : 0 ≤ x) (hb : 0 < b) (hy : (T ℓ c)^[m] x < b)
    (hi : ∀ i, 0 < i → i < m → x < (T ℓ c)^[i] x ∧ b ≤ (T ℓ c)^[i] x) :
    1 - ((T ℓ c)^[m] x / b) ^ (alpha ℓ / 2) ≤ H (T ℓ c) x m := by
  let D := originalModel hℓ hc hr
  have hf : D.f = T ℓ c := originalModel_f _ _ _
  have ha : D.α = alpha ℓ := rfl
  rw [← hf] at hi hy ⊢
  rw [← ha]
  rcases (D.iterate_nonneg x hm).eq_or_lt with he | hp
  · rw [H_of_hit hm he.symm, ← he, zero_div, Real.zero_rpow (half_pos D.α_pos).ne',
      sub_zero]
  by_cases hm' : m = 1
  · rw [hm', H_one]
    exact sub_le_self _ (Real.rpow_nonneg (div_nonneg (hm' ▸ hp.le) hb.le) _)
  have hreg : Regular D.f x m := by
    apply Model.regular_of_positive
    intro i h₀ him
    rcases him.eq_or_lt with rfl | hlt
    · exact hp
    · exact hx.trans_lt (hi i h₀ hlt).1
  have seg := Model.segment_read hreg
  let W := D.read x m
  have he : W.length = m := D.read_length _ _
  have hsign : D.SignThrough W.length := he.symm ▸ hs
  have hx' : 0 ≤ D.g W (D.f^[m] x) := seg.start.symm ▸ hx
  have hh : D.High (D.g W (D.f^[m] x)) W.length (D.g W (D.f^[m] x)) := by
    rw [seg.start, he]
    exact fun i hi₀ him ↦ (hi i hi₀ him).1
  have hmin : ∀ i, 0 < i → i < W.length → b ≤ D.f^[i] (D.g W (D.f^[m] x)) := by
    rw [seg.start, he]
    exact fun i hi₀ him ↦ (hi i hi₀ him).2
  have hbound := Model.smallest_intermediate_pos hsign (by omega) seg.domain hx' hh hy hmin
  rwa [seg.H_eq, he] at hbound

end RealPowers
