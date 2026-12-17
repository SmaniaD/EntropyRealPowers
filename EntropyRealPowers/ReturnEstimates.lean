import EntropyRealPowers.MovingPreimage

/-!
# Estimates at a first return, with the induction already completed

We collect three applications of the sign theorem. Proposition 7.1
allows a range of exponents. We use the exponent of the article in
the quotient and then obtain an estimate for the derivative of the
distance itself before raising it to that power.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c s e t p : ℝ} {d : ℕ}

/-- Proposition 7.1, with p denoting the variable exponent. The proof
also permits an equality at the last return. -/
theorem successive_minima_estimate (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hp : 0 < p) (hp' : p ≤ alpha ℓ / 2)
    (hs : s ∈ Ioc 0 (M ℓ c)) (h : FirstReturn (T ℓ c) s d) :
    1 ≤ H (T ℓ c) s d + ∑ i ∈ Finset.Ioo 0 d,
      (s / (T ℓ c)^[i] s) ^ p * (1 - returnRatio (T ℓ c) s d i) * leftH (T ℓ c) s i :=
  successive_minima hℓ hc hr (sign_on_rising hℓ hc hr) (minimum_scale hℓ hc hr)
    hp hp' hs h

/-- Combine Lemma 8.2 with the endpoint comparison. The same function
is used at finite and infinite return times. On the exceptional set
it is given by an absolutely convergent series. -/
theorem continuous_return_quotient (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (he : e ∈ Ioo 0 (M ℓ c)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    let F := Avoidance.joined ℓ c t
    ReturnQuotient ℓ c e t F ∧
    Avoidance.LengthZero (F '' NoStrictReturn ℓ c e) ∧
    IsMinOn F (Icc e (M ℓ c)) (M ℓ c) ∧
    1 / (2 * aStar ℓ ^ ℓ) ≤ F (M ℓ c) := by
  have hf := Avoidance.joined_returnQuotient hℓ hc hr he ht
  exact ⟨hf, hf.image_length_zero hℓ hc hr he ht,
    fun _ hx ↦ LowerBound.endpoint_minimum hℓ hc hr (sign_on_rising hℓ hc hr)
      (minimum_scale hℓ hc hr) he ht hf hx, LowerBound.anchor hℓ hc hr he ht hf⟩

/-- At a finite first return there is no convergence issue at either
endpoint of the weight interval. -/
theorem first_return_sum_pos (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hs : s ∈ Ioc 0 (M ℓ c))
    (h : FirstReturn (T ℓ c) s d) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < C (T ℓ c) s d t :=
  (first_return_bound hℓ hc hr).sum_pos hℓ hs.1 hs.2 h ht

/-- The unpowered speed estimate just after Theorem 5.1. Here we
apply the bound with terminal value zero. The assumption on periodic
orbits only concerns the cycles with positive minimum. -/
theorem Preimage.distance_speed (hp : Preimage ℓ c s d)
    (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c) (hr : RepelsPositive (T ℓ c)) :
    s ^ (1 - eta ℓ) / (2 * aStar ℓ ^ ℓ) ≤ -deriv (movingDistance ℓ c s d) c := by
  have h := (first_return_bound hℓ hc hr s d hp.pos hp.lt.le hp.firstReturn
    1 (right_mem_Icc.mpr zero_le_one)).2
  rw [hp.hit, mul_zero, mul_zero, sub_zero] at h
  have hx := (hp.distance_spec hℓ).2.2.2.velocity hp hℓ
  simp only [add_sub_cancel_right] at hx
  rw [hx.deriv, neg_neg, Real.rpow_sub hp.pos, Real.rpow_one]
  have h₁ := Real.rpow_pos_of_pos hp.pos (eta ℓ)
  have h₂ := Real.rpow_pos_of_pos (aStar_pos hℓ) ℓ
  rw [div_le_iff₀ (by positivity), div_le_iff₀ h₁]
  linarith

end RealPowers
