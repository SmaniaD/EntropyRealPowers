import EntropyRealPowers.AnalyticResults

/-!
# Orbit formulations of the estimates

The induction uses a word before differentiating any inverse branch. Here
we remove the choice of word. In particular the statement about a negative
cycle can be used directly with the iterates of the translated map.

We also choose an index realizing the minimum in Proposition 6.2 and give
the derivative identity of Proposition 5.4 in the order in which the two
sums occur in the manuscript.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {x : ℝ} {m : ℕ}

/-- Lemma 10.3 with the comparison from Sections 11–13 supplied. At this
step the bound at period m is available. -/
theorem next_sign (hs : D.SignThrough m) (hc : D.CyclesThrough m) :
    D.SignThrough (m+1) :=
  sign_step hs hc allComparisons

/-- The strict minimum guarantees that the word of the actual orbit
is a cycle in the sense used in the induction. -/
theorem cycle_from_orbit (hm : 0 < m) (hx : 0 < x) (he : D.f^[m] x = x)
    (hi : ∀ i, 0 < i → i < m → x < D.f^[i] x) :
    D.Cycle (D.read x m) x := by
  have hr : Regular D.f x m := by
    apply regular_of_positive
    intro i hi' him
    rcases him.eq_or_lt with rfl | hlt
    · rwa [he]
    · exact hx.trans (hi i hi' hlt)
  have hs := segment_read hr
  rw [he] at hs
  exact ⟨hs, by rw [word_ne_iff, read_length]; exact hm, hx, by rwa [read_length]⟩

/-- In arbitrary positive units the inequality holds at the first visit
back to a positive periodic minimum. -/
theorem cycle_bound_orbit (hm : 0 < m) (hx : 0 < x) (he : D.f^[m] x = x)
    (hi : ∀ i, 0 < i → i < m → x < D.f^[i] x) (hn : P D.f x m < 0) :
    min D.threshold ((1 + D.α) * |P D.f x m|) ≤ H D.f x m := by
  have h := cycle_from_orbit hm hx he hi
  have hb := cycle_bound h
  rw [h.P_eq, h.H_eq, read_length] at hb
  exact hb hn

end Model

variable {ℓ c x : ℝ} {m : ℕ}

/-- Theorem 10.1 in the coordinate z = x − c. No word, unit of length
or induction hypothesis has to be supplied. -/
theorem negative_cycle_estimate (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hm : 0 < m) (hx : 0 < x)
    (he : (T ℓ c)^[m] x = x) (hi : ∀ i, 0 < i → i < m → x < (T ℓ c)^[i] x)
    (hn : P (T ℓ c) x m < 0) :
    min (max ((1 + alpha ℓ) / 2) (36 * (1 + alpha ℓ) / (63 + 16 * (alpha ℓ)^2)))
      ((1 + alpha ℓ) * |P (T ℓ c) x m|) ≤ H (T ℓ c) x m := by
  have h := Model.cycle_bound_orbit (D := originalModel hℓ hc hr) hm hx
  rw [originalModel_f] at h
  exact h he hi hn

/-- Proposition 6.2. There is a smallest intermediate point as soon
as the length is at least two. The endpoint is allowed to be zero. -/
theorem bound_at_smallest_intermediate (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hm : 2 ≤ m) (hx : 0 ≤ x)
    (hi : ∀ i, 0 < i → i < m → max x ((T ℓ c)^[m] x) < (T ℓ c)^[i] x) :
    ∃ j ∈ Finset.Ioo 0 m,
      (∀ i ∈ Finset.Ioo 0 m, (T ℓ c)^[j] x ≤ (T ℓ c)^[i] x) ∧
      1 - ((T ℓ c)^[m] x / (T ℓ c)^[j] x) ^ (alpha ℓ / 2) ≤ H (T ℓ c) x m := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.Ioo 0 m)
    (fun i ↦ (T ℓ c)^[i] x) ⟨1, Finset.mem_Ioo.mpr ⟨by decide, by omega⟩⟩
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ioo.mp hj
  obtain ⟨ha,hb⟩ := max_lt_iff.mp (hi j hj₁ hj₂)
  exact ⟨j,hj,hmin,minimum_scale hℓ hc hr (by omega) hx (hx.trans_lt ha) hb
    (fun i h₁ h₂ ↦ ⟨(max_lt_iff.mp (hi i h₁ h₂)).1, hmin i (Finset.mem_Ioo.mpr ⟨h₁,h₂⟩)⟩)⟩

/-- Equation (5.11). The right time is a length counted from index i.
When the full segment is a first return, `FirstReturn.from_intermediate`
identifies this length with the first return time at that point. -/
theorem derivative_by_minima (hℓ : 1 < ℓ) (hx : 0 < x)
    (hz : ∀ i, 0 < i → i < m → x < (T ℓ c)^[i] x) (t : ℝ) :
    (-1 / delta ℓ) * deriv (fun s ↦ C (T ℓ c) s m t) x =
      ∑ i ∈ Finset.Ioo 0 m, t^i * leftCurv (T ℓ c) x i *
        C (T ℓ c) ((T ℓ c)^[i] x) (rightTime (T ℓ c) x m i) t := by
  rw [(decomposition_at_minimum hℓ hx hz t).deriv, ← mul_assoc,
    show -1 / delta ℓ * -delta ℓ = 1 by field_simp [(delta_pos hℓ).ne'], one_mul]

end RealPowers
