import EntropyRealPowers.Expansion
import EntropyRealPowers.Orbit

/-!
# The Schwarzian sum on a finite segment

The proof of Proposition 4.2 uses the sign of each summand. We record
the full formula as well. The same calculation under a translation
gives the Schwarzian and the logarithmic derivative used in Section 8.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {f : ℝ → ℝ} {ℓ x c : ℝ} {n : ℕ}

/-- Iterate the Schwarzian chain rule, keeping the input conditions
only through time n−1. No derivative at the terminal point is needed. -/
theorem schwarzian_iterate_sum
    (h : ∀ i < n, ContDiffAt ℝ 3 f (f^[i] x) ∧ deriv f (f^[i] x) ≠ 0) :
    ContDiffAt ℝ 3 (f^[n]) x ∧ deriv (f^[n]) x ≠ 0 ∧
    schwarzian (f^[n]) x =
      ∑ i ∈ Finset.range n, schwarzian f (f^[i] x) * (deriv (f^[i]) x)^2 := by
  induction n with
  | zero => simp [schwarzian, contDiffAt_id]
  | succ n ih =>
    obtain ⟨hf,hd⟩ := h n (Nat.lt_succ_self _)
    obtain ⟨hg,he,hs⟩ := ih (fun i hi ↦ h i (by omega))
    rw [iterate_succ']
    refine ⟨hf.comp x hg, ?_, ?_⟩
    · rw [deriv_comp x (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
      exact mul_ne_zero hd he
    · rw [schwarzian_comp hg hf he hd, hs, Finset.sum_range_succ, add_comm]

/-- The translated map has its critical point at −c. -/
theorem T_local_formulas (hℓ : 1 < ℓ) (hx : x ≠ -c) :
    nonlinearity (T ℓ c) x = (ℓ-1)/(x+c) ∧
      schwarzian (T ℓ c) x = (1-ℓ^2)/(2*(x+c)^2) := by
  let u : ℝ → ℝ := fun y ↦ y+c
  have hux : u x ≠ 0 := mt eq_neg_of_add_eq_zero_left hx
  have hd : deriv u = fun _ ↦ 1 := funext fun y ↦ ((hasDerivAt_id' y).add_const c).deriv
  have hu : ContDiffAt ℝ 3 u x := contDiffAt_id.add contDiffAt_const
  have hf : ContDiffAt ℝ 3 (family ℓ 0) (u x) := (family_analyticAt ℓ 0 hux).contDiffAt
  have hdu : deriv u x ≠ 0 := by rw [hd]; exact one_ne_zero
  have hdf := family_deriv_ne hℓ 0 hux
  have hT : T ℓ c = family ℓ 0 ∘ u := by ext; simp [T,family,u]
  have hn : nonlinearity u x = 0 := by simp [nonlinearity, hd]
  have hs : schwarzian u x = 0 := by simp [schwarzian, hd]
  rw [hT, nonlinearity_comp hu hf hdu hdf, schwarzian_comp hu hf hdu hdf,
    family_nonlinearity hℓ 0 hux, family_schwarzian hℓ 0 hux, hd, hn, hs]
  simp [u]

theorem T_log_deriv (hℓ : 1 < ℓ) (hx : x ≠ -c) :
    HasDerivAt (fun y ↦ Real.log |deriv (T ℓ c) y|) ((ℓ-1)/(x+c)) x := by
  have hf : ContDiffAt ℝ 2 (T ℓ c) x := (T_analyticAt ℓ c hx).contDiffAt
  have hd : ContDiffAt ℝ 1 (deriv (T ℓ c)) x := hf.derivWithin (by norm_num)
  have hne : deriv (T ℓ c) x ≠ 0 :=
    T_deriv_ne hℓ (Real.rpow_pos_of_pos (abs_pos.mpr
      (show x+c ≠ 0 from mt eq_neg_of_add_eq_zero_left hx)) _)
  simp only [Real.log_abs]
  rw [← (T_local_formulas hℓ hx).1]
  exact (hd.differentiableAt one_ne_zero).hasDerivAt.log hne

end RealPowers
