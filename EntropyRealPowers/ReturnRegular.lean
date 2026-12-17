import EntropyRealPowers.Curvature
import EntropyRealPowers.Words

/-!
# Regularity up to a first return

When an iterate lands at zero, its derivative vanishes because the last
step is critical. This also controls the behavior near the origin when
the origin itself is periodic.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c s : ℝ} {d : ℕ}

theorem T_deriv_of_hit (hℓ : 1 < ℓ) (hd : 0 < d) (he : (T ℓ c)^[d] s = 0) :
    deriv ((T ℓ c)^[d]) s = 0 := by
  cases d with
  | zero => omega
  | succ d =>
    rw [iterate_succ_apply', T_eq_zero_iff hℓ] at he
    rw [deriv_iterate_succ (T_differentiable hℓ c), T_deriv hℓ, he, mul_zero, mul_zero]

/-- All positive points sufficiently near a periodic origin have this
same first return. The derivative of `s - T^[d] s` at zero is one. -/
theorem FirstReturn.near_origin (h : FirstReturn (T ℓ c) 0 d) (hℓ : 1 < ℓ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), FirstReturn (T ℓ c) s d := by
  have he := h.last.antisymm (T_iterate_nonneg ℓ c _ h.time_pos)
  have hv := ((T_differentiable hℓ c).iterate d 0).hasDerivAt
  rw [T_deriv_of_hit hℓ h.time_pos he] at hv
  have hdiff := (hasDerivAt_id' (0 : ℝ)).sub hv
  have hlt := right_of_increasing_zero (f := fun x ↦ x - (T ℓ c)^[d] x)
    (by simp [he]) hdiff (by norm_num)
  have hi : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i ∈ Ioo 0 d, s < (T ℓ c)^[i] s := by
    apply (eventually_all_finite (finite_Ioo _ _)).mpr
    intro i hi
    exact continuousAt_id.eventually_lt ((continuous_T hℓ c).iterate i).continuousAt
      (h.above i hi.1 hi.2)
  filter_upwards [hlt, hi.filter_mono nhdsWithin_le_nhds] with s hs ha
  exact ⟨h.time_pos, (sub_pos.mp hs).le, fun i h₀ hd ↦ ha i ⟨h₀,hd⟩⟩

end RealPowers
