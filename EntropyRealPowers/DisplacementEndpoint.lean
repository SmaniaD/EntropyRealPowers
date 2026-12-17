import EntropyRealPowers.DisplacementFunctions
import EntropyRealPowers.LastHyperbolic

/-!
# The right endpoint of the logarithmic interval

At L₀/2 the quotient A/B is exactly d₀. We use this identity to
locate the range of ρ and to bound B(B−A) on the whole interval.
The latter estimate will make a derivative negative when comparing
two possible first displacements.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real

variable {α u v l t x y z : ℝ}

theorem A_endpoint (hα : 0 < α) (ha : α < 1) :
    A α (L₀ α/2) = d₀ α * B α (L₀ α/2) := by
  have he : exp (α*(L₀ α/2)) = exp (α*L₀ α) * exp (-(α*(L₀ α/2))) := by
    rw [← exp_add]
    congr 1
    ring
  rw [L₀_exp hα ha,exp_eq hα,exp_neg_eq hα,div_mul_eq_mul_div,
    eq_div_iff (sub_pos.mpr (d₀_gt hα ha)).ne'] at he
  apply mul_left_cancel₀ hα.ne'
  linarith only [he]

theorem B_endpoint (hα : 0 < α) (ha : α < 1) :
    ((d₀ α)^2-α^2)*B α (L₀ α/2)^2 = 1 := by
  have he := A_sq hα (L₀ α/2)
  rwa [A_endpoint hα ha,mul_pow,← sub_mul] at he

theorem ρ_endpoint (hα : 0 < α) (ha : α < 1) :
    ρ α (L₀ α/2) = ρ₀ α := by
  have hb := B_pos hα (half_pos (L₀_pos hα ha))
  have hd := d₀_pos α
  rw [ρ,W,A_endpoint hα ha,ρ₀]
  field_simp
  ring

theorem L₀_ge (hα : 0 < α) (ha : α < 1) : 1 ≤ L₀ α/2 := by
  have hu := half_pos (L₀_pos hα ha)
  have he : A α (L₀ α/2) ≤ B α (L₀ α/2) := by
    rw [A_endpoint hα ha]
    exact mul_le_of_le_one_left (B_pos hα hu).le (d₀_le _)
  have ht : B α (L₀ α/2) ≤ L₀ α/2 * A α (L₀ α/2) := by
    rw [B,A,div_le_iff₀ hα]
    exact (Last.sinh_le_mul_cosh (mul_pos hα hu).le).trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (A_pos α (L₀ α/2))
  rw [one_mul]
  exact he.trans ht

theorem B_ratio_mono (hα : 0 < α) (hu : 0 ≤ u) (huv : u ≤ v) :
    B α u / W α u ≤ B α v / W α v := by
  have h := B_nonneg hα (sub_nonneg.mpr huv)
  rw [B_sub] at h
  rw [div_le_div_iff₀ (W_pos hα hu) (W_pos hα (hu.trans huv)),W,W]
  linarith only [h]

theorem B_gap (hα : 0 < α) (ha : α < 1) (hu : 0 ≤ u) (hu' : u ≤ L₀ α/2) :
    B α u * (B α u - A α u) < 1 := by
  have hc := B_nonneg hα hu
  have hb := B_pos hα (half_pos (L₀_pos hα ha))
  have he := B_nonneg hα (sub_nonneg.mpr hu')
  rw [B_sub, A_endpoint hα ha] at he
  have hf : d₀ α * B α u ≤ A α u := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [he]
  have hle := pow_le_pow_left₀ hc ((B_mono hα).monotone hu') 2
  calc
    _ ≤ B α u * (B α u - d₀ α * B α u) := mul_le_mul_of_nonneg_left (by linarith) hc
    _ = (1-d₀ α) * B α u ^ 2 := by ring
    _ ≤ (1-d₀ α) * B α (L₀ α/2) ^ 2 :=
      mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (d₀_le _))
    _ < _ := (mul_lt_mul_of_pos_right (d₀_gap hα ha)
      (sq_pos_of_pos hb)).trans_eq (B_endpoint hα ha)

/-- Parametrize the coefficient at x by a unique point of the
logarithmic interval. -/
theorem exists_ρ {d : ℝ} (hα : 0 < α) (ha : α < 1) (hd : ρ₀ α < d) (hd' : d < 1) :
    ∃! u, u ∈ Ioo 0 (L₀ α/2) ∧ ρ α u = d := by
  have he := half_pos (L₀_pos hα ha)
  have hc : ContinuousOn (ρ α) (Icc 0 (L₀ α/2)) :=
    fun x hx ↦ (ρ_deriv hα (W_pos hα hx.1).ne').continuousAt.continuousWithinAt
  obtain ⟨u,hu,hud⟩ := intermediate_value_Icc' he.le hc
    (show d ∈ Icc (ρ α (L₀ α/2)) (ρ α 0) by
      rw [ρ_endpoint hα ha,ρ_zero]; exact ⟨hd.le,hd'.le⟩)
  refine ⟨u, ⟨⟨hu.1.lt_of_ne ?_, hu.2.lt_of_ne ?_⟩,hud⟩,?_⟩
  · rintro rfl
    rw [ρ_zero] at hud
    exact hd'.ne hud.symm
  · rintro rfl
    rw [ρ_endpoint hα ha] at hud
    exact hd.ne hud
  · rintro v ⟨hv,hv'⟩
    exact (ρ_anti hα ha).injOn hv.1.le hu.1 (hv'.trans hud.symm)

end Displacement

end RealPowers
