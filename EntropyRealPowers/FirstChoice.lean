import EntropyRealPowers.FirstFactor

/-!
# Keeping the factor for the next comparison

For fixed u we maximize the expression obtained after division by
E(v)². The term depending on v is
`exp(2v) * (2 Bᵤ B(u−v)/W(v) − 1)`.
We estimate its first derivative directly. The sign reduces to
Bᵤ(Bᵤ−Aᵤ) < 1 and the identity A² − α²B² = 1.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real

variable {α u v l t x y z : ℝ}

theorem B_ratio_deriv (hα : 0 < α) (ht : 0 ≤ t) :
    HasDerivAt (fun x ↦ B α x / W α x) (1/W α t^2) t := by
  have h := (B_deriv hα t).div (W_deriv hα t) (W_pos hα ht).ne'
  apply h.congr_deriv
  congr 1
  rw [W]
  linarith only [A_sq hα t]

theorem shift_B (hα : 0 < α) (ht : 0 ≤ t) (u : ℝ) :
    B α (u-t)/W α t = B α u - W α u*(B α t/W α t) := by
  have hp := W_pos hα ht
  rw [B_sub]
  field_simp
  rw [W,W]
  ring

/-- With b(t) = B(u−t)/W(t) the bound for 2b+b' follows from one
algebraic inequality. -/
theorem shift_bound (hα : 0 < α) (ha : α < 1) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    2*(B α u - W α u*(B α t/W α t)) - W α u*(1/W α t^2) ≤ B α u-A α u := by
  have hp := W_pos hα ht
  have hle : 1 ≤ 2*(B α t/W α t) + 1/W α t^2 := by
    field_simp
    rw [W]
    linarith only [A_sq hα t,
      mul_nonneg (show 0 ≤ 1-α^2 by nlinarith) (sq_nonneg (B α t))]
  have he := mul_le_mul_of_nonneg_left hle (W_pos hα hu).le
  linarith only [he,show W α u = A α u + B α u from rfl]

theorem shift_exp (hα : 0 < α) (ha : α < 1) (hu : 0 ≤ u) (hu' : u ≤ L₀ α/2)
    (hv : 0 ≤ v) :
    exp (2*v)*(2*B α u*(B α (u-v)/W α v)-1) ≤ 2*B α u^2-1 := by
  let F : ℝ → ℝ := fun t ↦ exp (2*t)*(2*B α u*(B α u-W α u*(B α t/W α t))-1)
  have hf : AntitoneOn F (Ici 0) := by
    have hd (t : ℝ) (ht : 0 ≤ t) :=
      ((hasDerivAt_id' t).const_mul 2).exp.fun_mul
        (((((B_ratio_deriv hα ht).const_mul (W α u)).const_sub (B α u)).const_mul
          (2*B α u)).sub_const 1)
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht ↦ (hd _ ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hd _ (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have he := (hd _ (interior_subset ht)).deriv
      change deriv F t = _ at he
      rw [he]
      have hle := (mul_le_mul_of_nonneg_left (shift_bound hα ha (interior_subset ht) hu)
        (B_nonneg hα hu)).trans (B_gap hα ha hu hu').le
      linarith only [mul_le_mul_of_nonneg_left hle (exp_pos (2*t)).le]
  have h := hf self_mem_Ici hv hv
  rw [shift_B hα hv]
  apply h.trans
  simp [F,pow_two,mul_assoc]

/-- We divide out the factor E(v)² before estimating the first
quotient. This keeps the dependence on v in a single term. -/
theorem choice_identity (hα : 0 < α) (hu : 0 < u) (hv : 0 ≤ v) :
    (exp (2*(u-v))-1) * W α v^2 / (B α u * W α u) +
      2*B α (u-v)*(W α v / W α u) =
    (exp (2*u)+exp (2*v)*(2*B α u*(B α (u-v)/W α v)-1)) /
      (B α u * W α u) * E α v^2 := by
  have hw := W_pos hα hu.le
  have hw' := W_pos hα hv
  have hb := B_pos hα hu
  have he : exp (-v)^2 = (exp (2*v))⁻¹ := by
    rw [pow_two,← exp_add,← exp_neg]
    congr 1
    ring
  rw [mul_sub,exp_sub,E,mul_pow,he]
  field_simp
  ring

theorem choice_le (hα : 0 < α) (ha : α < 1) (hu : 0 < u) (hu' : u ≤ L₀ α/2)
    (hv : 0 ≤ v) :
    (exp (2*(u-v))-1) * W α v^2 / (B α u * W α u) +
      2*B α (u-v)*(W α v / W α u) ≤ Ω α * E α v^2 := by
  rw [choice_identity hα hu hv]
  have hb := B_pos hα hu
  have hw := W_pos hα hu.le
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ (exp (2*u)+(2*B α u^2-1)) / (B α u * W α u) :=
      div_le_div_of_nonneg_right (add_le_add_right (shift_exp hα ha hu.le hu' hv) _)
        (mul_pos hb hw).le
    _ = (exp (2*u)-1)/(B α u*W α u) + 2*(B α u/W α u) := by field_simp; ring
    _ ≤ Ω α := first_sum_le hα ha hu hu'

end Displacement

end RealPowers
