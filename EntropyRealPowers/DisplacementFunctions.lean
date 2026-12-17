import EntropyRealPowers.DisplacementBasic

/-!
# Addition formulas in logarithmic coordinates

We use the same hyperbolic functions at the endpoints of an inverse
branch and at consecutive minima. The subtraction formulas explain
why the factor W appears when we repeat the comparison.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real

variable {α u v l t x y z : ℝ}

@[simp] theorem A_zero (α : ℝ) : A α 0 = 1 := by simp [A]
@[simp] theorem B_zero (α : ℝ) : B α 0 = 0 := by simp [B]
@[simp] theorem W_zero (α : ℝ) : W α 0 = 1 := by simp [W]
@[simp] theorem ρ_zero (α : ℝ) : ρ α 0 = 1 := by simp [ρ]
@[simp] theorem E_zero (α : ℝ) : E α 0 = 1 := by simp [E]

theorem A_pos (α u : ℝ) : 0 < A α u := cosh_pos _

theorem A_ge (α u : ℝ) : 1 ≤ A α u := one_le_cosh _

theorem B_pos (hα : 0 < α) (hu : 0 < u) : 0 < B α u :=
  div_pos (sinh_pos_iff.mpr (mul_pos hα hu)) hα

theorem B_nonneg (hα : 0 < α) (hu : 0 ≤ u) : 0 ≤ B α u :=
  div_nonneg (sinh_nonneg_iff.mpr (mul_nonneg hα.le hu)) hα.le

theorem B_nonneg_iff (hα : 0 < α) : 0 ≤ B α u ↔ 0 ≤ u := by
  rw [B,le_div_iff₀ hα,zero_mul,sinh_nonneg_iff,mul_nonneg_iff_of_pos_left hα]

theorem B_mono (hα : 0 < α) : StrictMono (B α) :=
  fun _ _ h ↦ div_lt_div_of_pos_right (sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left h hα)) hα

theorem W_pos (hα : 0 < α) (hu : 0 ≤ u) : 0 < W α u :=
  add_pos_of_pos_of_nonneg (A_pos _ _) (B_nonneg hα hu)

theorem E_pos (hα : 0 < α) (hu : 0 ≤ u) : 0 < E α u := mul_pos (exp_pos _) (W_pos hα hu)

/-- Our normalization is B(u) = sinh(αu)/α. Restoring the factor α
gives the identity for cosh and sinh which will cancel the terms in the
derivative of ρ. -/
theorem A_sq (hα : 0 < α) (u : ℝ) : (A α u)^2 - α^2 * (B α u)^2 = 1 := by
  rw [A,B,← mul_pow,mul_div_cancel₀ _ hα.ne',cosh_sq_sub_sinh_sq]

theorem exp_eq (hα : 0 < α) (u : ℝ) : exp (α*u) = A α u + α*B α u := by
  rw [A,B,mul_div_cancel₀ _ hα.ne',cosh_add_sinh]

theorem exp_neg_eq (hα : 0 < α) (u : ℝ) : exp (-(α*u)) = A α u - α*B α u := by
  rw [A,B,mul_div_cancel₀ _ hα.ne',cosh_sub_sinh]

theorem A_sub (hα : 0 < α) (u v : ℝ) :
    A α (u-v) = A α u * A α v - α^2 * B α u * B α v := by
  simp only [A,B,mul_sub,cosh_sub]
  field_simp

theorem B_sub (α u v : ℝ) :
    B α (u-v) = B α u * A α v - A α u * B α v := by
  simp only [A,B,mul_sub,sinh_sub]
  ring

/-- Combine the two subtraction formulas. The coefficient of B(v) is
the negative of the derivative of W at u. -/
theorem W_sub (hα : 0 < α) (u v : ℝ) :
    W α (u-v) = W α u * A α v - (A α u + α^2*B α u)*B α v := by
  rw [W,A_sub hα,B_sub,W]
  ring

theorem W'_sub (hα : 0 < α) (u v : ℝ) :
    A α (u-v) + α^2*B α (u-v) =
    (A α u + α^2*B α u)*A α v - α^2*W α u*B α v := by
  rw [A_sub hα,B_sub,W]
  ring

/-- Divide the subtraction formula by W(u). The new expression involves
only the logarithmic derivative ρ at u and the displacement v. -/
theorem tangent_eq (hα : 0 < α) (hu : 0 ≤ u) (v : ℝ) :
    A α v - ρ α u * B α v = W α (u-v)/W α u := by
  have hp := W_pos hα hu
  rw [ρ,W_sub hα]
  field_simp

/-- The ratio of the two subtraction formulas recovers ρ at the next
point. The additional positivity hypothesis permits division by W(u−v). -/
theorem tangent_ratio (hα : 0 < α) (hu : 0 ≤ u)
    (hw : 0 < W α (u-v)) :
    (ρ α u * A α v - α^2*B α v)/(A α v - ρ α u * B α v) = ρ α (u-v) := by
  have hp := W_pos hα hu
  rw [tangent_eq hα hu,ρ,ρ,W'_sub hα]
  field_simp

theorem A_deriv (hα : 0 < α) (u : ℝ) : HasDerivAt (A α) (α^2*B α u) u := by
  have he := (Real.hasDerivAt_cosh (α * u)).comp u ((hasDerivAt_id' u).const_mul α)
  apply he.congr_deriv
  rw [B]
  field_simp

theorem B_deriv (hα : 0 < α) (u : ℝ) : HasDerivAt (B α) (A α u) u := by
  have he := (Real.hasDerivAt_sinh (α * u)).comp u ((hasDerivAt_id' u).const_mul α)
  apply (he.div_const α).congr_deriv
  rw [A]
  field_simp

theorem W_deriv (hα : 0 < α) (u : ℝ) :
    HasDerivAt (W α) (A α u + α^2*B α u) u := by
  rw [add_comm]
  exact (A_deriv hα _).add (B_deriv hα _)

/-- After the quotient rule the numerator contains A²−α²B². Its
constant value makes the sign independent of u. -/
theorem ρ_deriv (hα : 0 < α) (hu : W α u ≠ 0) :
    HasDerivAt (ρ α) (-(1-α^2) / (W α u)^2) u := by
  have hn := (A_deriv hα u).add ((B_deriv hα u).const_mul (α^2))
  apply (hn.div (W_deriv hα u) hu).congr_deriv
  congr 1
  simp only [Pi.add_apply, W]
  linarith only [A_sq hα u, congrArg (fun x ↦ x * α^2) (A_sq hα u)]

/-- In the product exp(−u) W(u), the terms involving A cancel.
The remaining factor B(u) changes sign exactly at zero. -/
theorem E_deriv (hα : 0 < α) (u : ℝ) :
    HasDerivAt (E α) (-(1-α^2)*exp (-u)*B α u) u := by
  have hn := (hasDerivAt_id' u).neg.exp
  apply (hn.fun_mul (W_deriv hα u)).congr_deriv
  simp only [Pi.neg_apply, W]
  ring

theorem ρ_anti (hα : 0 < α) (ha : α < 1) : StrictAntiOn (ρ α) (Ici 0) := by
  have hd (u : ℝ) (hu : u ∈ Ici (0:ℝ)) := ρ_deriv hα (W_pos hα hu).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun x hx ↦ (hd _ hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by nlinarith)) (sq_pos_of_pos (W_pos hα hx'))

/-- E has a global maximum at zero, even if the argument on one
side of a displacement is negative. -/
theorem E_le (hα : 0 < α) (ha : α < 1) (u : ℝ) : E α u ≤ 1 := by
  have hc := fun x ↦ (E_deriv hα x).continuousAt
  have hf := fun x ↦ (E_deriv hα x).differentiableAt
  have hne : -(1-α^2) ≤ 0 := by nlinarith
  rw [← E_zero α]
  rcases le_total u 0 with hu | hu
  · apply monotoneOn_of_deriv_nonneg (convex_Iic (0:ℝ))
      (fun x _ ↦ (hc x).continuousWithinAt) (fun x _ ↦ (hf x).differentiableWithinAt) _
      hu self_mem_Iic hu
    intro x hx
    have hx' := mem_Iic.mp (interior_subset hx)
    rw [(E_deriv hα x).deriv]
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hne (exp_pos _).le)
      ((B_mono hα).monotone hx' |>.trans_eq (B_zero _))
  · apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ))
      (fun x _ ↦ (hc x).continuousWithinAt) (fun x _ ↦ (hf x).differentiableWithinAt) _
      self_mem_Ici hu hu
    intro x hx
    rw [(E_deriv hα x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hne (exp_pos _).le)
      (B_nonneg hα (interior_subset hx))

/-- A logarithmic derivative below one and a positive denominator
force a nonnegative argument. -/
theorem nonneg_of_ρ_le (hα : 0 < α) (ha : α < 1) (hw : 0 < W α u)
    (hr : ρ α u ≤ 1) : 0 ≤ u := by
  rw [ρ, div_le_iff₀ hw, one_mul, W] at hr
  apply (B_nonneg_iff hα).mp
  exact nonneg_of_mul_nonneg_right (a := 1-α^2) (by linarith) (by nlinarith)

theorem ρ_le_one (hα : 0 < α) (ha : α < 1) (hu : 0 ≤ u) : ρ α u ≤ 1 :=
  ((ρ_anti hα ha).antitoneOn self_mem_Ici hu hu).trans_eq (ρ_zero _)

end Displacement

end RealPowers
