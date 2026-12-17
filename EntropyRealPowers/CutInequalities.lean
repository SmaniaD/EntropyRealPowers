import EntropyRealPowers.CutNumerators

/-!
# Inequalities at the multiplier cut

Here we recover the rational inequalities from the polynomial signs.
We keep the positive denominator in each identity. This specifies
precisely which factors may be cleared when an inequality is applied.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

variable {α p : ℝ}

/-- The entry bound when there are no intermediate visits. -/
theorem cut_entry (hα : 0 < α) (hα' : α < 1) :
    1 + α / (1 + α*h₀ α) ≤ h₀ α/P₀ := by
  have hM := M₀_pos α
  have hp := P₀_pos
  have hd : 0 < M₀ α + α * (1+α) := by positivity
  have he : (h₀ α/P₀ - (1 + α / (1 + α*h₀ α))) *
      (P₀ * M₀ α * (M₀ α + α * (1+α))) = entryNumerator α (M₀ α) := by
    unfold entryNumerator h₀
    field_simp
  have h := entry_positive hα hα'
  rw [← he] at h
  exact (sub_pos.mp (pos_of_mul_pos_left h (by positivity))).le

/-- The estimate used after bounding all visits by `J₀`. -/
theorem cut_medium (hα : 0 < α) (hα' : α < 1) :
    α^2 * P₀^2 * M₀ α * J₀ α / (1+α) ≤
      (A₀ α + 2*P₀) * (A₀ α - P₀ * (M₀ α - 1)) := by
  have hM := M₀_pos α
  have he : ((A₀ α + 2*P₀) * (A₀ α - P₀ * (M₀ α - 1)) -
      α^2 * P₀^2 * M₀ α * J₀ α / (1+α)) * ((M₀ α)^2 * (1+α)) =
      mediumNumerator α (M₀ α) := by
    rw [A₀_eq]
    unfold mediumNumerator J₀
    field_simp
  have h := medium_positive hα hα'
  rw [← he] at h
  exact (sub_pos.mp (pos_of_mul_pos_left h (by positivity))).le

/-- The test at the second visit is strictly positive at the cut. -/
theorem cut_large (hα : 0 < α) (hα' : α < 1) : 0 < Q α P₀ := by
  let m := M₀ α
  let L := m-1+α^2+P₀*m
  let N := L+P₀*m
  have hm : 0 < m := M₀_pos α
  have hk : 0 < m-1+α^2 := by
    dsimp [m]
    nlinarith [M₀_lower α, sq_nonneg α]
  have hp := P₀_pos
  have hl : 0 < L := add_pos hk (mul_pos hp hm)
  have hn : 0 < N := add_pos hl (mul_pos hp hm)
  have hL : (A₀ α + P₀) * m = L := by rw [add_mul, A₀_mul]
  have hN : (A₀ α + 2*P₀) * m = N := by
    rw [add_mul, A₀_mul]
    unfold N L m
    ring
  have he : Q α P₀ * (m*N*L) = largeNumerator (α^2) m := by
    rw [Q, firstTest, (eq_div_iff hm.ne').mpr hN, (eq_div_iff hm.ne').mpr hL, A₀_eq]
    change _ = largeNumerator _ (M₀ α)
    dsimp only [m] at *
    field_simp
    dsimp [largeNumerator, correction, N, L]
    ring
  have h := large_positive hα hα'
  rw [← he] at h
  exact pos_of_mul_pos_left h (by positivity)

/-- The last arithmetic bound is also used when ordering the meetings. -/
theorem cut_later (hα : 0 < α) (hα' : α < 1) :
    (1 - α^2) * (1 - 1/(P₀*M₀ α)) ≤ 1/18 := by
  have hM := M₀_pos α
  have hp := P₀_pos
  have h := later_positive hα hα'
  unfold laterNumerator at h
  field_simp
  linarith

/-- The rational bound used at the intermediate visits. -/
def V (α : ℝ) := α*(1-α)*(1+2*α)/(1+α-α^2+α^3)

theorem V_denom (hα : 0 < α) (hα' : α < 1) :
    0 < 1+α-α^2+α^3 := by
  nlinarith [pow_pos hα 3]

theorem V_nonneg (hα : 0 < α) (hα' : α < 1) : 0 ≤ V α :=
  (div_pos (mul_pos (mul_pos hα (sub_pos.mpr hα')) (by positivity)) (V_denom hα hα')).le

/-- The right side is the bound we need to recover after one visit.
Once the positive denominator of V is cleared, the difference is
controlled by the preceding polynomial estimate. -/
theorem intermediate_induction (hα : 0 < α) (hα' : α < 1) :
    1 + α*J₀ α/2 + (1 - (1-α)*J₀ α/2)*V α ≤ J₀ α := by
  have hd := V_denom hα hα'
  have h := Vpoly_positive hα hα'
  unfold VpolyNumerator at h
  dsimp only at h
  unfold V J₀
  field_simp
  linarith

/-- The correction to the two fractions in the one-visit inequality. -/
theorem correction_at_threshold (hα : 0 < α) (hα' : α < 1) :
    α^2 * (1-α^2) / 4 ≤ α * ((1-h₀ α)/h₀ α) := by
  have hm := M₀_pos α
  have h := epoly_positive hα hα'
  unfold epolyNumerator at h
  unfold h₀
  field_simp
  apply (mul_le_mul_iff_right₀ hα).mp
  linarith

private theorem rho_denom_pos (α : ℝ) :
    0 < (M₀ α - 1 + α^2)*(14+10*α^2) + 2*M₀ α*(8+9*α^2) := by
  have hm := M₀_pos α
  have hk : 0 < M₀ α - 1 + α^2 := by nlinarith [M₀_lower α, sq_nonneg α]
  positivity

/-- Write the denominator at ρ over a common denominator. The numerator
is exactly the strictly positive expression in the preceding lemma. -/
private theorem rho_denom_eq (α : ℝ) :
    A₀ α + 2*ρ α =
    ((M₀ α - 1 + α^2)*(14+10*α^2) + 2*M₀ α*(8+9*α^2)) /
      (M₀ α*(14+10*α^2)) := by
  have hm := M₀_pos α
  rw [A₀_eq, ρ]
  field_simp

/-- At `ρ` the first visit test is already positive. -/
theorem firstTest_ρ (hα : 0 < α) (hα' : α < 1) : 0 < firstTest α (ρ α) := by
  let E := 14+10*α^2
  let N := (M₀ α - 1 + α^2)*E + 2*M₀ α*(8+9*α^2)
  have hm := M₀_pos α
  have he : 0 < E := by unfold E; positivity
  have hn : 0 < N := rho_denom_pos α
  have hid : firstTest α (ρ α) * (M₀ α * E^2 * N) =
      rho1Numerator (α^2) (M₀ α) := by
    rw [firstTest, rho_denom_eq, A₀_eq]
    unfold ρ
    rw [show 14+10*α^2 = E from rfl,
      show (M₀ α-1+α^2)*E + 2*M₀ α*(8+9*α^2) = N from rfl]
    field_simp
    dsimp [correction, rho1Numerator, N, E]
    ring
  have h := rho1_positive hα hα'
  rw [← hid] at h
  exact pos_of_mul_pos_left h (by positivity)

/-- The second rational estimate at the same value `ρ`. -/
theorem bound_at_ρ (hα : 0 < α) (hα' : α < 1) :
    (M₀ α - 1)*ρ α + α^2*(1-α^2*(1-α^2)/4)*(ρ α)^2 / (A₀ α + 2*ρ α) ≤ A₀ α := by
  let E := 14+10*α^2
  let N := (M₀ α - 1 + α^2)*E + 2*M₀ α*(8+9*α^2)
  have hm := M₀_pos α
  have he : 0 < E := by unfold E; positivity
  have hn : 0 < N := rho_denom_pos α
  have hid : (A₀ α - ((M₀ α - 1)*ρ α +
      α^2*(1-α^2*(1-α^2)/4)*(ρ α)^2 / (A₀ α + 2*ρ α))) * (M₀ α * E * N) =
      rho2Numerator (α^2) (M₀ α) := by
    rw [rho_denom_eq, A₀_eq]
    unfold ρ
    rw [show 14+10*α^2 = E from rfl,
      show (M₀ α-1+α^2)*E + 2*M₀ α*(8+9*α^2) = N from rfl]
    field_simp
    dsimp [rho2Numerator, N, E]
    ring
  have h := rho2_positive hα hα'
  rw [← hid] at h
  exact (sub_pos.mp (pos_of_mul_pos_left h (by positivity))).le

/-- Increasing the multiplier increases each of the two fractions in
the tests. -/
theorem fraction_mono {a b x y : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (a+b*x) ≤ y / (a+b*y) := by
  have hy := hx.trans hxy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hxy ha.le]

/-- Compare the rational and quadratic terms separately. The change
in the quadratic term contains the factor y−x, whose coefficient is
nonnegative when both arguments are at least one half. -/
theorem firstTest_mono (hα : 0 < α) (hα' : α < 1) :
    MonotoneOn (firstTest α) (Ici (1/2)) := by
  intro x hx y hy hxy
  have hx' : 1/2 ≤ x := hx
  have h' := fraction_mono (A₀_pos α) (b := 2) (by norm_num)
    (show 0 ≤ x by linarith) hxy
  unfold firstTest
  rw [mul_div_assoc, mul_div_assoc]
  apply add_le_add _ (mul_le_mul_of_nonneg_left h' (correction_nonneg hα hα'.le))
  have hp : 0 ≤ 2*(y+x) - (1 - A₀ α) := by linarith [A₀_pos α]
  linarith only [mul_nonneg hp (sub_nonneg.mpr hxy)]

/-- Monotonicity extends the strict sign at the cut to every larger
multiplier. Use the separate fraction estimate for the extra term in Q. -/
theorem Q_pos (hα : 0 < α) (hα' : α < 1) (hp : P₀ ≤ p) : 0 < Q α p := by
  apply (cut_large hα hα').trans_le
  have h₁ := firstTest_mono hα hα' (mem_Ici.mpr half_lt_P₀.le)
    (mem_Ici.mpr (half_lt_P₀.le.trans hp)) hp
  have h₂ := fraction_mono (A₀_pos α) zero_le_one P₀_pos.le hp
  simp only [one_mul] at h₂
  unfold Q
  rw [mul_div_assoc, mul_div_assoc]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))

/-- A nonpositive value of the test places p to the left of ρ.
Indeed, at and to the right of ρ monotonicity preserves the strict
positivity already established at ρ. -/
theorem lt_ρ_of_firstTest (hα : 0 < α) (hα' : α < 1)
    (h : firstTest α p ≤ 0) : p < ρ α := by
  by_contra! hge
  have hhalf := (ρ_gt_half α).le
  exact (firstTest_ρ hα hα').not_ge ((firstTest_mono hα hα' (mem_Ici.mpr hhalf)
    (mem_Ici.mpr (hhalf.trans hge)) hge).trans h)

end Comparison

end RealPowers
