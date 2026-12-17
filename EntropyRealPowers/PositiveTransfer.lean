import EntropyRealPowers.Jet
import EntropyRealPowers.LastHyperbolic

/-!
# Moving the terminal point below one

We prove the transfer estimates of Lemma 14.1. The tangent inequality
for the signed inverse gives a rational lower bound for H. To estimate
the remaining gap we multiply it by an exponential and show that the
product decreases. This gives the cubic correction in the exponent
without dividing by the gap, which may change sign.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Positive

open Real

variable {α x y z L : ℝ}

/-- The lower bound obtained by transferring a nonnegative value at
one to a smaller terminal value `x`. -/
def h (α x : ℝ) := (1 - x^α) / (1 - (1-α)/(1+α) * x^α)

/-- The fraction left after dividing the lower bound by `(1+α)/2`
and subtracting from one. Its argument is the root `z = x^α`. -/
def gap (α z : ℝ) := ((1+α)*z - (1-α)) / ((1+α) - (1-α)*z)

theorem denom_pos (hα : 0 < α) (hα' : α < 1) (hz : z ≤ 1) :
    0 < (1+α) - (1-α)*z := by
  linarith only [hα, mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hα'.le)]

theorem denom_pos' (hα : 0 < α) (hα' : α < 1) (hz : z ≤ 1) :
    0 < 1 - (1-α)/(1+α) * z := by
  rw [sub_pos, div_mul_eq_mul_div, div_lt_one (by positivity)]
  exact sub_pos.mp (denom_pos hα hα' hz)

theorem h_eq (hα : 0 < α) (hα' : α < 1) (hy : x^α ≤ 1) :
    h α x = (1+α) * (1 - x^α) / ((1+α) - (1-α)*x^α) := by
  have h₁ := denom_pos hα hα' hy
  have h₂ := denom_pos' hα hα' hy
  rw [h, div_eq_div_iff h₂.ne' h₁.ne']
  field_simp

theorem h_gap (hα : 0 < α) (hα' : α < 1) (hx : 0 < x) (hx' : x ≤ 1) :
    1 - h α x / ((1+α)/2) = gap α (x^α) := by
  have hz := Real.rpow_le_one hx.le hx' hα.le
  have hd := denom_pos hα hα' hz
  rw [h_eq hα hα' hz, gap, eq_div_iff hd.ne', sub_mul, one_mul, div_mul_eq_mul_div,
    div_mul_cancel₀ _ hd.ne']
  field_simp
  ring

theorem h_decreases (hα : 0 < α) (hα' : α < 1)
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    h α y < h α x := by
  have hx' := rpow_le_one hx.le (hxy.le.trans hy) hα.le
  have hy' := rpow_le_one (hx.trans hxy).le hy hα.le
  have hlt := rpow_lt_rpow hx.le hxy hα
  rw [h_eq hα hα' hy', h_eq hα hα' hx',
    div_lt_div_iff₀ (denom_pos hα hα' hy') (denom_pos hα hα' hx')]
  linarith only [mul_pos (mul_pos hα (show 0 < 1+α by positivity)) (sub_pos.mpr hlt)]

/-- The rational expression from the tangent estimate is exactly h. -/
theorem tangent_identity (hα : 0 < α) (hα' : α < 1) (hz : z ≤ 1) :
    1 - z / (1 + ((1-α)/(2*α))*(1-z)) =
      (1 - z) / (1 - (1-α)/(1+α) * z) := by
  have hd := denom_pos' hα hα' hz
  have hδ := sub_pos.mpr hα'
  have hu := sub_nonneg.mpr hz
  rw [eq_div_iff hd.ne']
  field_simp
  ring

/-- The hyperbolic sine bound in the form needed for the two
exponential differences. -/
theorem product_exp_lower {u : ℝ} (hu : 0 ≤ u) :
    u^2 ≤ (exp u - 1) * (1 - exp (-u)) := by
  have hhalf : 0 ≤ u/2 := by positivity
  have h := pow_le_pow_left₀ hhalf (self_le_sinh_iff.mpr hhalf) 2
  have h₁ : exp (u/2) ^ 2 = exp u := by rw [sq, ← exp_add, add_halves]
  have h₂ : exp (-(u/2)) ^ 2 = exp (-u) := by
    rw [sq, ← exp_add, ← neg_add, add_halves]
  have h₃ : exp (u/2) * exp (-(u/2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h₄ : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [sinh_eq] at h
  linarith only [h, h₁, h₂, h₃, h₄]

/-- A derivative formula for the rational factor. -/
theorem gap_deriv {u v : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f v u)
    (hden : 0 < (1+α) - (1-α)*f u) :
    HasDerivAt (fun t ↦ gap α (f t)) (4*α*v / ((1+α) - (1-α)*f u)^2) u := by
  apply (((hf.const_mul (1+α)).sub_const (1-α)).fun_div
    ((hf.const_mul (1-α)).const_sub (1+α)) hden.ne').congr_deriv
  ring

/-- After clearing a positive square, the derivative is nonpositive.
This step works also after the numerator of the gap changes sign. -/
theorem gap_sign (hα : 0 < α) (hα' : α < 1) (hL : 0 ≤ L) :
    let z := exp (-(α*L))
    (-4)*α^2*z + ((1+α)*z - (1-α))*((1+α) - (1-α)*z)*(1 + (1-α^2)*L^2/4) ≤ 0 := by
  let z := exp (-(α*L))
  have h : (α*L)^2 * z ≤ (1-z)^2 := by
    have h₁ := mul_le_mul_of_nonneg_right (product_exp_lower (mul_nonneg hα.le hL))
      (exp_pos (-(α*L))).le
    rw [mul_right_comm, sub_mul, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h₁
    simpa only [sq, z] using h₁
  have ha : 0 ≤ 1-α^2 := sub_nonneg.mpr (pow_le_one₀ hα.le hα'.le)
  have h₁ := mul_le_mul_of_nonneg_left h ha
  have h₂ := sq_nonneg ((1-α^2)*L*(1-z)/2)
  dsimp only
  change -4*α^2*z + ((1+α)*z - (1-α))*((1+α) - (1-α)*z)*(1 + (1-α^2)*L^2/4) ≤ 0
  linarith only [h₁, h₂]

/-- The exponential factor makes the gap decrease. Its value at zero
is one, which yields the cubic improvement over the linear estimate. -/
theorem gap_bound (hα : 0 < α) (hα' : α < 1) (hL : 0 ≤ L) :
    gap α (exp (-(α*L))) ≤ exp (-L) * exp (-((1-α^2)*L^3/12)) := by
  let z := fun t : ℝ ↦ exp (-(α*t))
  let E := fun t : ℝ ↦ t + (1-α^2)*t^3/12
  let f := fun t : ℝ ↦ gap α (z t) * exp (E t)
  have hder (t : ℝ) (ht : 0 ≤ t) : ∃ d ≤ 0, HasDerivAt f d t := by
    have hz : z t ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα.le ht))
    have hden := denom_pos hα hα' hz
    have h₁ : HasDerivAt z (z t * (-α)) t := by
      simpa [z] using (((hasDerivAt_id' t).const_mul α).neg.exp)
    have h₂ : HasDerivAt E (1 + (1-α^2)*t^2/4) t := by
      apply ((hasDerivAt_id' t).add (((hasDerivAt_pow 3 t).const_mul (1-α^2)).div_const 12)).congr_deriv
      norm_num
      ring
    refine ⟨_, ?_, (gap_deriv h₁ hden).fun_mul h₂.exp⟩
    have hsgn := gap_sign hα hα' ht
    change -4*α^2*z t + ((1+α)*z t - (1-α))*((1+α) - (1-α)*z t)*(1+(1-α^2)*t^2/4) ≤ 0 at hsgn
    rw [gap]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hden)
    rw [zero_mul, add_mul, mul_right_comm, div_mul_cancel₀ _ (sq_pos_of_pos hden).ne',
      mul_right_comm (_ / _) (_ * _), sq, ← mul_assoc (_ / _), div_mul_cancel₀ _ hden.ne']
    linarith only [mul_nonpos_of_nonpos_of_nonneg hsgn (exp_pos (E t)).le]
  have hbase : f 0 = 1 := by
    simp only [f, z, E, gap, mul_zero, neg_zero, exp_zero, mul_one, zero_pow (by decide : 3 ≠ 0),
      zero_div, add_zero]
    exact div_self (by linarith)
  have hmono : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact fun t ht ↦ (hder t ht).choose_spec.2.continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hder t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, he⟩ := hder t (interior_subset ht)
      rwa [he.deriv]
  have hend := hmono self_mem_Ici hL hL
  rw [hbase] at hend
  rw [← exp_add, ← neg_add, exp_neg (L + _), ← one_div, le_div_iff₀ (exp_pos _)]
  exact hend

/-- The strengthened estimate of Lemma 14.1 in logarithmic length. -/
theorem transfer_exp (hα : 0 < α) (hα' : α < 1) (hx : 0 < x) (hlt : x < 1) :
    1 - h α x / ((1+α)/2) ≤ x * exp (-((1-α^2)*(-log x)^3/12)) := by
  have hb := gap_bound hα hα' (neg_nonneg.mpr (log_nonpos hx.le hlt.le))
  rw [neg_neg, exp_log hx, mul_neg, neg_neg, mul_comm α (log x), ← rpow_def_of_pos hx] at hb
  rw [h_gap hα hα' hx hlt.le]
  exact hb

end Positive

namespace Model

variable {D : Model} {W : Word} {x : ℝ}

/-- First assertion of Lemma 14.1. We use the tangent based at the
smaller signed argument and the bound on the half nonlinearity at one. -/
theorem Domain.transfer_lower (hx : D.Domain W x) (h1 : D.Domain W 1)
    (hw : W ≠ []) (hlt : x < 1) (hh : 0 ≤ D.Hval W 1) :
    (1 - x^D.α) / (1 - (D.δ/(1+D.α)) * x^D.α) ≤ D.Hval W x := by
  have hz := Real.rpow_pos_of_pos (hx.pos hw) D.α
  have hz' := Real.rpow_lt_one (hx.pos hw).le hlt D.α_pos
  have ht := (hx.signed hw).tangent (h1.signed_one hw)
  have hk : halfN (D.G W) 1 ≤ D.σ := by
    rw [h1.k_at_one hw]
    exact mul_le_of_le_one_right D.σ_pos.le (sub_le_self _ hh)
  have hhalf := (ht.halfN_le hz').trans hk
  rw [div_le_iff₀ ht.pos, tangentFactor] at hhalf
  have hp := D.σ_pos
  have ht' := sub_pos.mpr hz'
  have hbound : halfN (D.G W) (x^D.α) ≤ D.σ / (1 + D.σ*(1-x^D.α)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hhalf]
  rw [hx.H_jet hw, show D.δ = 1-D.α from rfl, ← Positive.tangent_identity D.α_pos D.α_lt hz'.le]
  refine sub_le_sub_left (le_trans
    (mul_le_mul_of_nonneg_left hbound (mul_pos D.γ_pos hz).le) ?_) 1
  change D.σ⁻¹ * x^D.α * (D.σ / (1 + D.σ*(1-x^D.α))) ≤ x^D.α / (1 + D.σ*(1-x^D.α))
  exact le_of_eq (by field_simp)

/-- Dropping the exponential correction gives the linear part of the
transfer estimate. -/
theorem transfer_linear (D : Model) (hx : 0 < x) (hlt : x < 1) :
    (1 + D.α)/2 * (1-x) ≤ (1 - x^D.α) / (1 - (D.δ/(1+D.α)) * x^D.α) := by
  have h := Positive.transfer_exp D.α_pos D.α_lt hx hlt
  have hlog := neg_nonneg.mpr (Real.log_nonpos hx.le hlt.le)
  have hδ := sub_nonneg.mpr (pow_le_one₀ D.α_pos.le D.α_lt.le (n := 2))
  have hexp : Real.exp (-((1-D.α^2)*(-Real.log x)^3/12)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hle : 1 - x ≤ Positive.h D.α x / ((1+D.α)/2) := by
    linarith only [h.trans (mul_le_of_le_one_right hx.le hexp)]
  have hp := D.α_pos
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < (1+D.α)/2)).mp hle

end Model

end RealPowers
