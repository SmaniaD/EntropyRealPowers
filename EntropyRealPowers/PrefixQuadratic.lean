import EntropyRealPowers.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

/-!
# Two scalar estimates for the position of a positive prefix

In the proof of Proposition 15.1 we must compare the gap at the
partner with the logarithmic distance L from the original minimum to
the first meeting. We prove the quadratic estimate by differentiating
a single quotient. The numerator of its derivative is
`−exp L * L² * (4 + L³)`.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Prefix

open Real

variable {α δ p x b Y S L H r : ℝ}

/-- The last inequality of (quadratic). Multiplying out the positive
denominators leads to a quotient which is one at zero. -/
theorem quadratic (hL : 0 ≤ L) :
    1 - (1 + L) * exp (-L) ≤ 2 * L^2 / (4 + 2 * L + L^2) := by
  let F := fun x : ℝ ↦ exp x * (4 + 2*x - x^2) / ((1+x)*(4+2*x+x^2))
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt F
      (-(exp x * x^2 * (4 + x^3)) / ((1+x)*(4+2*x+x^2))^2) x := by
    have hi := hasDerivAt_id' x
    have hr := ((hi.const_mul 2).const_add 4)
    have hn := (Real.hasDerivAt_exp x).fun_mul (hr.sub (hi.pow 2))
    have he := (hi.const_add 1).fun_mul (hr.add (hi.pow 2))
    apply (hn.div he (by dsimp; positivity)).congr_deriv
    dsimp
    ring
  have ha : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      rw [(hd x hx').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  have h := ha self_mem_Ici (show L ∈ Ici 0 from hL) hL
  have h₀ : F 0 = 1 := by norm_num [F]
  rw [h₀] at h
  have he := (div_le_iff₀ (by positivity : 0 < (1+L)*(4+2*L+L^2))).mp h
  rw [exp_neg]
  field_simp
  linarith

/-- We measure x in logarithmic coordinates. The expression on the
right hand side of (needed) is at least x L. -/
theorem needed_linear (hα : 0 < α) (hα' : α < 1) (hd : δ = 1 - α)
    (hx : 0 < x) (hL : 0 < L) (hY : Y = exp (-(α*L))) (hb : 1 ≤ b) :
    x * L ≤ x * (1-Y) / (α * Y) * ((b+Y) / ((1+α)*(1+δ/(1+α)*b))) := by
  have hY₀ : 0 < Y := hY.symm ▸ exp_pos _
  have hY₁ : Y < 1 := by rw [hY, exp_lt_one_iff]; exact neg_neg_of_pos (by positivity)
  have hb' : 0 < b := one_pos.trans_le hb
  have hδ : 0 < δ := by linarith
  have hr : (1+Y)/2 ≤ (b+Y) / ((1+α)*(1+δ/(1+α)*b)) := by
    rw [le_div_iff₀ (by positivity)]
    have he : (1+α)*(1+δ/(1+α)*b) = 1+α+δ*b := by field_simp
    rw [he, hd]
    have hm := mul_nonneg (sub_nonneg.mpr hb)
      (show 0 ≤ (1-Y) + α * (1+Y) by have := sub_pos.mpr hY₁; positivity)
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hr
    (div_nonneg (mul_nonneg hx.le (sub_nonneg.mpr hY₁.le)) (by positivity)))
  have he : sinh (α*L) = (1-Y)*(1+Y)/(2*Y) := by
    rw [sinh_eq, ← hY, show exp (α*L) = Y⁻¹ by rw [hY, exp_neg, inv_inv]]
    field_simp
    ring
  have hh := self_le_sinh_iff.mpr (mul_pos hα hL).le
  rw [he] at hh
  calc
    x * L = x/α * (α*L) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (div_pos hx hα).le).trans_eq (by field_simp)

/-- A direct version of the reciprocal argument. Suppose first that
L ≤ p(2 + δ L). Multiplication by L cancels the term in δ p L².
We use the same bound a second time to estimate 2pL. -/
theorem separated (hL : 0 < L) (hp : 0 < p) (hp' : p < 1) (hH : p ≤ H)
    (hd : 0 < δ) (hd' : δ < 1) (hgap : 0 < 1-δ*H*(1-p))
    (h : 2*p^2 / (1-δ*H*(1-p)) < 2*L^2 / (4+2*L+L^2)) :
    p*(2+δ*L) < L := by
  rw [div_lt_div_iff₀ hgap (by positivity)] at h
  by_contra! hle
  have h₁ := mul_le_mul_of_nonneg_left hle hL.le
  have h₂ := mul_le_mul_of_nonneg_left hle hp.le
  have h₃ := mul_le_mul_of_nonneg_right hd'.le
    (show 0 ≤ p^2 * L * (2+L) by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hH
    (show 0 ≤ L^2 * δ * (1-p) by exact mul_nonneg (by positivity) (sub_nonneg.mpr hp'.le))
  linarith only [h,h₁,h₂,h₃,h₄]

/-- If the derivative of the prefix were at most x, the inverse
derivative at the original minimum would satisfy r < pY. We show
that this would put the multiplier on the wrong side of the previous
strict inequality. -/
theorem multiplier_lower (hL : 0 < L) (hα : 0 < α) (hd : δ = 1-α) (hd' : 0 < δ)
    (hY : Y = exp (-(α*L))) (hp : 0 < p)
    (hr : (1-Y)/(1-δ/(1+α)*Y) < (1+α)*r) (hr' : r < p*Y) :
    L < p*(2+δ*L) := by
  have hY₀ : 0 < Y := hY.symm ▸ exp_pos _
  have hY₁ : Y < 1 := by rw [hY, exp_lt_one_iff]; exact neg_neg_of_pos (by positivity)
  have ha : 0 < 1+α := by positivity
  have hsmall : δ/(1+α) < 1 := (div_lt_one ha).mpr (by linarith)
  have hden : 0 < 1-δ/(1+α)*Y :=
    sub_pos.mpr ((mul_lt_of_lt_one_left hY₀ hsmall).trans hY₁)
  have h₁ := (div_lt_iff₀ hden).mp (hr.trans (mul_lt_mul_of_pos_left hr' ha))
  have hid : (1+α) * (p*Y) * (1-δ/(1+α)*Y) =
      2*α*p*Y + δ*p*Y*(1-Y) := by field_simp; rw [hd]; ring
  rw [hid] at h₁
  -- The inequality exp(αL) ≥ 1+αL is used before we divide by 1−Y.
  have h₂ : α*L*Y ≤ 1-Y := by
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (α*L)) hY₀.le
    rw [← show Y⁻¹ = exp (α*L) by rw [hY, exp_neg,inv_inv], inv_mul_cancel₀ hY₀.ne'] at ht
    linarith
  have h₃ := mul_le_mul_of_nonneg_right hY₁.le
    (mul_nonneg (mul_pos hd' hp).le (sub_nonneg.mpr hY₁.le))
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hY₁.le)
  linarith only [mul_lt_mul_of_pos_right h₁ hL,
    mul_le_mul_of_nonneg_right h₂ hp.le, mul_le_mul_of_nonneg_right h₃ hL.le]

/-- In the tangent at Y toward −b the coefficient of H is negative.
We replace H by the transferred bound and cancel the same positive
denominator from both sides. -/
theorem needed (hα : 0 < α) (hα' : α < 1) (hd : δ = 1-α)
    (hx : 0 < x) (hY : 0 < Y) (hY' : Y < 1) (hb : 1 ≤ b) (hS : x < S)
    (hh : (1-Y)/(1-δ/(1+α)*Y) ≤ H) (hr : H < (1+α)*r)
    (hr' : r ≤ (S-x)/x * (α*Y/(b+Y)+δ/2*(1-H))) :
    x*(1-Y)/(α*Y) * ((b+Y)/((1+α)*(1+δ/(1+α)*b))) < S-x := by
  have hδ : 0 < δ := by linarith
  have hδ' : δ/(1+α) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hden : 0 < 1-δ/(1+α)*Y :=
    sub_pos.mpr ((mul_lt_of_lt_one_left hY hδ').trans hY')
  have hb' : 0 < b := one_pos.trans_le hb
  have ha : 0 < 1+α := by positivity
  have ht := sub_pos.mpr hS
  have hden' : 0 < 1+α-Y*δ := by linarith [mul_lt_of_lt_one_left hδ hY']
  have he : α*Y/(b+Y)+δ/2*(1-(1-Y)/(1-δ/(1+α)*Y)) =
      α*Y*(1+δ/(1+α)*b)/((b+Y)*(1-δ/(1+α)*Y)) := by
    field_simp
    rw [hd]
    ring
  have hi := add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1)
    (by positivity : 0 ≤ δ/2)) (α*Y/(b+Y))
  rw [he] at hi
  have hm := (hh.trans_lt hr).trans_le (mul_le_mul_of_nonneg_left
    (hr'.trans (mul_le_mul_of_nonneg_left hi (div_pos ht hx).le)) ha.le)
  field_simp at hm ⊢
  linarith only [hm]

/-- The gap above S forces a strict lower bound for the multiplier
of the whole branch. At a meeting this will imply x < P_A(1). -/
theorem multiplier_gt {R : ℝ} (hα : 0 < α) (hα' : α < 1) (hd : δ = 1-α)
    (hx : 0 < x) (hx' : x < 1) (hb : 1 ≤ b) (hS : x < S)
    (hp : 0 < p) (hp' : p < 1) (hH : p ≤ H)
    (hgap : 0 < 1-δ*H*(1-p)) (hgap' : 2*p^2/(1-δ*H*(1-p)) ≤ 1-S)
    (hh : (1-x^α)/(1-δ/(1+α)*x^α) ≤ R) (hr : R < (1+α)*r)
    (hr' : r ≤ (S-x)/x * (α*x^α/(b+x^α)+δ/2*(1-R))) :
    p*x^α ≤ r := by
  let L := -log x
  have hL : 0 < L := neg_pos.mpr (log_neg hx hx')
  have hxL : exp (-L) = x := by simp only [L,neg_neg,exp_log hx]
  have hY : x^α = exp (-(α*L)) := by
    unfold L
    rw [Real.rpow_def_of_pos hx,mul_neg,neg_neg,mul_comm]
  have hf := needed hα hα' hd hx (rpow_pos_of_pos hx α) (rpow_lt_one hx.le hx' hα)
    hb hS hh hr hr'
  have hdist := (needed_linear hα hα' hd hx hL hY hb).trans_lt hf
  have hbound := quadratic hL.le
  rw [hxL] at hbound
  have htot := (hgap'.trans_lt (show 1-S < 1-(1+L)*x by linarith only [hdist])).trans_le hbound
  have hδ : 0 < δ := by linarith
  have hu := separated hL hp hp' hH hδ (by linarith) hgap htot
  exact le_of_not_gt fun h ↦ hu.not_ge (multiplier_lower hL hα hd hδ hY hp (hh.trans_lt hr) h).le

end Prefix

end RealPowers
