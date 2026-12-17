import EntropyRealPowers.DisplacementFunctions
import EntropyRealPowers.Tangent

/-!
# The tangent factor in logarithmic coordinates

Let X and Y be the positive roots of the two terminal values of an
ordinary inverse. Write Y/X = exp(2αu). We first express the length
Y−X and the tangent factor in terms of u. These identities are also
valid when the unit is chosen at a point other than the first endpoint.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real

variable {α u v l t x y z : ℝ}

variable {X Y c d r s z : ℝ} {G : ℝ → ℝ}

/-- The conclusions of the tangent estimates with denominators
cleared. The variables r and s are the absolute derivatives with
respect to the logarithm of the terminal point. The two logarithmic
derivatives of these speeds are c and d. The displacement is z. -/
structure LogBounds (α u c d r s z : ℝ) : Prop where
  pos : 0 < A α u - c*B α u
  deriv : r ≤ s*(A α u - c*B α u)^2
  lower : 2*B α u*r ≤ z*(A α u - c*B α u)
  upper_sq : z^2 ≤ (2*B α u)^2*r*s
  coefficient : c*A α u - α^2*B α u ≤ d*(A α u - c*B α u)

theorem LogBounds.upper (h : LogBounds α u c d r s z)
    (hα : 0 < α) (hu : 0 < u) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    z ≤ 2*B α u*sqrt (r*s) := by
  have hb := B_pos hα hu
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (mul_nonneg hr hs)]
  exact h.upper_sq.trans_eq (by ring)

theorem LogBounds.upper_speed (h : LogBounds α u c d r s z)
    (hα : 0 < α) (hu : 0 < u) (hs : 0 ≤ s) :
    z ≤ 2*B α u*(A α u-c*B α u)*s := by
  have hb := B_pos hα hu
  have ht := h.pos
  apply le_of_sq_le_sq _ (by positivity)
  exact h.upper_sq.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.deriv (sq_nonneg _)) hs).trans_eq (by ring))

/-- Coordinates for the two signed arguments X,Y and the coefficient
at the first one. -/
structure LogInterval (α u X Y c : ℝ) (G : ℝ → ℝ) : Prop where
  positive : 0 < α
  length : 0 < u
  left : 0 < X
  ratio : Y = X * exp (α*u)^2
  jet : c = α + 2*α*X*halfN G X

namespace LogInterval

variable (h : LogInterval α u X Y c G)
include h

theorem right : 0 < Y := h.ratio.symm ▸ mul_pos h.left (sq_pos_of_pos (exp_pos _))

theorem span : Y-X = 2*α*X*exp (α*u)*B α u := by
  rw [h.ratio,exp_eq h.positive]
  have he := A_sq h.positive u
  linarith only [congrArg (fun x ↦ X*x) he]

theorem lt : X < Y := by
  rw [← sub_pos,h.span]
  have hα := h.positive
  have hx := h.left
  have hb := B_pos hα h.length
  positivity

theorem factor : tangentFactor G X Y = exp (α*u)*(A α u-c*B α u) := by
  rw [tangentFactor,h.span,h.jet,exp_eq h.positive]
  linarith only [A_sq h.positive u]

theorem coefficient (ht : TangentBounds G X Y) :
    c*A α u - α^2*B α u ≤
      (α+2*α*Y*halfN G Y)*(A α u-c*B α u) := by
  have hk := (div_le_iff₀ ht.pos).mp (ht.halfN_le h.lt)
  rw [h.factor] at hk
  have hp := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) h.positive)
    h.left) (exp_pos (α*u))
  have he : c*A α u - α^2*B α u =
      α*(A α u-c*B α u)+2*α*X*exp (α*u)*halfN G X := by
    rw [exp_eq h.positive,h.jet]
    ring
  rw [he]
  rw [h.ratio] at hk ⊢
  linarith only [mul_le_mul_of_nonneg_left hk hp.le]

theorem derivative_bound (ht : TangentBounds G X Y) :
    α*X*|deriv G X| ≤ α*Y*|deriv G Y| * (A α u-c*B α u)^2 := by
  have hd := (div_le_iff₀ (sq_pos_of_pos ht.pos)).mp ht.deriv_le
  rw [h.factor] at hd
  rw [h.ratio] at hd ⊢
  linarith only [mul_le_mul_of_nonneg_left hd (mul_pos h.positive h.left).le]

theorem lower (ht : TangentBounds G X Y) :
    2*B α u*(α*X*|deriv G X|) ≤ |G Y-G X| * (A α u-c*B α u) := by
  have hd := (div_le_iff₀ ht.pos).mp ht.chord_lower
  rw [abs_of_pos (sub_pos.mpr h.lt),h.span,h.factor] at hd
  apply le_of_mul_le_mul_left _ (exp_pos (α*u))
  linarith only [hd]

theorem upper_sq (ht : TangentBounds G X Y) :
    |G Y-G X|^2 ≤ (2*B α u)^2 * (α*X*|deriv G X|) * (α*Y*|deriv G Y|) := by
  have hr := pow_le_pow_left₀ (abs_nonneg _) ht.chord_upper 2
  rw [mul_pow,sq_abs (Y-X),sq_sqrt (abs_nonneg _),abs_mul,h.span] at hr
  rw [h.ratio] at hr ⊢
  exact hr.trans_eq (by ring)

theorem bounds (ht : TangentBounds G X Y) :
    LogBounds α u c (α + 2*α*Y*halfN G Y) (α*X*|deriv G X|) (α*Y*|deriv G Y|) |G Y-G X| := by
  have hp := ht.pos
  rw [h.factor] at hp
  exact ⟨pos_of_mul_pos_right hp (exp_pos _).le, h.derivative_bound ht, h.lower ht,
    h.upper_sq ht,h.coefficient ht⟩

/-- When the opposite inverse has nonnegative H, the corresponding
coefficient at one has a lower bound. We start the tangent comparison
at the negative argument. -/
theorem opposite_jet (ha : α < 1) (ht : TangentBounds G (-Y) X)
    (hk : -(1-α)/(2*α*Y) ≤ halfN G (-Y)) :
    α*((1+α)*Y-(1-α)*X)/((1+α)*Y+(1-α)*X) ≤ c := by
  have hx := h.left
  have hy := h.right
  have hα := h.positive
  have hδ := sub_pos.mpr ha
  have ht' := ht.halfN_le ((neg_neg_of_pos hy).trans hx)
  have hd := ht.pos
  rw [tangentFactor,sub_neg_eq_add] at ht' hd
  have hlow : -(1-α)/(2*α*Y+(1-α)*(X+Y)) ≤ halfN G X := by
    apply le_trans _ ht'
    rw [div_le_div_iff₀ (by positivity) hd]
    rw [div_le_iff₀ (by positivity)] at hk
    linarith only [hk]
  rw [h.jet]
  have hr := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2*α*X)
  apply le_trans _ (add_le_add_right hr α)
  have he : (1+α)*Y+(1-α)*X = 2*α*Y+(1-α)*(X+Y) := by ring
  rw [he]
  apply le_of_eq
  field_simp
  ring

theorem opposite_ratio :
    α*((1+α)*Y-(1-α)*X)/((1+α)*Y+(1-α)*X) =
      α^2*W α u / (A α u + α^2*B α u) := by
  have hα := h.positive
  have hx := h.left
  have h₀ := A_pos α u
  have h₁ := B_pos hα h.length
  have he : X*exp (α*u)*exp (-(α*u)) = X := by
    rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]
  have hd : (1+α)*Y+(1-α)*X =
      2*X*exp (α*u)*(A α u + α^2*B α u) := by
    conv_lhs => rw [h.ratio]; rhs; rw [← he]
    rw [exp_eq hα,exp_neg_eq hα]
    ring
  have hn : (1+α)*Y-(1-α)*X = 2*α*X*exp (α*u)*W α u := by
    conv_lhs => rw [h.ratio]; rhs; rw [← he]
    rw [exp_eq hα,exp_neg_eq hα,W]
    ring
  rw [hn,hd]
  field_simp

theorem opposite (ha : α < 1) (ht : TangentBounds G (-Y) X)
    (hk : -(1-α)/(2*α*Y) ≤ halfN G (-Y)) :
    α^2*W α u / (A α u + α^2*B α u) ≤ c ∧
    A α u-c*B α u ≤ 1/(A α u + α^2*B α u) := by
  have hc := h.opposite_jet ha ht hk
  rw [h.opposite_ratio] at hc
  refine ⟨hc,?_⟩
  have hb := B_pos h.positive h.length
  have hp := A_pos α u
  rw [div_le_iff₀ (by positivity), W] at hc
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc hb.le,A_sq h.positive u]

end LogInterval

end Displacement

end RealPowers
