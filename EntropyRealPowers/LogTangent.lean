import EntropyRealPowers.Jet
import EntropyRealPowers.LogCoordinates

/-!
# Tangent estimates for ordinary inverse words

These are the assertions of Lemma 16.1. We allow an arbitrary lower
endpoint x. In the article the unit is changed to make x equal to one.
The logarithmic speed at z is z times the absolute inverse derivative
there. Thus the change of unit cancels from all three estimates.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real

variable {α u v l t x y z : ℝ}

variable {D : Model} {V : Word}

theorem coefficient_eq (hx : D.Domain V x) (hw : V ≠ []) :
    1-D.δ*D.Hval V x = D.α + 2*D.α*x^D.α * halfN (D.G V) (x^D.α) := by
  have hp := Real.rpow_pos_of_pos (hx.pos hw) D.α
  have ha := D.α_pos
  rw [hx.k_jet hw,Model.σ]
  field_simp
  rw [show D.δ = 1-D.α from rfl]
  ring

theorem speed_eq (hx : D.Domain V x) (hw : V ≠ []) :
    x * |D.Pval V x| = D.α*x^D.α * |deriv (D.G V) (x^D.α)| := by
  have hp := hx.pos hw
  have ha := D.α_pos
  rw [hx.P_jet hw,abs_mul,abs_of_pos (by positivity : 0 < D.α*x^D.α/x)]
  field_simp

theorem log_interval (hx : D.Domain V x) (hw : V ≠ []) (hu : 0 < u)
    (hy : y = x*exp (2*u)) :
    LogInterval D.α u (x^D.α) (y^D.α) (1-D.δ*D.Hval V x) (D.G V) := by
  have hp := hx.pos hw
  refine ⟨D.α_pos,hu,rpow_pos_of_pos hp _,?_,coefficient_eq hx hw⟩
  rw [hy,Real.mul_rpow hp.le (exp_pos _).le,Real.rpow_def_of_pos (exp_pos _),
    log_exp,pow_two,← exp_add]
  congr 2
  ring

/-- The derivative, the two bounds for the chord, and the change of
the logarithmic derivative on a branch. -/
theorem two_tangents (hx : D.Domain V x) (hy : D.Domain V y) (hw : V ≠ [])
    (hu : 0 < u) (he : y = x*exp (2*u)) :
    LogBounds D.α u (1-D.δ*D.Hval V x) (1-D.δ*D.Hval V y)
      (x*|D.Pval V x|) (y*|D.Pval V y|) |D.g V y-D.g V x| := by
  have ht := (hx.signed hw).tangent (hy.signed hw)
  have h := (log_interval hx hw hu he).bounds ht
  rwa [D.G_root hw,D.G_root hw,← speed_eq hx hw,← speed_eq hy hw,
    ← coefficient_eq hy hw] at h

/-- The opposite branch at the upper endpoint supplies a bound on the
tangent of the increasing inverse, even when its initial point is negative. -/
theorem opposite_tangent (hx : D.Domain V x) (hy : D.Domain (flipLast V) y) (hw : V ≠ [])
    (hu : 0 < u) (he : y = x*exp (2*u)) (hh : 0 ≤ D.Hval (flipLast V) y) :
    D.α^2 * W D.α u / (A D.α u + D.α^2 * B D.α u) ≤ 1-D.δ*D.Hval V x ∧
    A D.α u - (1-D.δ*D.Hval V x)*B D.α u ≤ 1/(A D.α u + D.α^2 * B D.α u) := by
  have hi := log_interval hx hw hu he
  have hp := hy.pos (flipLast_ne_nil.mpr hw)
  have ht := (D.signedDomain_neg_root hw hp).mpr hy
  apply hi.opposite D.α_lt (ht.tangent (hx.signed hw))
  have hα := D.α_pos
  have hδ := D.δ_pos
  rw [hy.H_jet_neg hw,Model.γ,Model.σ,inv_div] at hh
  rw [← show D.δ = 1-D.α from rfl]
  field_simp at hh ⊢
  linarith only [hh]

/-- Writing the opposite argument as −Y replaces the tangent of a
hyperbolic angle by a quotient of exponential functions. -/
theorem ratio_opposite (hα : 0 < α) (u : ℝ) :
    α*(exp (α*u)^2 - 1)*A α u = α^2*B α u*(exp (α*u)^2+1) := by
  have h₁ : exp (α*u)^2-1 = 2*α*B α u*exp (α*u) := by
    rw [exp_eq hα]
    linarith only [A_sq hα u]
  have h₂ : exp (α*u)^2+1 = 2*A α u*exp (α*u) := by
    rw [exp_eq hα]
    linarith only [A_sq hα u]
  rw [h₁,h₂]
  ring

/-- Chord on a decreasing branch from one toward the opposite sign.
The upper bound z on the image is allowed to differ from y. In the
chain argument the two numbers are equal to the last minimum. -/
theorem opposite_chord (hx : D.Domain V 1) (hw : V ≠ []) (hn : D.Pval V 1 < 0)
    (hu : 0 < u) (hy : y = exp (2*u))
    (hd : D.SignedDomain V (-(y^D.α))) (hz : D.G V (-(y^D.α)) ≤ z) :
    2 * |D.Pval V 1| * A D.α u ≤ (z-D.g V 1) *
      ((1-D.δ*D.Hval V 1)*A D.α u - D.α^2 * B D.α u) := by
  have hi := log_interval hx hw hu (y := y) (by rwa [one_mul])
  have hα := D.α_pos
  have h₁ := hx.signed_one hw
  have ht := h₁.tangent hd
  have hneg : -(y^D.α) < 1 := (neg_neg_of_pos hi.right).trans zero_lt_one
  have hg := D.G_strictAnti (hx.orientation_neg.mp hn) hd h₁ hneg
  have he := ht.chord_lower
  rw [abs_of_pos (sub_pos.mpr hg),abs_of_neg (sub_neg.mpr hneg),div_le_iff₀ ht.pos,
    D.G_one hw] at he
  have hb := he.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hz _) ht.pos.le)
  have heq := ratio_opposite hα u
  have hratio := hi.ratio
  rw [one_rpow,one_mul] at hratio
  rw [← hratio] at heq
  have hc := hi.jet
  rw [one_rpow,mul_one] at hc
  have hp := hi.right
  have hm := mul_le_mul_of_nonneg_left hb (by have := A_pos D.α u; positivity :
      0 ≤ 2 * D.α * A D.α u)
  rw [tangentFactor] at hm
  rw [hx.P_at_one hw,abs_mul,abs_of_pos hα,hc]
  apply le_of_mul_le_mul_right _ (show 0 < y^D.α+1 from add_pos hp zero_lt_one)
  linarith only [hm, congrArg (fun r ↦ (z-D.g V 1)*r) heq]

end Displacement

end RealPowers
