import EntropyRealPowers.Basic
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Implicit

/-!
# A scalar analytic implicit function

We shall solve equations of the form `F (c,x) = t` for `x`. We apply
the analytic inverse function theorem to the map `(c,x) ↦ (c,F (c,x))`.
Keeping the right hand side `t` variable will allow us to solve two
different equations at once in the proof of local finiteness.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Neutral

variable {F G : ℝ × ℝ → ℝ} {a c x : ℝ} {z : ℝ × ℝ}

/-- Partial derivative in the second variable. -/
def dx (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := deriv (fun t ↦ F (z.1, t)) z.2

theorem dx_eq (h : AnalyticAt ℝ F z) : dx F z = fderiv ℝ F z (0, 1) := by
  have hd := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  exact (h.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt z.2 hd).deriv

theorem dx_analytic (h : AnalyticAt ℝ F z) : AnalyticAt ℝ (dx F) z := by
  let e := ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)
  refine ((e.analyticAt _).comp h.fderiv).congr ?_
  filter_upwards [h.eventually_analyticAt] with t ht
  exact (dx_eq ht).symm

theorem dx_hasDerivAt (h : AnalyticAt ℝ F (c,x)) :
    HasDerivAt (fun t ↦ F (c,t)) (dx F (c,x)) x := by
  rw [dx_eq h]
  exact h.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x c).prodMk (hasDerivAt_id' x))

/-- The differential is triangular. Its kernel is zero as soon as the
derivative in the second variable is nonzero. -/
theorem triangular_isomorphism (h : AnalyticAt ℝ F z) (hd : dx F z ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasStrictFDerivAt (fun w ↦ (w.1, F w)) (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z := by
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ F z)
  have hk : L.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨u,v⟩ he
    change (u, fderiv ℝ F z (u, v)) = (0, 0) at he
    obtain ⟨rfl, he'⟩ := Prod.mk.inj he
    rw [show ((0,v) : ℝ × ℝ) = v • ((0,1) : ℝ × ℝ) by simp, map_smul,
      ← dx_eq h, smul_eq_mul] at he'
    rw [(mul_eq_zero.mp he').resolve_right hd]
    rfl
  have hr : L.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, hasStrictFDerivAt_fst.prodMk h.hasStrictFDerivAt⟩

/-- Invert the second coordinate, keeping the first fixed. The two local
inverse identities are stated on neighborhoods of their natural arguments. -/
theorem vertical_inverse (h : AnalyticAt ℝ F (c,x)) (hd : dx F (c,x) ≠ 0) :
    ∃ r : ℝ × ℝ → ℝ, AnalyticAt ℝ r (c, F (c,x)) ∧ r (c, F (c,x)) = x ∧
      (∀ᶠ w in 𝓝 (c, F (c,x)), F (w.1, r w) = w.2) ∧
      (∀ᶠ z in 𝓝 (c,x), r (z.1, F z) = z.2) := by
  let H : ℝ × ℝ → ℝ × ℝ := fun v ↦ (v.1, F v)
  obtain ⟨e, he⟩ := triangular_isomorphism h hd
  let V := he.toOpenPartialHomeomorph H
  have hmem : (c,x) ∈ V.source := he.mem_toOpenPartialHomeomorph_source
  have hinv : V.symm (H (c,x)) = (c,x) := V.left_inv hmem
  have ha : AnalyticAt ℝ V.symm (H (c,x)) := by
    apply V.analyticAt_symm (i := e) (V.map_source hmem)
    · rw [V.left_inv hmem]
      exact analyticAt_fst.prod h
    · rw [V.left_inv hmem]
      exact he.hasFDerivAt.fderiv
  refine ⟨fun w ↦ (V.symm w).2, analyticAt_snd.comp ha, congrArg Prod.snd hinv, ?_, ?_⟩
  · have hright : ∀ᶠ w in 𝓝 (H (c,x)), H (V.symm w) = w := he.eventually_right_inverse
    filter_upwards [hright] with w hw
    have he₁ := congrArg Prod.fst hw
    change (V.symm w).1 = w.1 at he₁
    rw [← he₁]
    exact congrArg Prod.snd hw
  · have hleft : ∀ᶠ v in 𝓝 (c,x), V.symm (H v) = v := he.eventually_left_inverse
    filter_upwards [hleft] with v hv
    exact congrArg Prod.snd hv

/-- Lemma 3.2. Near the given zero the equation is equivalent to a
single analytic graph. The second implication supplies local uniqueness. -/
theorem analytic_implicit (h : AnalyticAt ℝ F (c,x)) (he : F (c,x) = 0)
    (hd : dx F (c,x) ≠ 0) :
    ∃ r : ℝ → ℝ, AnalyticAt ℝ r c ∧ r c = x ∧
      (∀ᶠ u in 𝓝 c, F (u, r u) = 0) ∧
      (∀ᶠ z in 𝓝 (c,x), F z = 0 → z.2 = r z.1) := by
  obtain ⟨R, hR, hRx, hr, hl⟩ := vertical_inverse h hd
  rw [he] at hR hRx hr
  have ha : AnalyticAt ℝ (fun u : ℝ ↦ (u, (0 : ℝ))) c := analyticAt_id.prod analyticAt_const
  refine ⟨fun u ↦ R (u,0), hR.comp_of_eq ha rfl, hRx, ha.continuousAt.eventually hr, ?_⟩
  filter_upwards [hl] with z hz hz'
  rwa [hz', eq_comm] at hz

end Neutral

end RealPowers
