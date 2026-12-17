import EntropyRealPowers.Signed
import EntropyRealPowers.Tangent

/-!
# Spatial and inverse derivatives

We first differentiate with respect to the starting point, then compose
with the inverse to vary the endpoint. In particular the derivative of P
with respect to the starting point, divided by no additional factor,
becomes the nonlinearity of the inverse. We keep the two calculations
separate so that the distinction between their variables is explicit.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

theorem schwarzian_congr {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    schwarzian f x = schwarzian g x := by
  rw [schwarzian, schwarzian, h.deriv_eq, h.deriv.deriv_eq, h.deriv.deriv.deriv_eq]

theorem schwarzian_affine {f : ℝ → ℝ} {a : ℝ} (he : ∀ u, deriv f u = a) (x : ℝ) :
    schwarzian f x = 0 := by
  have h : deriv f = fun _ ↦ a := funext he
  simp [schwarzian, h, deriv_const']

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

theorem regular_original (h : Regular D.f x n) :
    Regular (T D.ℓ D.c) (D.r*x) n := by
  intro i hi
  rw [← D.mul_iterate, ← D.deriv_f]
  exact h i hi

theorem P_hasDerivAt (h : Regular D.f x n) :
    HasDerivAt (fun u ↦ P D.f u n) (-D.δ * curv D.f x n) x := by
  have hd := RealPowers.P_hasDerivAt D.order (regular_original h)
  simp only [D.P_eq]
  apply (hd.comp_of_eq x ((hasDerivAt_id' x).const_mul D.r) rfl).congr_deriv
  rw [D.curv_eq, δ]
  ring

/-- Locally the forward iterate followed backwards along this branch
is the identity. -/
theorem Domain.local_inverse (h : D.Domain W y) :
    D.f^[W.length] ∘ D.g W =ᶠ[𝓝 y] id := h.eventually.mono fun _ hw ↦ hw.iterate

/-- Differentiate the local identity fⁿ(g(y)) = y. The derivative
of fⁿ at g(y) is nonzero by regularity. Cancelling it identifies the
derivative of g with the reciprocal P. -/
theorem Domain.hasDerivAt (h : D.Domain W y) : HasDerivAt (D.g W) (D.Pval W y) y := by
  have hg := h.analytic.differentiableAt.hasDerivAt
  have hf := (D.diff.iterate W.length (D.g W y)).hasDerivAt
  have he := (hf.comp y hg).unique ((hasDerivAt_id y).congr_of_eventuallyEq h.local_inverse)
  apply hg.congr_deriv
  apply mul_left_cancel₀ (h.regular.deriv_ne D.diff)
  exact he.trans (h.regular.mul_P D.diff).symm

theorem Domain.deriv_g (h : D.Domain W y) : deriv (D.g W) y = D.Pval W y :=
  h.hasDerivAt.deriv

theorem Domain.deriv_ne (h : D.Domain W y) : deriv (D.g W) y ≠ 0 := h.deriv_g ▸ h.P_ne

/-- Equation (5.6) for the derivative of the inverse multiplier in the terminal value. -/
theorem Domain.Pval_hasDerivAt (h : D.Domain W y) :
    HasDerivAt (D.Pval W) (-D.δ * D.Kval W y * D.Pval W y) y :=
  (P_hasDerivAt h.regular).comp y h.hasDerivAt

theorem Domain.second (h : D.Domain W y) :
    deriv (deriv (D.g W)) y = -D.δ * D.Kval W y * D.Pval W y := by
  have hloc : deriv (D.g W) =ᶠ[𝓝 y] D.Pval W := h.eventually.mono fun _ hw ↦ hw.deriv_g
  rw [hloc.deriv_eq, h.Pval_hasDerivAt.deriv]

/-- Dividing the second derivative by the first cancels P.
Thus K controls the variation of the absolute derivative in either
orientation. -/
theorem Domain.N_eq (h : D.Domain W y) : nonlinearity (D.g W) y = -D.δ * D.Kval W y := by
  rw [nonlinearity, h.second, h.deriv_g, mul_div_cancel_right₀ _ h.P_ne]

/-- Lean's real logarithm at a nonzero input equals the logarithm
of its absolute value. This derivative therefore applies to decreasing
branches as well. -/
theorem Domain.log_deriv (h : D.Domain W y) :
    deriv (fun v ↦ Real.log (deriv (D.g W) v)) y = -D.δ * D.Kval W y :=
  (h.analytic.deriv.differentiableAt.hasDerivAt.log h.deriv_ne).deriv.trans h.N_eq

/-- Conjugating by multiplication by the unit leaves the sign of the
Schwarzian unchanged. We use the derivative formula to transfer it. -/
theorem regular_schwarzian (h : Regular D.f x n) (hn : 0 < n) :
    ContDiffAt ℝ 3 (D.f^[n]) x ∧ schwarzian (D.f^[n]) x < 0 := by
  let R := fun z : ℝ ↦ D.r*z
  have hd : ∀ z, deriv R z = D.r := fun z ↦ by
    simpa only [R, mul_one] using ((hasDerivAt_id' z).const_mul D.r).deriv
  have hr : ContDiff ℝ 3 R := contDiff_const.mul contDiff_id
  obtain ⟨hf,hne,hs⟩ := (regular_original h).T_schwarzian D.order hn
  have hdiff : ContDiffAt ℝ 3 (D.f^[n]) x := by
    have he : D.f^[n] = fun z ↦ (T D.ℓ D.c)^[n] (D.r*z) / D.r :=
      funext fun u ↦ D.iterate_eq u n
    rw [he]
    exact (hf.comp x hr.contDiffAt).div_const _
  refine ⟨hdiff,?_⟩
  have he : R ∘ D.f^[n] = (T D.ℓ D.c)^[n] ∘ R := funext fun z ↦ D.mul_iterate z n
  have hr' : ∀ z, deriv R z ≠ 0 := fun z ↦ (hd z).symm ▸ D.unit_ne
  have hx := schwarzian_comp hdiff (hr.contDiffAt (x := D.f^[n] x)) (h.deriv_ne D.diff) (hr' _)
  rw [he, schwarzian_comp hr.contDiffAt hf (hr' x) hne, schwarzian_affine hd,
    schwarzian_affine hd, zero_mul, zero_add, add_zero, hd] at hx
  exact hx ▸ mul_neg_of_neg_of_pos hs (sq_pos_of_ne_zero D.unit_ne)

/-- The iterate composed with its inverse is locally the identity.
Its Schwarzian vanishes. In the composition formula the negative
Schwarzian of the iterate is multiplied by the square of a nonzero
derivative. The remaining term must be positive. -/
theorem Domain.schwarzian_pos (h : D.Domain W y) (hw : W ≠ []) :
    0 < schwarzian (D.g W) y := by
  obtain ⟨hf, hs⟩ := regular_schwarzian h.regular ((word_ne_iff _).mp hw)
  have he := schwarzian_congr h.local_inverse
  rw [schwarzian_comp h.analytic.contDiffAt hf h.deriv_ne (h.regular.deriv_ne D.diff),
    schwarzian_affine (fun x ↦ deriv_id x)] at he
  have hn := mul_neg_of_neg_of_pos hs (sq_pos_of_ne_zero h.deriv_ne)
  linarith

/-- The variation of K has a definite sign even before the sign of K
itself is known. -/
theorem Domain.Kval_hasDerivAt (h : D.Domain W y) :
    HasDerivAt (D.Kval W)
      (-(schwarzian (D.g W) y + nonlinearity (D.g W) y ^ 2 / 2) / D.δ) y := by
  have hN := nonlinearity_hasDerivAt h.analytic.contDiffAt h.deriv_ne
  apply ((hN.neg).div_const D.δ).congr_of_eventuallyEq
  filter_upwards [h.eventually] with u hu
  rw [Pi.neg_apply, hu.N_eq, neg_mul, neg_neg, mul_div_cancel_left₀ _ D.δ_pos.ne']

theorem Domain.Kval_deriv_neg (h : D.Domain W y) (hw : W ≠ []) :
    deriv (D.Kval W) y < 0 := by
  rw [h.Kval_hasDerivAt.deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (add_pos_of_pos_of_nonneg
    (h.schwarzian_pos hw) (by positivity))) D.δ_pos

/-- Pass from the pointwise derivative bound to a comparison between
two terminal values. The interval property ensures the inverse is regular
at every intervening point. -/
theorem Domain.Kval_strictAnti (hu : D.Domain W u) (hv : D.Domain W v)
    (hw : W ≠ []) (hlt : u < v) : D.Kval W v < D.Kval W u := by
  have hd : ∀ z ∈ Icc u v, D.Domain W z :=
    fun z hz ↦ hu.interval hv (by rwa [uIcc_of_le hlt.le])
  apply strictAntiOn_of_deriv_neg (convex_Icc u v)
    (fun _ hz ↦ (hd _ hz).Kval_hasDerivAt.continuousAt.continuousWithinAt)
    (fun _ hz ↦ (hd _ (interior_subset hz)).Kval_deriv_neg hw)
    (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt

theorem Domain.tangent (hu : D.Domain W u) (hv : D.Domain W v) :
    TangentBounds (D.g W) u v := by
  apply tangent_bounds
  intro z hz
  have h := hu.interval hv hz
  refine ⟨h.analytic.contDiffAt, h.deriv_ne, ?_⟩
  by_cases hw : W = []
  · subst W
    change 0 ≤ schwarzian id z
    rw [schwarzian_affine (fun x ↦ deriv_id x)]
  · exact (h.schwarzian_pos hw).le

theorem deriv_seed (D : Model) (W : Word) (u : ℝ) :
    deriv (D.seed W) u = signed (lastSign W) D.rootFactor := by
  have h := (hasDerivAt_id' u).const_mul D.rootFactor
  unfold seed
  cases lastSign W
  · simpa only [mul_one] using! (h.const_add D.a).deriv
  · simpa only [mul_one] using! (h.neg.const_add D.a).deriv

theorem deriv_seed_ne (D : Model) (W : Word) (u : ℝ) : deriv (D.seed W) u ≠ 0 := by
  rw [D.deriv_seed]
  exact signed_ne _ D.rootFactor_pos

theorem seed_N (D : Model) (W : Word) (u : ℝ) : nonlinearity (D.seed W) u = 0 := by
  have he := funext (D.deriv_seed W)
  rw [nonlinearity, he, deriv_const, zero_div]

theorem SignedDomain.deriv_G (h : D.SignedDomain W u) :
    deriv (D.G W) u =
      D.Pval W.dropLast (D.seed W u) * signed (lastSign W) D.rootFactor := by
  change deriv (D.g W.dropLast ∘ D.seed W) u = _
  rw [deriv_comp u h.2.analytic.differentiableAt (D.seed_analytic W u).differentiableAt,
    h.2.deriv_g, D.deriv_seed]

theorem SignedDomain.deriv_ne (h : D.SignedDomain W u) : deriv (D.G W) u ≠ 0 := by
  rw [h.deriv_G]
  exact mul_ne_zero h.2.P_ne (signed_ne _ D.rootFactor_pos)

theorem SignedDomain.N_eq (h : D.SignedDomain W u) :
    nonlinearity (D.G W) u =
      -D.δ * D.Kval W.dropLast (D.seed W u) * signed (lastSign W) D.rootFactor := by
  change nonlinearity (D.g W.dropLast ∘ D.seed W) u = _
  rw [nonlinearity_comp (D.seed_analytic W u).contDiffAt h.2.analytic.contDiffAt
    (D.deriv_seed_ne W u) h.2.deriv_ne, D.seed_N, add_zero, D.deriv_seed, h.2.N_eq]

/-- The affine last step contributes zero Schwarzian. When the
prefix is empty the entire signed inverse is affine, which explains the
weak inequality. Otherwise the prefix contributes a positive term. -/
theorem SignedDomain.schwarzian_nonneg (h : D.SignedDomain W u) :
    0 ≤ schwarzian (D.G W) u := by
  change 0 ≤ schwarzian (D.g W.dropLast ∘ D.seed W) u
  rw [schwarzian_comp (D.seed_analytic W u).contDiffAt h.2.analytic.contDiffAt
    (D.deriv_seed_ne W u) h.2.deriv_ne, schwarzian_affine (D.deriv_seed W), add_zero]
  apply mul_nonneg _ (sq_nonneg _)
  by_cases hw : W.dropLast = []
  · rw [hw]
    change 0 ≤ schwarzian id _
    rw [schwarzian_affine (fun x ↦ deriv_id x)]
  exact (h.2.schwarzian_pos hw).le

theorem SignedDomain.tangent (hu : D.SignedDomain W u) (hv : D.SignedDomain W v) :
    TangentBounds (D.G W) u v := by
  apply tangent_bounds
  intro z hz
  have h := hu.interval hv hz
  exact ⟨h.analytic.contDiffAt, h.deriv_ne, h.schwarzian_nonneg⟩

end Model

end RealPowers
