import EntropyRealPowers.Orientation

/-!
# Derivatives in signed coordinates

The first derivative acquires the factor `α u / y` from the substitution
`u = y^α`. For the second identity we split off the last letter, as in
the definition of H. This calculation explains the sign change when we
evaluate the signed inverse at a negative argument.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

theorem Domain.P_jet (h : D.Domain W y) (hw : W ≠ []) :
    D.Pval W y = D.α * y^D.α / y * deriv (D.G W) (y^D.α) := by
  have hy := h.pos hw
  have hr := (hasDerivAt_id' y).rpow_const (p := D.α) (Or.inl hy.ne')
  have hg := (h.signed hw).analytic.differentiableAt.hasDerivAt
  have hcomp := hg.comp_of_eq y hr rfl
  have he := h.hasDerivAt.unique
    (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ (D.G_root hw v).symm))
  rw [he, Real.rpow_sub_one hy.ne', one_mul, ← mul_div_assoc, mul_comm]

/-- The last term of H is one. The earlier terms carry the extended
product of the last step. -/
theorem Domain.H_prefix (h : D.Domain W y) (hw : W ≠ []) :
    D.Hval W y = 1 + D.Kval W.dropLast (D.seed W (y^D.α)) *
      (D.α * (D.seed W (y^D.α) - D.a)) := by
  have hs := h.signed hw
  have he : W.length = W.dropLast.length + 1 := by
    rw [List.length_dropLast, Nat.sub_add_cancel ((word_ne_iff _).mp hw)]
  rw [Hval, he, ← D.G_root hw, H, hs.prefix.iterate, D.Py_one]
  rfl

theorem Domain.H_jet (h : D.Domain W y) (hw : W ≠ []) :
    D.Hval W y = 1 - D.γ * y^D.α * halfN (D.G W) (y^D.α) := by
  rw [h.H_prefix hw, halfN, (h.signed hw).N_eq, γ, σ, inv_div]
  have hs : D.seed W (y^D.α) - D.a = RealPowers.signed (lastSign W) D.rootFactor * y^D.α :=
    by rw [seed, add_sub_cancel_left, signed_mul]
  rw [hs]
  have hd := D.δ_pos
  field_simp
  ring

theorem Domain.P_jet_abs (h : D.Domain W y) (hw : W ≠ []) :
    |D.Pval W y| = D.α * |deriv (D.G W) (y^D.α)| / (y^D.α)^(D.ℓ-1) := by
  have hy := h.pos hw
  have hu := Real.rpow_pos_of_pos hy D.α
  rw [h.P_jet hw, abs_mul, abs_of_pos (div_pos (mul_pos D.α_pos hu) hy),
    Real.rpow_sub_one hu.ne', root_pow D.order hy.le]
  field_simp

theorem Domain.k_jet (h : D.Domain W y) (hw : W ≠ []) :
    halfN (D.G W) (y^D.α) = D.σ * (1 - D.Hval W y) / y^D.α := by
  have hu := Real.rpow_pos_of_pos (h.pos hw) D.α
  rw [h.H_jet hw, sub_sub_cancel, γ]
  have hs := D.σ_pos
  field_simp

theorem Domain.P_at_one (h : D.Domain W 1) (hw : W ≠ []) :
    D.Pval W 1 = D.α * deriv (D.G W) 1 := by simpa using h.P_jet hw

theorem Domain.H_at_one (h : D.Domain W 1) (hw : W ≠ []) :
    D.Hval W 1 = 1 - D.γ * halfN (D.G W) 1 := by simpa using h.H_jet hw

theorem Domain.k_at_one (h : D.Domain W 1) (hw : W ≠ []) :
    halfN (D.G W) 1 = D.σ * (1 - D.Hval W 1) := by simpa using h.k_jet hw

theorem Domain.signed_one (h : D.Domain W 1) (hw : W ≠ []) :
    D.SignedDomain W 1 := by simpa using h.signed hw

theorem G_one (D : Model) (hw : W ≠ []) : D.G W 1 = D.g W 1 := by
  simpa using D.G_root hw 1

theorem seed_flipLast (D : Model) (hw : W ≠ []) (u : ℝ) :
    D.seed (flipLast W) u = D.seed W (-u) := by
  rw [seed, seed, lastSign_flipLast hw, signed_not, mul_neg]

theorem SignedDomain.deriv_flipLast (h : D.SignedDomain (flipLast W) u) :
    deriv (D.G (flipLast W)) u = -deriv (D.G W) (-u) := by
  have hw := flipLast_ne_nil.mp h.1
  have hs := (D.signedDomain_flipLast hw u).mp h
  rw [h.deriv_G, hs.deriv_G, D.seed_flipLast hw, flipLast_dropLast, lastSign_flipLast hw]
  cases lastSign W <;> simp [signed]

theorem SignedDomain.k_flipLast (h : D.SignedDomain (flipLast W) u) :
    halfN (D.G (flipLast W)) u = -halfN (D.G W) (-u) := by
  have hw := flipLast_ne_nil.mp h.1
  have hs := (D.signedDomain_flipLast hw u).mp h
  rw [halfN, halfN, h.N_eq, hs.N_eq, D.seed_flipLast hw, flipLast_dropLast, lastSign_flipLast hw]
  cases lastSign W <;> simp [signed, neg_div]

theorem Domain.P_jet_neg (h : D.Domain (flipLast W) y) (hw : W ≠ []) :
    D.Pval (flipLast W) y = D.α * (-(y^D.α)) / y * deriv (D.G W) (-(y^D.α)) := by
  have hw' := flipLast_ne_nil.mpr hw
  rw [h.P_jet hw', (h.signed hw').deriv_flipLast]
  ring

theorem Domain.H_jet_neg (h : D.Domain (flipLast W) y) (hw : W ≠ []) :
    D.Hval (flipLast W) y = 1 + D.γ * y^D.α * halfN (D.G W) (-(y^D.α)) := by
  have hw' := flipLast_ne_nil.mpr hw
  rw [h.H_jet hw', (h.signed hw').k_flipLast]
  ring

theorem Domain.H_continuousAt (h : D.Domain W y) : ContinuousAt (D.Hval W) y := by
  by_cases hw : W = []
  · subst W
    change ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) y
    exact continuousAt_const
  have he : D.Hval W =ᶠ[𝓝 y] fun v ↦ v * D.Kval W v :=
    h.eventually.mono fun _ hx ↦ hx.H_eq hw
  exact (continuousAt_id.mul h.Kval_hasDerivAt.continuousAt).congr he.symm

/-- The last inequality of Lemma 9.1 implies monotonicity of the
half nonlinearity, also when its initial value is negative. -/
theorem SignedDomain.halfN_mono (hu : D.SignedDomain W u) (hv : D.SignedDomain W v)
    (hle : u ≤ v) : halfN (D.G W) u ≤ halfN (D.G W) v := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  have ht := hu.tangent hv
  apply le_trans _ (ht.halfN_le hlt)
  rw [le_div_iff₀ ht.pos, tangentFactor]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) (sq_nonneg (halfN (D.G W) u))]

end Model

end RealPowers
