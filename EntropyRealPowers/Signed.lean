import EntropyRealPowers.Segments

/-!
# The signed inverse through the critical step

The first step from the right is affine in the signed variable. Its
value is the last input of the original orbit. The ordinary inverse is
obtained by using a positive root, and the inverse with the opposite
last sign by using the negative of that root. The two branches therefore
belong to a single analytic function on an open interval.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

theorem g_continuous (D : Model) (W : Word) : Continuous (D.g W) := by
  induction W with
  | nil => exact continuous_id
  | cons b W ih =>
    have hc := continuous_const.mul (ih.rpow_const (fun _ ↦ Or.inr D.α_pos.le))
      (f := fun _ ↦ D.rootFactor)
    cases b
    · exact continuous_const.add hc
    · exact continuous_const.add hc.neg

/-- Each root in a regular inverse has strictly positive argument.
Work backwards through the finite word and keep each of these strict
inequalities on a neighborhood of the terminal point. -/
theorem Domain.eventually (h : D.Domain W y) : ∀ᶠ z in 𝓝 y, D.Domain W z := by
  induction W with
  | nil => exact Eventually.of_forall fun _ ↦ trivial
  | cons b W ih =>
    exact (ih h.1).and ((D.g_continuous W).continuousAt.eventually (lt_mem_nhds h.2))

theorem domain_open (D : Model) (W : Word) : IsOpen {y | D.Domain W y} :=
  isOpen_iff_mem_nhds.mpr fun _ h ↦ Domain.eventually h

/-- Although the order can be nonintegral, each power is evaluated
on the positive half-line here. This gives real analyticity at every
point of the ordinary domain. -/
theorem Domain.analytic (h : D.Domain W y) : AnalyticAt ℝ (D.g W) y := by
  induction W with
  | nil => exact analyticAt_id
  | cons b W ih =>
    have hp := (analyticAt_const (v := D.rootFactor)).fun_mul
      (analytic_rpow_pos (ih h.1) h.2 D.α)
    cases b
    · exact analyticAt_const.fun_add hp
    · exact analyticAt_const.fun_add hp.neg

theorem seed_analytic (D : Model) (W : Word) (u : ℝ) :
    AnalyticAt ℝ (D.seed W) u := by
  have h : AnalyticAt ℝ (fun t ↦ D.rootFactor * t) u :=
    (analyticAt_const (v := D.rootFactor)).fun_mul analyticAt_id
  unfold seed
  cases lastSign W
  · exact analyticAt_const.fun_add h
  · exact analyticAt_const.fun_add h.neg

theorem seed_continuous (D : Model) (W : Word) : Continuous (D.seed W) :=
  continuous_iff_continuousAt.mpr fun u ↦ (D.seed_analytic W u).continuousAt

theorem G_continuous (D : Model) (W : Word) : Continuous (D.G W) :=
  (D.g_continuous W.dropLast).comp (D.seed_continuous W)

theorem SignedDomain.eventually (h : D.SignedDomain W u) :
    ∀ᶠ v in 𝓝 u, D.SignedDomain W v := by
  filter_upwards [(D.seed_continuous W).continuousAt.eventually h.2.eventually] with v hv
  exact ⟨h.1,hv⟩

theorem signedDomain_open (D : Model) (W : Word) : IsOpen {u | D.SignedDomain W u} :=
  isOpen_iff_mem_nhds.mpr fun _ h ↦ SignedDomain.eventually h

/-- In the signed variable the last input is affine. It therefore
causes no loss of analyticity at u = 0. The shorter inverse is evaluated
in its regular domain. -/
theorem SignedDomain.analytic (h : D.SignedDomain W u) :
    AnalyticAt ℝ (D.G W) u := h.2.analytic.comp (D.seed_analytic W u)

theorem SignedDomain.prefix (h : D.SignedDomain W u) :
    D.Segment W.dropLast (D.G W u) (D.seed W u) := ⟨h.2,rfl⟩

/-- After the prefix we reach the affine input. One more application
of f gives |u|^ℓ for either sign, also when the last input is critical. -/
theorem SignedDomain.iterate (h : D.SignedDomain W u) :
    D.f^[W.length] (D.G W u) = |u| ^ D.ℓ := by
  have hn := (word_ne_iff _).mp h.1
  have he : W.length = W.dropLast.length+1 := by rw [List.length_dropLast]; omega
  rw [he, iterate_succ_apply', h.prefix.iterate, f_seed]

theorem SignedDomain.signs (h : D.SignedDomain W u) :
    D.read (D.G W u) (W.length-1) = W.dropLast := by
  simpa only [List.length_dropLast] using h.prefix.read_eq

theorem SignedDomain.positive (h : D.SignedDomain W u) :
    D.High (D.G W u) W.length 0 :=
  fun i hi hin ↦ h.prefix.positive hi (by rw [List.length_dropLast]; omega)

/-- Agreement with the ordinary inverse on the positive side. -/
theorem G_root (D : Model) (hw : W ≠ []) (y : ℝ) :
    D.G W (y ^ D.α) = D.g W y := by
  calc
    _ = D.g (W.dropLast ++ [lastSign W]) y := by rw [g_append]; rfl
    _ = _ := by rw [word_decompose hw]

theorem signedDomain_root (D : Model) (hw : W ≠ []) (hy : 0 < y) :
    D.SignedDomain W (y ^ D.α) ↔ D.Domain W y := by
  have he := D.domain_append W.dropLast [lastSign W] y
  rw [word_decompose hw] at he
  rw [he, SignedDomain, and_iff_right hw, and_iff_right (show D.Domain [lastSign W] y from
    ⟨trivial,hy⟩)]
  rfl

theorem Domain.signed (h : D.Domain W y) (hw : W ≠ []) :
    D.SignedDomain W (y ^ D.α) := (D.signedDomain_root hw (h.pos hw)).mpr h

/-- There are two descriptions of the opposite branch. Changing the
last letter changes only the sign of the affine term, which amounts to
replacing u by −u in the original signed inverse. -/
theorem G_flipLast (D : Model) (hw : W ≠ []) (u : ℝ) :
    D.G (flipLast W) u = D.G W (-u) := by
  rw [G, G, flipLast_dropLast, seed, seed, lastSign_flipLast hw, signed_not, mul_neg]

theorem signedDomain_flipLast (D : Model) (hw : W ≠ []) (u : ℝ) :
    D.SignedDomain (flipLast W) u ↔ D.SignedDomain W (-u) := by
  rw [SignedDomain, SignedDomain, flipLast_ne_nil, flipLast_dropLast, seed, seed,
    lastSign_flipLast hw, signed_not, mul_neg]

theorem G_neg_root (D : Model) (hw : W ≠ []) (y : ℝ) :
    D.G W (-(y ^ D.α)) = D.g (flipLast W) y := by
  rw [← G_flipLast D hw, G_root D (flipLast_ne_nil.mpr hw)]

theorem signedDomain_neg_root (D : Model) (hw : W ≠ []) (hy : 0 < y) :
    D.SignedDomain W (-(y ^ D.α)) ↔ D.Domain (flipLast W) y := by
  rw [← signedDomain_flipLast D hw, signedDomain_root D (flipLast_ne_nil.mpr hw) hy]

/-- When cutting a signed inverse, only the nonempty suffix contains
the affine step. The prefix is an ordinary inverse at the point reached
after undoing that suffix. -/
theorem G_append (D : Model) (A : Word) (hb : B ≠ []) (u : ℝ) :
    D.G (A ++ B) u = D.g A (D.G B u) := by
  rw [G, List.dropLast_append_of_ne_nil hb, g_append, seed, lastSign_append A hb]
  rfl

theorem signedDomain_append (D : Model) (A : Word) (hb : B ≠ []) (u : ℝ) :
    D.SignedDomain (A ++ B) u ↔ D.SignedDomain B u ∧ D.Domain A (D.G B u) := by
  rw [SignedDomain, and_iff_right (by simp [hb]), List.dropLast_append_of_ne_nil hb,
    domain_append, seed, lastSign_append A hb, SignedDomain, and_iff_right hb]
  rfl

theorem seed_between (D : Model) (W : Word) (ht : t ∈ uIcc u v) :
    D.seed W t ∈ uIcc (D.seed W u) (D.seed W v) := by
  unfold seed
  cases lastSign W
  · exact Monotone.mapsTo_uIcc (f := fun r ↦ D.a + D.rootFactor*r)
      (fun _ _ he ↦ add_le_add_right (mul_le_mul_of_nonneg_left he D.rootFactor_pos.le) _) ht
  · exact Antitone.mapsTo_uIcc (f := fun r ↦ D.a + -(D.rootFactor*r))
      (fun _ _ he ↦ add_le_add_right (neg_le_neg
        (mul_le_mul_of_nonneg_left he D.rootFactor_pos.le)) _) ht

/-- Taking the inverse of two endpoints also controls every point
between them, independently of the orientation. -/
theorem Domain.between (hu : D.Domain W u) (hv : D.Domain W v) (ht : t ∈ uIcc u v) :
    D.Domain W t ∧ D.g W t ∈ uIcc (D.g W u) (D.g W v) := by
  induction W with
  | nil => exact ⟨trivial,ht⟩
  | cons b W ih =>
    obtain ⟨ha,hb⟩ := ih hu.1 hv.1
    have hp : 0 < D.g W t := (lt_min hu.2 hv.2).trans_le hb.1
    have hm : D.g W t ^ D.α ∈ uIcc (D.g W u ^ D.α) (D.g W v ^ D.α) := by
      rw [mem_uIcc] at hb ⊢
      rcases hb with h | h
      · exact Or.inl ⟨Real.rpow_le_rpow hu.2.le h.1 D.α_pos.le,
          Real.rpow_le_rpow hp.le h.2 D.α_pos.le⟩
      · exact Or.inr ⟨Real.rpow_le_rpow hv.2.le h.1 D.α_pos.le,
          Real.rpow_le_rpow hp.le h.2 D.α_pos.le⟩
    exact ⟨⟨ha,hp⟩, D.seed_between [b] hm⟩

theorem Domain.interval (hu : D.Domain W u) (hv : D.Domain W v) (ht : t ∈ uIcc u v) :
    D.Domain W t := (hu.between hv ht).1

/-- The seed is affine in u, so the image of an intermediate argument
lies between the two endpoint seeds. Apply the ordinary interval result
to the remaining letters. -/
theorem SignedDomain.between (hu : D.SignedDomain W u) (hv : D.SignedDomain W v)
    (ht : t ∈ uIcc u v) :
    D.SignedDomain W t ∧ D.G W t ∈ uIcc (D.G W u) (D.G W v) := by
  obtain ⟨ha,hb⟩ := hu.2.between hv.2 (D.seed_between W ht)
  exact ⟨⟨hu.1,ha⟩,hb⟩

theorem SignedDomain.interval (hu : D.SignedDomain W u) (hv : D.SignedDomain W v)
    (ht : t ∈ uIcc u v) : D.SignedDomain W t := (hu.between hv ht).1

theorem domain_connected (D : Model) (W : Word) : OrdConnected {y | D.Domain W y} := by
  rw [ordConnected_iff]
  intro u hu v hv h t ht
  exact Domain.interval hu hv (by rwa [uIcc_of_le h])

theorem signedDomain_connected (D : Model) (W : Word) :
    OrdConnected {y | D.SignedDomain W y} := by
  rw [ordConnected_iff]
  intro u hu v hv h t ht
  exact SignedDomain.interval hu hv (by rwa [uIcc_of_le h])

end Model

end RealPowers
