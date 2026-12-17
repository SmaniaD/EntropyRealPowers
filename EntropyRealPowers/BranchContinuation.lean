import EntropyRealPowers.Signed

/-!
# Continuing a branch up to a prescribed level

At a limit we have to check that all arguments of the roots stay
positive. A uniform positive lower bound on the intermediate points
suffices. If an intermediate point reaches the prescribed level, the
terminal value must be a forward image of that level. This gives a
continuation test without choosing a connected component by hand.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

variable {d : ℝ}

/-- We undo the word from the right at the limit. The filter formulation
also applies to sequences and one-sided limits. -/
theorem domain_limit {X : Type*} {l : Filter X} {v : X → ℝ}
    (hd : 0 < d) (hv : Tendsto v l (𝓝 y))
    (h : ∃ᶠ u in l, D.Domain W (v u) ∧
      ∀ j, 0 < j → j ≤ W.length → d ≤ D.f^[j] (D.g W (v u))) :
    D.Domain W y := by
  induction W with
  | nil => trivial
  | cons b W ih =>
    constructor
    · apply ih
      apply h.mono
      rintro u ⟨hu,hh⟩
      refine ⟨hu.1, fun i hi hiw ↦ ?_⟩
      rw [← hu.step, ← iterate_succ_apply]
      exact hh _ (Nat.succ_pos _) (Nat.succ_le_succ hiw)
    · apply hd.trans_le
      apply ge_of_tendsto_of_frequently ((D.g_continuous W).continuousAt.tendsto.comp hv)
      apply h.mono
      rintro u ⟨hu,hh⟩
      rw [comp_apply, ← hu.step]
      exact hh 1 Nat.one_pos (by simp)

theorem signed_domain_limit {X : Type*} {l : Filter X} {v : X → ℝ}
    (hd : 0 < d) (hv : Tendsto v l (𝓝 y))
    (h : ∃ᶠ u in l, D.SignedDomain W (v u) ∧
      ∀ j, 0 < j → j < W.length → d ≤ D.f^[j] (D.G W (v u))) :
    D.SignedDomain W y := by
  obtain ⟨_,hu,_⟩ := h.exists
  refine ⟨hu.1, domain_limit hd ((D.seed_continuous W).continuousAt.tendsto.comp hv) ?_⟩
  apply h.mono
  rintro u ⟨hs,hh⟩
  exact ⟨hs.2, fun i hi hiw ↦ hh i hi (by rw [List.length_dropLast] at hiw; omega)⟩

theorem signed_domain_closure (hd : 0 < d)
    (h : v ∈ closure {u | D.SignedDomain W u ∧ D.High (D.G W u) W.length d}) :
    D.SignedDomain W v ∧ ∀ j, 0 < j → j < W.length → d ≤ D.f^[j] (D.G W v) := by
  have hf := mem_closure_iff_frequently.mp h
  constructor
  · apply signed_domain_limit hd (show Tendsto id (𝓝 v) (𝓝 v) from tendsto_id)
    exact hf.mono fun _ hu ↦ ⟨hu.1, fun i hi hin ↦ (hu.2 i hi hin).le⟩
  · intro j hj hjw
    apply ge_of_tendsto_of_frequently
      (((D.continuous.iterate j).comp (D.G_continuous W)).continuousAt (x := v)).tendsto
    exact hf.mono fun _ hu ↦ (hu.2 _ hj hjw).le

/-- At equality we know the exact number of remaining steps. -/
theorem image_of_intermediate (he : D.f^[n] x = y) (hi : i ≤ n) (hv : D.f^[i] x = d) :
    D.f^[n-i] d = y := by
  rw [← hv, ← iterate_add_apply, Nat.sub_add_cancel hi, he]

theorem high_open {g : ℝ → ℝ} (D : Model) (hg : Continuous g) (n : ℕ) (d : ℝ) :
    IsOpen {u | D.High (g u) n d} := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  have hi : ∀ᶠ v in 𝓝 u, ∀ j ∈ Ioo 0 n, d < D.f^[j] (g v) := by
    apply (eventually_all_finite (finite_Ioo _ _)).mpr
    intro j hj
    exact ((D.continuous.iterate j).comp hg).continuousAt.eventually
      (lt_mem_nhds (hu j hj.1 hj.2))
  exact hi.mono fun _ hv j hj hjn ↦ hv j ⟨hj,hjn⟩

/-- An intermediate point cannot cross d while the terminal value
avoids the first `|W|-1` forward images of d. -/
theorem signed_continue_on {J : Set ℝ} (hj : IsPreconnected J) (htj : t ∈ J)
    (ht : D.SignedDomain W t) (hh : D.High (D.G W t) W.length d) (hd : 0 < d)
    (hbar : ∀ u ∈ J, ∀ j, 0 < j → j < W.length → D.f^[j] d ≠ |u| ^ D.ℓ)
    (hv : v ∈ J) :
    D.SignedDomain W v ∧ D.High (D.G W v) W.length d := by
  have ho : IsOpen {u | D.SignedDomain W u ∧ D.High (D.G W u) W.length d} :=
    (D.signedDomain_open W).inter (D.high_open (D.G_continuous W) W.length d)
  apply hj.subset_of_closure_inter_subset ho ⟨t,htj,ht,hh⟩ _ hv
  rintro u ⟨hu, huJ⟩
  obtain ⟨hs,hh'⟩ := signed_domain_closure hd hu
  refine ⟨hs, fun i hi hiw ↦ (hh' i hi hiw).lt_of_ne ?_⟩
  intro he
  exact hbar u huJ (W.length-i) (by omega) (by omega)
    (image_of_intermediate hs.iterate hiw.le he.symm)

theorem signed_continue (ht : D.SignedDomain W t)
    (hh : D.High (D.G W t) W.length d) (hd : 0 < d)
    (hbar : ∀ u ∈ uIcc t v, ∀ j, 0 < j → j < W.length → D.f^[j] d ≠ |u| ^ D.ℓ) :
    D.SignedDomain W v ∧ D.High (D.G W v) W.length d :=
  signed_continue_on isPreconnected_uIcc left_mem_uIcc ht hh hd hbar right_mem_uIcc

end Model

end RealPowers
