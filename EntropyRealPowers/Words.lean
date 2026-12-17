import EntropyRealPowers.Parameter
import EntropyRealPowers.Inverse

/-!
# Persistence of a list of signs (Proposition 2.1)

We use induction on the list. The induction hypothesis keeps the shorter
inverse branch defined throughout the parameter interval. If the next
inequality fails, take its last equality. At an equality the derivative of
the parameter minus the shorter branch is positive. This gives another
equality further to the right, a contradiction.

Only the derivative ratio at a critical return enters this argument. The
restriction of the parameters to the connectedness interval is used later
to count laps, and is unnecessary for the persistence statement itself.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c c₁ x : ℝ} {m : ℕ} {w : Word}

/-- The right side of a simple zero with positive derivative. -/
theorem right_of_increasing_zero {f : ℝ → ℝ} {d : ℝ}
    (he : f x = 0) (hd : HasDerivAt f d x) (hp : 0 < d) :
    ∀ᶠ y in 𝓝[>] x, 0 < f y := by
  have hs := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).eventually
    (eventually_gt_nhds hp)
  filter_upwards [hs, self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field, he, sub_zero] at hy
  exact (div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hy

/-- A continuous function whose zeros all cross upwards cannot end
negative after having attained a nonnegative value. -/
theorem negative_of_upcrossings {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : Continuous f) (hb : f b < 0)
    (hd : ∀ u ∈ Icc a b, f u = 0 → 0 < deriv f u) :
    f a < 0 := by
  by_contra! ha
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hab hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f b) (f a) from ⟨hb.le, ha⟩)
  have hK : IsCompact (Icc a b ∩ {u | f u = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨r, ⟨hr, hrz⟩, hmax⟩ := hK.exists_isGreatest ⟨u, hu, he⟩
  change f r = 0 at hrz
  have hrb := hr.2.lt_of_ne (by intro e; exact hb.ne (e ▸ hrz))
  have hp := hd r hr hrz
  have hder := (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt
  obtain ⟨v, hv, hfv⟩ := ((show ∀ᶠ v in 𝓝[>] r, v ∈ Ioo r b from
    Ioo_mem_nhdsGT hrb).and (right_of_increasing_zero hrz hder hp)).exists
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hv.2.le hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f b) (f v) from ⟨hb.le, hfv.le⟩)
  have hrz' := hv.1.trans_le hz.1
  exact hrz'.not_ge (hmax ⟨⟨hr.1.trans hrz'.le, hz.2⟩, hfz⟩)

/-- On an admissible branch we can vary the parameter near the base point. -/
theorem Admissible.local_hit (h : Admissible ℓ c w 0) (hℓ : 1 < ℓ) :
    ∀ᶠ u in 𝓝 c, (family ℓ u)^[w.length] (invF ℓ u w 0) = 0 := by
  have hs := h.eventually (t := c) (u := id) (v := fun _ ↦ 0)
    hℓ continuous_id continuous_const
  exact hs.mono fun _ hu ↦ hu.iterate hℓ

theorem Admissible.branch_analytic (h : Admissible ℓ c w 0) :
    AnalyticAt ℝ (fun u ↦ invF ℓ u w 0) c :=
  h.analytic (t := c) (u := id) (v := fun _ ↦ 0) analyticAt_id analyticAt_const

theorem Admissible.crossing (h : Admissible ℓ c w 0) (hℓ : 1 < ℓ)
    (ht : Transversality ℓ) (he : invF ℓ c w 0 = c) :
    0 < deriv (fun u ↦ u - invF ℓ u w 0) c := by
  have hd := h.branch_analytic.differentiableAt.hasDerivAt
  have hh := h.firstHit hℓ
  have heq := collision hℓ hd hh (h.local_hit hℓ) he
  rw [he] at hh
  exact ((hasDerivAt_id' c).sub hd).deriv.symm ▸ (heq.symm ▸ ht c _ hh)

/-- A word defined at `c` remains defined at every smaller parameter. -/
theorem Admissible.persist (h : Admissible ℓ c w 0) (hℓ : 1 < ℓ)
    (ht : Transversality ℓ) (hle : c₁ ≤ c) : Admissible ℓ c₁ w 0 := by
  induction w generalizing c₁ with
  | nil => trivial
  | cons b w ih =>
    refine ⟨ih h.1 hle, sub_neg.mp ?_⟩
    have hc : Continuous (fun u : ℝ ↦ u - invF ℓ u w 0) :=
      continuous_id.sub (continuous_invF hℓ continuous_id continuous_const w)
    apply negative_of_upcrossings hle hc (sub_neg.mpr h.2)
    intro u hu he
    exact (ih h.1 hu.2).crossing hℓ ht (sub_eq_zero.mp he).symm

/-- Proposition 2.1. The order of the signs in the conclusion is the
order in which the forward orbit visits the two sides of zero. -/
theorem persist_signs {ℓ c c₁ x : ℝ} {m : ℕ} (hℓ : 1 < ℓ) (ht : Transversality ℓ)
    (hle : c₁ ≤ c) (h : FirstHit (family ℓ c) x m) :
    ∃ y, FirstHit (family ℓ c₁) y m ∧
      ∀ i < m, ((family ℓ c)^[i] x < 0 ↔ (family ℓ c₁)^[i] y < 0) := by
  have ha := (h.inverse hℓ).1.persist hℓ ht hle
  have hh := ha.firstHit hℓ
  have he := ha.read hℓ
  rw [itinerary_length] at hh he
  exact ⟨_, hh, itinerary_signs he.symm⟩

end RealPowers
