import EntropyRealPowers.DensityExpansion

/-!
# Persistence of an attracting parameter

An attracting periodic point persists under small changes in the
parameter. We use the intermediate value theorem, since only existence
is needed here. Lemma 3.1 then shows that the critical point belongs to
the new basin.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- A parameter for which the critical orbit converges to an attracting
cycle. -/
def AttractingParameter (ℓ c : ℝ) : Prop :=
  ∃ p : ℝ, ∃ n : ℕ, Attracting (family ℓ c) p n ∧ 0 ∈ basin (family ℓ c) p

/-- The convention of Theorem 1.2 includes the two escape regions. -/
def Hyperbolic (ℓ c : ℝ) : Prop := AttractingParameter ℓ c ∨ EscapingParameter ℓ c

variable {ℓ c p : ℝ} {n : ℕ}

theorem Attracting.parameter (h : Attracting (family ℓ c) p n) (hℓ : 1 < ℓ) :
    AttractingParameter ℓ c :=
  ⟨p, n, h, h.zero_mem_basin hℓ⟩

theorem CriticalPeriodic.attracting (h : CriticalPeriodic ℓ c) (hℓ : 1 < ℓ) :
    AttractingParameter ℓ c := by
  obtain ⟨n, hn, he⟩ := h
  refine Attracting.parameter (p := 0) (n := n) ⟨hn, he, ?_⟩ hℓ
  rw [family_iterate_zero_deriv hℓ hn rfl, abs_zero]
  exact zero_lt_one

/-- A local interval around a fixed point on which the graph crosses
the diagonal from above to below. Its endpoints can be taken in any
prescribed neighborhood. -/
theorem crossing_interval {f : ℝ → ℝ} {V : Set ℝ}
    (hf : DifferentiableAt ℝ f p) (hp : f p = p) (hd : |deriv f p| < 1)
    (hV : V ∈ 𝓝 p) :
    ∃ l u, l < p ∧ p < u ∧ Icc l u ⊆ V ∧ l < f l ∧ f u < u := by
  obtain ⟨b, _, hb, h⟩ := local_contraction hf hp hd
  obtain ⟨l, u, hp', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hV h)
  obtain ⟨s, hs, hs'⟩ := exists_between hp'.1
  obtain ⟨t, ht, ht'⟩ := exists_between hp'.2
  refine ⟨s, t, hs', ht, fun z hz ↦ (hsub ⟨hs.trans_le hz.1, hz.2.trans_lt ht'⟩).1, ?_, ?_⟩
  · have hh := (hsub (show s ∈ Ioo l u from ⟨hs, hs'.trans hp'.2⟩)).2
    change |f s - p| ≤ b * |s - p| at hh
    rw [abs_of_neg (sub_neg.mpr hs')] at hh
    linarith [(abs_le.mp hh).1, mul_lt_mul_of_neg_right hb (sub_neg.mpr hs')]
  · have hh := (hsub (show t ∈ Ioo l u from ⟨hp'.1.trans ht, ht'⟩)).2
    change |f t - p| ≤ b * |t - p| at hh
    rw [abs_of_pos (sub_pos.mpr ht)] at hh
    linarith [(abs_le.mp hh).2, mul_lt_mul_of_pos_right hb (sub_pos.mpr ht)]

theorem Attracting.persists (h : Attracting (family ℓ c) p n) (hℓ : 1 < ℓ) :
    ∀ᶠ d in 𝓝 c, AttractingParameter ℓ d := by
  have hd := (continuous_orbit_deriv hℓ continuous_fst continuous_snd n).abs
  have hlt : ∀ᶠ z in 𝓝 (c,p), |deriv ((family ℓ z.1)^[n]) z.2| < 1 :=
    hd.continuousAt.eventually_lt continuousAt_const h.multiplier
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp hlt
  obtain ⟨l, u, hl, hu, hi, hleft, hright⟩ :=
    crossing_interval ((family_differentiable hℓ c).iterate n p) h.periodic h.multiplier hV
  have h₁ : ∀ᶠ d in 𝓝 c, l < (family ℓ d)^[n] l :=
    continuousAt_const.eventually_lt
      (continuous_orbit hℓ continuous_id continuous_const n).continuousAt hleft
  have h₂ : ∀ᶠ d in 𝓝 c, (family ℓ d)^[n] u < u :=
    (continuous_orbit hℓ continuous_id continuous_const n).continuousAt.eventually_lt
      continuousAt_const hright
  filter_upwards [hU, h₁, h₂] with d hd' hd₁ hd₂
  obtain ⟨y, hy, he⟩ := exists_mem_Icc_isFixedPt ((continuous_family hℓ d).iterate n).continuousOn
    (hl.trans hu).le hd₁.le hd₂.le
  exact Attracting.parameter (p := y) (n := n) ⟨h.pos, he, hsub
    (show (d,y) ∈ U ×ˢ V from ⟨hd', hi hy⟩)⟩ hℓ

theorem isOpen_attracting (hℓ : 1 < ℓ) : IsOpen {c | AttractingParameter ℓ c} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro c ⟨p, n, h, _⟩
  exact h.persists hℓ

theorem escaping_iff_not_mem (hℓ : 1 < ℓ) (c : ℝ) :
    EscapingParameter ℓ c ↔ c ∉ Icc (-aStar ℓ) (cPlus ℓ) := by
  rw [mem_Icc, ← zero_mem_K_iff hℓ c]
  exact ⟨not_mem_K_of_escape, escape_of_not_mem_K hℓ⟩

theorem AttractingParameter.mem (h : AttractingParameter ℓ c) (hℓ : 1 < ℓ) :
    c ∈ Icc (-aStar ℓ) (cPlus ℓ) := by
  obtain ⟨p, n, hp, _⟩ := h
  by_contra hn
  have he := (escaping_iff_not_mem hℓ _).mpr hn
  exact hp.multiplier.not_ge (he.repelling hℓ p n hp.pos hp.periodic).le

theorem isOpen_escaping (hℓ : 1 < ℓ) : IsOpen {c | EscapingParameter ℓ c} := by
  have he : {c | EscapingParameter ℓ c} = (Icc (-aStar ℓ) (cPlus ℓ))ᶜ := by
    ext c
    exact escaping_iff_not_mem hℓ c
  rw [he]
  exact isClosed_Icc.isOpen_compl

theorem isOpen_hyperbolic (hℓ : 1 < ℓ) : IsOpen {c | Hyperbolic ℓ c} :=
  (isOpen_attracting hℓ).union (isOpen_escaping hℓ)

end RealPowers
