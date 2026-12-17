import EntropyRealPowers.NeutralBranch

/-!
# Accumulation of neutral parameters gives an interval

Here we put the analytic argument together. A double zero of the equation
is a zero of both the equation and its spatial derivative. If the solutions
accumulate with distinct parameters, their projection contains an interval.
We apply this to the fixed point equation of a positive iterate.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Neutral

variable {a x ℓ : ℝ} {F : ℝ × ℝ → ℝ} {n : ℕ}

/-- The two local inverse identities transport the accumulating double
zeros to solutions of the two equations in the new coordinate. -/
theorem Chart.transport (C : Chart F a x)
    (h : ∃ᶠ z in 𝓝 (a,x), z.1 ≠ a ∧ F z = 0 ∧ dx F z = 0) :
    ∃ᶠ w in 𝓝 (a, (0 : ℝ)), w.1 ≠ a ∧ C.A w.1 = w.2 ^ 2 ∧ C.equationIn w = 0 := by
  have ht : Tendsto (fun z ↦ (z.1,C.S z)) (𝓝 (a,x)) (𝓝 (a, (0 : ℝ))) := by
    simpa only [C.center_S] using (analyticAt_fst.prod C.analytic_S).continuousAt.tendsto
  apply ht.frequently
  apply h.mp
  filter_upwards [C.left_inv, ht.eventually C.equation] with z hz he hz'
  change dx F (z.1, C.X (z.1, C.S z)) = C.A z.1 - C.S z ^ 2 at he
  rw [hz, Prod.mk.eta, hz'.2.2] at he
  exact ⟨hz'.1, sub_eq_zero.mp he.symm, by simp [Chart.equationIn, hz, hz'.2.1]⟩

/-- Lift an analytic branch from the chart to the original coordinates. -/
theorem Chart.persist (C : Chart F a x) (hf : AnalyticAt ℝ F (a,x))
    (h₃ : dx (dx (dx F)) (a,x) < 0)
    (h : ∃ᶠ z in 𝓝 (a,x), z.1 ≠ a ∧ F z = 0 ∧ dx F z = 0) :
    ∀ᶠ c in 𝓝 a, ∃ y, F (c,y) = 0 ∧ dx F (c,y) = 0 := by
  obtain ⟨r, hr, hr₀, hboth⟩ := analytic_branch C.analytic_A C.center_A
    (C.analytic_equationIn hf) (C.unique_sign hf h₃) (C.transport h)
  have ht : Tendsto (fun c ↦ (c, r c)) (𝓝 a) (𝓝 (a, (0 : ℝ))) := by
    simpa only [id_eq, hr₀] using (analyticAt_id.prod hr).continuousAt.tendsto
  filter_upwards [hboth, ht.eventually C.equation] with c hc he
  exact ⟨C.X (c,r c), hc.2, he.trans (sub_eq_zero.mpr hc.1)⟩

/-- At a zero of order two the ordinary implicit function for the
derivative suffices. The chart is only needed in order three. -/
theorem double_zero_persists (hf : AnalyticAt ℝ F (a,x)) (h₁ : dx F (a,x) = 0)
    (h₃ : dx (dx F) (a,x) = 0 → dx (dx (dx F)) (a,x) < 0)
    (hq : ∀ r : ℝ → ℝ, AnalyticAt ℝ r a → r a = x → Quadratic (shift (dx F) r) a)
    (h : ∃ᶠ z in 𝓝 (a,x), z.1 ≠ a ∧ F z = 0 ∧ dx F z = 0) :
    ∀ᶠ c in 𝓝 a, ∃ y, F (c,y) = 0 ∧ dx F (c,y) = 0 := by
  by_cases h₂ : dx (dx F) (a,x) = 0
  · obtain ⟨C⟩ := exists_chart hf h₁ h₂ (h₃ h₂) hq
    exact C.persist hf (h₃ h₂) h
  obtain ⟨r, hr, hr₀, he, hu⟩ := analytic_implicit (dx_analytic hf) h₁ h₂
  have hg : AnalyticAt ℝ (fun c ↦ F (c,r c)) a :=
    hf.comp_of_eq (analyticAt_id.prod hr) (by simp [hr₀])
  have hzero : ∀ᶠ c in 𝓝 a, F (c,r c) = 0 := by
    apply hg.frequently_zero_iff_eventually_zero.mp
    apply frequently_nhdsWithin_iff.mpr
    apply (continuous_fst.tendsto (a,x)).frequently
    refine (h.and_eventually hu).mono ?_
    rintro z ⟨⟨hz, hz', hz''⟩, hu'⟩
    exact ⟨by rw [← hu' hz'']; exact hz', hz⟩
  filter_upwards [hzero, he] with c hc hc'
  exact ⟨r c, hc, hc'⟩

/-- The fixed point equation for the `n`-th iterate. -/
def equation (ℓ : ℝ) (n : ℕ) (z : ℝ × ℝ) := (family ℓ z.1)^[n] z.2 - z.2

theorem dx_equation (hℓ : 1 < ℓ) (n : ℕ) (z : ℝ × ℝ) :
    dx (equation ℓ n) z = deriv ((family ℓ z.1)^[n]) z.2 - 1 :=
  (((family_differentiable hℓ z.1).iterate n z.2).hasDerivAt.sub (hasDerivAt_id' z.2)).deriv

theorem dx2_equation (hℓ : 1 < ℓ) (n : ℕ) (z : ℝ × ℝ) :
    dx (dx (equation ℓ n)) z = deriv (deriv ((family ℓ z.1)^[n])) z.2 := by
  rw [dx]
  simp only [dx_equation hℓ, deriv_sub_const]

theorem dx3_equation (hℓ : 1 < ℓ) (n : ℕ) (z : ℝ × ℝ) :
    dx (dx (dx (equation ℓ n))) z = deriv (deriv (deriv ((family ℓ z.1)^[n]))) z.2 := by
  rw [dx]
  simp only [dx2_equation hℓ]

/-- The finite orbit is regular when the return derivative is one. This
gives both analyticity of the equation and the exact division property
at any analytic moving center. -/
theorem equation_analytic (hℓ : 1 < ℓ)
    (hd : deriv ((family ℓ a)^[n]) x = 1) :
    AnalyticAt ℝ (equation ℓ n) (a,x) ∧
    ∀ r : ℝ → ℝ, AnalyticAt ℝ r a → r a = x →
      Quadratic (shift (dx (equation ℓ n)) r) a := by
  have ha := (family_iterate_deriv_ne_iff hℓ).mp (show deriv ((family ℓ a)^[n]) x ≠ 0 by
    rw [hd]; exact one_ne_zero)
  constructor
  · have h := (iterate_quadratic hℓ (r := fun _ ↦ x) analyticAt_const ha).1.analytic
    let u : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, z.2 - x)
    have hu : AnalyticAt ℝ u (a,x) := analyticAt_fst.prod (analyticAt_snd.sub analyticAt_const)
    refine ((h.comp_of_eq hu (by simp [u])).sub analyticAt_snd).congr ?_
    exact Eventually.of_forall fun z ↦ by simp [equation, u]
  · intro r hr he
    have h := (iterate_quadratic hℓ hr (n := n) (by rwa [he])).2
    apply (h.add (Quadratic.const (-1))).congr
    exact Eventually.of_forall fun z ↦ by simp [shift, dx_equation hℓ, sub_eq_add_neg]

/-- At a degenerate double zero the third derivative is the Schwarzian
itself. In particular it cannot vanish. -/
theorem equation_third_neg (hℓ : 1 < ℓ) (hn : 0 < n)
    (hd : deriv ((family ℓ a)^[n]) x = 1)
    (h₂ : dx (dx (equation ℓ n)) (a,x) = 0) :
    dx (dx (dx (equation ℓ n))) (a,x) < 0 := by
  have hs := (family_iterate_schwarzian_neg hℓ hn (show deriv ((family ℓ a)^[n]) x ≠ 0 by
    rw [hd]; exact one_ne_zero)).2
  rw [dx2_equation hℓ] at h₂
  rw [dx3_equation hℓ]
  simpa [schwarzian, hd, h₂] using hs

/-- Fixed points with multiplier one, projected to the parameter axis.
The period need not be the least period. -/
def multiple (ℓ : ℝ) (n : ℕ) : Set ℝ :=
  {c | ∃ y, (family ℓ c)^[n] y = y ∧ deriv ((family ℓ c)^[n]) y = 1}

theorem multiple_persists (hℓ : 1 < ℓ) (hn : 0 < n)
    (hd : deriv ((family ℓ a)^[n]) x = 1)
    (h : ∃ᶠ z in 𝓝 (a,x), z.1 ≠ a ∧ (family ℓ z.1)^[n] z.2 = z.2 ∧
      deriv ((family ℓ z.1)^[n]) z.2 = 1) :
    multiple ℓ n ∈ 𝓝 a := by
  obtain ⟨hf, hq⟩ := equation_analytic hℓ hd
  have he : dx (equation ℓ n) (a,x) = 0 := by rw [dx_equation hℓ, hd, sub_self]
  have hp := double_zero_persists hf he (equation_third_neg hℓ hn hd) hq
    (h.mono fun z hz ↦ ⟨hz.1, sub_eq_zero.mpr hz.2.1, by rw [dx_equation hℓ, hz.2.2, sub_self]⟩)
  filter_upwards [hp] with c hc
  obtain ⟨y, h₁, h₂⟩ := hc
  rw [dx_equation hℓ] at h₂
  exact ⟨y, sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩

end Neutral

end RealPowers
