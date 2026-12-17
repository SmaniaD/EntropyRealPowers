import EntropyRealPowers.NeutralQuadratic

/-!
# Coordinates at a triple zero

When the first two spatial derivatives of an equation vanish, its critical
points need not form a single graph. Here the third derivative is negative.
We first solve the equation for the second derivative, then center at that
solution. In a new spatial coordinate `s`, the first derivative is exactly
`A(c) - s²`. Both coordinate changes are analytic near the point in question.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Neutral

variable {F H : ℝ × ℝ → ℝ} {r : ℝ → ℝ} {a x : ℝ}

/-- Analyticity of the positive square root, used also for single-variable
power series. -/
theorem sqrt_analytic {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ Real.sqrt t := by
  refine (analyticAt_abs_rpow (1/2) ht.ne').congr ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [abs_of_pos hu, Real.sqrt_eq_rpow]

/-- Translate the spatial coordinate by a parameter-dependent function. -/
def shift (F : ℝ × ℝ → ℝ) (r : ℝ → ℝ) (z : ℝ × ℝ) := F (z.1, r z.1 + z.2)

theorem dx_shift (F : ℝ × ℝ → ℝ) (r : ℝ → ℝ) : dx (shift F r) = shift (dx F) r := by
  funext z
  exact deriv_comp_const_add (fun y ↦ F (z.1,y)) (r z.1) z.2

/-- Centering at a zero of the second derivative removes the linear term.
The minus sign makes the quadratic coefficient positive. -/
theorem centered_factorization
    (hf : AnalyticAt ℝ F (a,x)) (h₁ : dx F (a,x) = 0)
    (h₂ : dx (dx F) (a,x) = 0) (h₃ : dx (dx (dx F)) (a,x) < 0)
    (hq : ∀ r : ℝ → ℝ, AnalyticAt ℝ r a → r a = x → Quadratic (shift (dx F) r) a) :
    ∃ (r A : ℝ → ℝ) (B : ℝ × ℝ → ℝ),
      AnalyticAt ℝ r a ∧ r a = x ∧ AnalyticAt ℝ A a ∧ A a = 0 ∧
      AnalyticAt ℝ B (a,0) ∧ 0 < B (a,0) ∧
      ∀ᶠ z in 𝓝 (a, (0 : ℝ)), dx F (z.1, r z.1 + z.2) = A z.1 - z.2 ^ 2 * B z := by
  obtain ⟨r, hr, hr', h0, _⟩ :=
    analytic_implicit (dx_analytic (dx_analytic hf)) h₂ h₃.ne
  have hh : ∀ᶠ c in 𝓝 a, dx (shift (dx F) r) (c,0) = 0 := by
    simpa only [dx_shift, shift, add_zero] using h0
  obtain ⟨R, hR, he, h⟩ := (hq r hr hr').divide_square hh
  simp only [dx_shift, shift, add_zero, hr'] at he
  let A : ℝ → ℝ := fun c ↦ dx F (c, r c)
  have hA : AnalyticAt ℝ A a :=
    (dx_analytic hf).comp_of_eq (analyticAt_id.prod hr) (by simp [hr'])
  refine ⟨r, A, -R, hr, hr', hA, by simp [A, hr', h₁], hR.neg, ?_, ?_⟩
  · simp only [Pi.neg_apply]
    linarith
  · filter_upwards [h] with z hz
    simpa only [A, shift, add_zero, Pi.neg_apply, mul_neg, sub_neg_eq_add] using hz

/-- At a regular point of the equation in the second derivative we obtain
local coordinates `s = S(c,x)` and `x = X(c,s)`. -/
structure Chart (F : ℝ × ℝ → ℝ) (a x : ℝ) where
  A : ℝ → ℝ
  X : ℝ × ℝ → ℝ
  S : ℝ × ℝ → ℝ
  analytic_A : AnalyticAt ℝ A a
  analytic_X : AnalyticAt ℝ X (a,0)
  analytic_S : AnalyticAt ℝ S (a,x)
  center_A : A a = 0
  center_X : X (a,0) = x
  center_S : S (a,x) = 0
  left_inv : ∀ᶠ z in 𝓝 (a,x), X (z.1, S z) = z.2
  right_inv : ∀ᶠ w in 𝓝 (a, (0 : ℝ)), S (w.1, X w) = w.2
  equation : ∀ᶠ w in 𝓝 (a, (0 : ℝ)), dx F (w.1, X w) = A w.1 - w.2 ^ 2

/-- Replace the displacement `u` by `u √B`. Its derivative in `u` is
positive at the center, so the scalar analytic inverse applies. -/
theorem exists_chart (hf : AnalyticAt ℝ F (a,x)) (h₁ : dx F (a,x) = 0)
    (h₂ : dx (dx F) (a,x) = 0) (h₃ : dx (dx (dx F)) (a,x) < 0)
    (hq : ∀ r : ℝ → ℝ, AnalyticAt ℝ r a → r a = x → Quadratic (shift (dx F) r) a) :
    Nonempty (Chart F a x) := by
  obtain ⟨r, A, B, hr, hr', hA, hA', hB, hb, he⟩ :=
    centered_factorization hf h₁ h₂ h₃ hq
  let H : ℝ × ℝ → ℝ := fun z ↦ z.2 * Real.sqrt (B z)
  have hroot : AnalyticAt ℝ (fun z ↦ Real.sqrt (B z)) (a,0) := (sqrt_analytic hb).comp hB
  have hH : AnalyticAt ℝ H (a,0) := analyticAt_snd.mul hroot
  have hH₀ : H (a,0) = 0 := by simp [H]
  have hd : dx H (a,0) ≠ 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).fun_mul (dx_hasDerivAt hroot)).deriv
    unfold dx H
    rw [h]
    simpa using (Real.sqrt_pos_of_pos hb).ne'
  obtain ⟨R, hR, hR₀, hright, hleft⟩ := vertical_inverse hH hd
  rw [hH₀] at hR hR₀ hright
  let X : ℝ × ℝ → ℝ := fun w ↦ r w.1 + R w
  let u : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, z.2 - r z.1)
  let S : ℝ × ℝ → ℝ := H ∘ u
  have hu : AnalyticAt ℝ u (a,x) :=
    analyticAt_fst.prod (analyticAt_snd.sub (hr.comp_of_eq analyticAt_fst rfl))
  have hu₀ : u (a,x) = (a,0) := by simp [u, hr']
  have hu' : Tendsto u (𝓝 (a,x)) (𝓝 (a, (0 : ℝ))) := hu₀ ▸ hu.continuousAt.tendsto
  have hv : Tendsto (fun w ↦ (w.1, R w)) (𝓝 (a, (0 : ℝ))) (𝓝 (a, (0 : ℝ))) := by
    have ht := (analyticAt_fst.prod hR).continuousAt.tendsto
    simpa only [hR₀] using ht
  refine ⟨⟨A, X, S, hA, (parameter_analytic hr).add hR, hH.comp_of_eq hu hu₀,
    hA', by simp [X, hr', hR₀], by simp [S, hu₀, hH₀], ?_, ?_, ?_⟩⟩
  · filter_upwards [hu'.eventually hleft] with z hz
    change R (z.1, S z) = z.2 - r z.1 at hz
    dsimp only [X]
    rw [hz, add_sub_cancel]
  · filter_upwards [hright] with w hw
    simpa only [S, u, X, comp_apply, add_sub_cancel_left] using hw
  · have hpos := (continuousAt_const.eventually_lt hB.continuousAt hb)
    filter_upwards [hv.eventually he, hright, hv.eventually hpos] with w hw hw' hp
    change dx F (w.1, X w) = A w.1 - R w ^ 2 * B (w.1,R w) at hw
    rw [hw]
    have he' := congrArg (fun t : ℝ ↦ t ^ 2) hw'
    simp only [H, mul_pow, Real.sq_sqrt hp.le] at he'
    rw [he']

/-- Two distinct double zeros would give three zeros of the first
derivative, then two of the second and one of the third. -/
theorem no_two_double {c l u : ℝ} (hlu : l < u)
    (hreg : ∀ y ∈ Icc l u, AnalyticAt ℝ F (c,y) ∧ dx (dx (dx F)) (c,y) ≠ 0)
    (hl : F (c,l) = 0) (hl' : dx F (c,l) = 0)
    (hu : F (c,u) = 0) (hu' : dx F (c,u) = 0) : False := by
  have hc : ContinuousOn (fun y ↦ F (c,y)) (Icc l u) :=
    fun y hy ↦ (dx_hasDerivAt (hreg y hy).1).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (fun y ↦ dx F (c,y)) (Icc l u) :=
    fun y hy ↦ (dx_hasDerivAt (dx_analytic (hreg y hy).1)).continuousAt.continuousWithinAt
  have hc'' : ContinuousOn (fun y ↦ dx (dx F) (c,y)) (Icc l u) :=
    fun y hy ↦ (dx_hasDerivAt (dx_analytic (dx_analytic (hreg y hy).1))).continuousAt.continuousWithinAt
  obtain ⟨v, hv, hv'⟩ := exists_deriv_eq_zero hlu hc (hl.trans hu.symm)
  change dx F (c,v) = 0 at hv'
  obtain ⟨p, hp, hp'⟩ := exists_deriv_eq_zero hv.1
    (hc'.mono (Icc_subset_Icc le_rfl hv.2.le)) (hl'.trans hv'.symm)
  obtain ⟨q, hq, hq'⟩ := exists_deriv_eq_zero hv.2
    (hc'.mono (Icc_subset_Icc hv.1.le le_rfl)) (hv'.trans hu'.symm)
  obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_zero (hp.2.trans hq.1)
    (hc''.mono (Icc_subset_Icc hp.1.le hq.2.le)) (hp'.trans hq'.symm)
  exact (hreg z ⟨hp.1.le.trans hz.1.le, hz.2.le.trans hq.2.le⟩).2 hz'

/-- Reflect the second coordinate in the new chart. -/
def reflect (w : ℝ × ℝ) : ℝ × ℝ := (w.1, -w.2)

theorem reflect_tendsto (a : ℝ) :
    Tendsto reflect (𝓝 (a,0)) (𝓝 (a,0)) := by
  have h : Continuous reflect := continuous_fst.prodMk continuous_snd.neg
  simpa only [reflect, neg_zero] using (h.tendsto (a,0))

/-- The equation after the change of spatial variable. -/
def Chart.equationIn (C : Chart F a x) (w : ℝ × ℝ) := F (w.1, C.X w)

theorem Chart.analytic_equationIn (C : Chart F a x) (hf : AnalyticAt ℝ F (a,x)) :
    AnalyticAt ℝ C.equationIn (a,0) :=
  hf.comp_of_eq (analyticAt_fst.prod C.analytic_X) (by simp [C.center_X])

/-- The two possible signs of the square root cannot both give a double
zero at the same parameter except at the center `s = 0`. -/
theorem Chart.unique_sign (C : Chart F a x) (hf : AnalyticAt ℝ F (a,x))
    (h₃ : dx (dx (dx F)) (a,x) < 0) :
    ∀ᶠ w in 𝓝 (a, (0 : ℝ)), C.A w.1 = w.2 ^ 2 → C.equationIn w = 0 →
      C.equationIn (reflect w) = 0 → w.2 = 0 := by
  have hreg := hf.eventually_analyticAt.and
    ((dx_analytic (dx_analytic (dx_analytic hf))).continuousAt.eventually_ne h₃.ne)
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp hreg
  obtain ⟨l, u, hx, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hinside : ∀ᶠ w in 𝓝 (a, (0 : ℝ)), C.X w ∈ Ioo l u :=
    C.analytic_X.continuousAt.eventually (isOpen_Ioo.eventually_mem (C.center_X.symm ▸ hx))
  have hboth := (C.right_inv.and C.equation).and hinside
  filter_upwards [hboth, (reflect_tendsto a).eventually hboth,
    (continuous_fst.tendsto (a,(0 : ℝ))).eventually (eventually_mem_set.mpr hU)]
    with w h h' hw hA hF hF'
  have he : dx F (w.1, C.X w) = 0 := by rw [h.1.2, hA, sub_self]
  have he' : dx F (w.1, C.X (reflect w)) = 0 := by
    simpa only [reflect, hA, neg_sq, sub_self] using h'.1.2
  have hlocal (p q : ℝ) (hp : p ∈ Ioo l u) (hq : q ∈ Ioo l u) (y : ℝ) (hy : y ∈ Icc p q) :
      AnalyticAt ℝ F (w.1,y) ∧ dx (dx (dx F)) (w.1,y) ≠ 0 :=
    hsub (show (w.1, y) ∈ U ×ˢ V from
      ⟨hw, hI ⟨hp.1.trans_le hy.1, hy.2.trans_lt hq.2⟩⟩)
  rcases lt_trichotomy (C.X w) (C.X (reflect w)) with hlt | heq | hgt
  · exact (no_two_double hlt (hlocal _ _ h.2 h'.2) hF he hF' he').elim
  · have h₁ : C.S (w.1, C.X w) = w.2 := h.1.1
    have h₂ : C.S (w.1, C.X (reflect w)) = -w.2 := h'.1.1
    rw [heq, h₂] at h₁
    linarith
  · exact (no_two_double hgt (hlocal _ _ h'.2 h.2) hF' he' hF he).elim

end Neutral

end RealPowers
