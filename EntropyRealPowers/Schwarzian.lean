import EntropyRealPowers.ExpansionDefs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination

/-!
# Negative Schwarzian derivative

This file proves the two identities used in Sections 3 and 4. The Schwarzian
chain rule keeps the sign under composition. The second identity expresses
the curvature of the inverse square root of the absolute value of the
derivative. All smoothness assumptions are local. In particular the identities
apply to an iterate if its inputs avoid the critical point, even for orders
strictly between one and two.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {f g : ℝ → ℝ} {x : ℝ}

/-- The logarithmic derivative of the derivative, denoted by `N` in the text. -/
def nonlinearity (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv (deriv f) x / deriv f x

theorem nonlinearity_hasDerivAt (hf : ContDiffAt ℝ 3 f x) (hd : deriv f x ≠ 0) :
    HasDerivAt (nonlinearity f) (schwarzian f x + (nonlinearity f x) ^ 2 / 2) x := by
  have h₂ : ContDiffAt ℝ 2 (deriv f) x := hf.derivWithin (by norm_num)
  have h₁ : ContDiffAt ℝ 1 (deriv (deriv f)) x := h₂.derivWithin (by norm_num)
  convert! (h₁.differentiableAt one_ne_zero).hasDerivAt.div
    (h₂.differentiableAt (by norm_num)).hasDerivAt hd using 1
  simp only [schwarzian, nonlinearity]
  field_simp
  ring

/-- Differentiate the ordinary chain rule once, before forming the quotient. -/
theorem nonlinearity_comp (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g (f x))
    (hdf : deriv f x ≠ 0) (hdg : deriv g (f x) ≠ 0) :
    nonlinearity (g ∘ f) x = nonlinearity g (f x) * deriv f x + nonlinearity f x := by
  have df := hf.differentiableAt (by norm_num)
  have dg := hg.differentiableAt (by norm_num)
  have hf' : ContDiffAt ℝ 2 (deriv f) x := hf.derivWithin (by norm_num)
  have hg' : ContDiffAt ℝ 2 (deriv g) (f x) := hg.derivWithin (by norm_num)
  have h : deriv (g ∘ f) =ᶠ[𝓝 x] (deriv g ∘ f) * deriv f := by
    filter_upwards [hf.eventually (by norm_num),
      hf.continuousAt.eventually (hg.eventually (by norm_num))] with y hy hz
    exact deriv_comp y (hz.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  have h' := (((hg'.differentiableAt (by norm_num)).hasDerivAt.comp x df.hasDerivAt).mul
    (hf'.differentiableAt (by norm_num)).hasDerivAt)
  unfold nonlinearity
  rw [h.deriv_eq, h'.deriv, deriv_comp x dg df, comp_apply]
  field_simp

/-- In the chain rule for the Schwarzian the two mixed terms cancel. -/
theorem schwarzian_comp (hf : ContDiffAt ℝ 3 f x) (hg : ContDiffAt ℝ 3 g (f x))
    (hdf : deriv f x ≠ 0) (hdg : deriv g (f x) ≠ 0) :
    schwarzian (g ∘ f) x = schwarzian g (f x) * (deriv f x) ^ 2 + schwarzian f x := by
  have df := hf.differentiableAt (by norm_num)
  have dg := hg.differentiableAt (by norm_num)
  have hf' : ContDiffAt ℝ 2 (deriv f) x := hf.derivWithin (by norm_num)
  have hg' : ContDiffAt ℝ 2 (deriv g) (f x) := hg.derivWithin (by norm_num)
  have hd : deriv (g ∘ f) x ≠ 0 := by rw [deriv_comp x dg df]; exact mul_ne_zero hdg hdf
  have h : nonlinearity (g ∘ f) =ᶠ[𝓝 x] (nonlinearity g ∘ f) * deriv f + nonlinearity f := by
    filter_upwards [hf.eventually (by norm_num),
      hf.continuousAt.eventually (hg.eventually (by norm_num)),
      hf'.continuousAt.eventually_ne hdf,
      hf.continuousAt.eventually (hg'.continuousAt.eventually_ne hdg)] with y hy hz hy' hz'
    exact nonlinearity_comp hy hz hy' hz'
  have h' := (((nonlinearity_hasDerivAt hg hdg).comp x df.hasDerivAt).mul
    (hf'.differentiableAt (by norm_num)).hasDerivAt).add (nonlinearity_hasDerivAt hf hdf)
  have he := (nonlinearity_hasDerivAt (hg.comp x hf) hd).unique (h'.congr_of_eventuallyEq h)
  rw [nonlinearity_comp hf hg hdf hdg, comp_apply] at he
  have he' : nonlinearity f x * deriv f x = deriv (deriv f) x := div_mul_cancel₀ _ hdf
  rw [← he'] at he
  linear_combination he

/-- We write `|f'|^(-1/2)` as an exponential to avoid treating the two signs
of the derivative separately. In Mathlib the real logarithm is even. -/
def inverseRootDeriv (f : ℝ → ℝ) (x : ℝ) := Real.exp (-(Real.log (deriv f x)) / 2)

theorem inverseRootDeriv_eq (hd : deriv f x ≠ 0) :
    inverseRootDeriv f x = |deriv f x| ^ (-(1 / 2 : ℝ)) := by
  rw [inverseRootDeriv, Real.rpow_def_of_pos (abs_pos.mpr hd), Real.log_abs]
  congr 1
  ring

theorem inverseRootDeriv_hasDerivAt (hf : ContDiffAt ℝ 3 f x) (hd : deriv f x ≠ 0) :
    HasDerivAt (inverseRootDeriv f) (inverseRootDeriv f x * (-nonlinearity f x / 2)) x := by
  have h₂ : ContDiffAt ℝ 2 (deriv f) x := hf.derivWithin (by norm_num)
  exact (((h₂.differentiableAt (by norm_num)).hasDerivAt.log hd).neg.div_const _).exp

/-- Equation (3.2). This form also supplies continuity of the first derivative
at every regular point. -/
theorem inverseRootDeriv_second (hf : ContDiffAt ℝ 3 f x) (hd : deriv f x ≠ 0) :
    HasDerivAt (deriv (inverseRootDeriv f)) (-(inverseRootDeriv f x) * schwarzian f x / 2) x := by
  have h₂ : ContDiffAt ℝ 2 (deriv f) x := hf.derivWithin (by norm_num)
  have he : deriv (inverseRootDeriv f) =ᶠ[𝓝 x] inverseRootDeriv f *
      (fun t ↦ -nonlinearity f t / 2) := by
    filter_upwards [hf.eventually (by norm_num), h₂.continuousAt.eventually_ne hd] with y hy hy'
    exact (inverseRootDeriv_hasDerivAt hy hy').deriv
  have h := (inverseRootDeriv_hasDerivAt hf hd).mul
    ((nonlinearity_hasDerivAt hf hd).neg.div_const 2)
  convert h.congr_of_eventuallyEq he using 1
  simp only [Pi.neg_apply]
  ring

/-- A negative Schwarzian implies strict increase of the derivative of
`|f'|^(-1/2)` on a regular interval. -/
theorem inverseRootDeriv_strictMono {I : Set ℝ} (hI : Convex ℝ I)
    (h : ∀ z ∈ I, ContDiffAt ℝ 3 f z ∧ deriv f z ≠ 0 ∧ schwarzian f z < 0) :
    StrictMonoOn (deriv (inverseRootDeriv f)) I := by
  apply strictMonoOn_of_deriv_pos hI
  · exact fun z hz ↦ (inverseRootDeriv_second (h z hz).1 (h z hz).2.1).continuousAt.continuousWithinAt
  · intro z hz
    obtain ⟨hc, hd, hs⟩ := h z (interior_subset hz)
    rw [(inverseRootDeriv_second hc hd).deriv]
    exact half_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.exp_pos _)) hs)

/-- The mean value theorem in a form that does not prescribe an order
of the two endpoints. -/
theorem exists_deriv_between {y : ℝ} (hne : y ≠ x) (hc : ContinuousOn f (uIcc x y))
    (hd : DifferentiableOn ℝ f (uIoo x y)) :
    ∃ t ∈ uIoo x y, f y - f x = deriv f t * (y - x) := by
  rcases lt_or_gt_of_ne hne with hl | hr
  · rw [uIcc_of_ge hl.le] at hc
    rw [uIoo_of_gt hl] at hd ⊢
    obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f hl hc hd
    refine ⟨t, ht, ?_⟩
    linarith [(eq_div_iff (sub_pos.mpr hl).ne').mp ht']
  · rw [uIcc_of_le hr.le] at hc
    rw [uIoo_of_lt hr] at hd ⊢
    obtain ⟨t, ht, ht'⟩ := exists_deriv_eq_slope f hr hc hd
    exact ⟨t, ht, ((eq_div_iff (sub_pos.mpr hr).ne').mp ht').symm⟩

/-- Choose the side on which the tangent to `V = |f'|^(-1/2)` at `x`
is no smaller than `V x`. On that side the absolute derivative decreases
strictly from its value at `x`. We use this observation both to find a
critical point attracted to a cycle and to prove expansion. -/
theorem abs_deriv_lt_of_schwarzian {y : ℝ} (hne : y ≠ x)
    (h : ∀ z ∈ uIcc x y, ContDiffAt ℝ 3 f z ∧ deriv f z ≠ 0 ∧ schwarzian f z < 0)
    (hdir : 0 ≤ deriv (inverseRootDeriv f) x * (y - x)) : |deriv f y| < |deriv f x| := by
  have hV := fun z hz ↦ inverseRootDeriv_hasDerivAt (h z hz).1 (h z hz).2.1
  obtain ⟨t, ht, he⟩ := exists_deriv_between (f := inverseRootDeriv f) hne
    (fun z hz ↦ (hV z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hV z (uIoo_subset_uIcc_self hz)).differentiableAt.differentiableWithinAt)
  have hm := inverseRootDeriv_strictMono (convex_uIcc x y) h
  have ht' := uIoo_subset_uIcc_self ht
  have hgt : inverseRootDeriv f x < inverseRootDeriv f y := by
    rw [← sub_pos, he]
    refine lt_of_le_of_lt hdir ?_
    rcases lt_or_gt_of_ne hne with hl | hr
    · rw [uIoo_of_gt hl] at ht
      exact mul_lt_mul_of_neg_right (hm ht' left_mem_uIcc ht.2) (sub_neg.mpr hl)
    · rw [uIoo_of_lt hr] at ht
      exact mul_lt_mul_of_pos_right (hm left_mem_uIcc ht' ht.1) (sub_pos.mpr hr)
  apply (Real.log_lt_log_iff (abs_pos.mpr (h y right_mem_uIcc).2.1)
    (abs_pos.mpr (h x left_mem_uIcc).2.1)).mp
  rw [Real.log_abs, Real.log_abs]
  rw [inverseRootDeriv, inverseRootDeriv, Real.exp_lt_exp] at hgt
  linarith

/-- Regularity and the sign of the Schwarzian pass to an iterate. The
condition on the inputs involves exactly the first `n` points, including
the initial point. -/
theorem schwarzian_iterate_neg {n : ℕ} (hn : 0 < n)
    (h : ∀ i < n, ContDiffAt ℝ 3 f (f^[i] x) ∧ deriv f (f^[i] x) ≠ 0 ∧
      schwarzian f (f^[i] x) < 0) :
    ContDiffAt ℝ 3 (f^[n]) x ∧ deriv (f^[n]) x ≠ 0 ∧ schwarzian (f^[n]) x < 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hc, hd, hs⟩ := h n (Nat.lt_succ_self n)
    by_cases hn' : n = 0
    · subst n
      simpa using h 0 (by decide)
    obtain ⟨hc', hd', hs'⟩ := ih (Nat.pos_of_ne_zero hn') fun i hi ↦ h i (by omega)
    rw [iterate_succ']
    refine ⟨hc.comp x hc', ?_, ?_⟩
    · rw [deriv_comp x (hc.differentiableAt (by norm_num)) (hc'.differentiableAt (by norm_num))]
      exact mul_ne_zero hd hd'
    · rw [schwarzian_comp hc' hc hd' hd]
      exact add_neg (mul_neg_of_neg_of_pos hs (sq_pos_of_ne_zero hd')) hs'

section Powers

variable {ℓ : ℝ}

/-- The absolute value causes no loss of analyticity at a nonzero input. -/
theorem analyticAt_abs_rpow (ℓ : ℝ) (hx : x ≠ 0) :
    AnalyticAt ℝ (fun y : ℝ ↦ |y| ^ ℓ) x := by
  have ha : AnalyticAt ℝ (fun y : ℝ ↦ |y|) x := by
    rcases lt_or_gt_of_ne hx with hn | hp
    · refine (analyticAt_id.neg).congr ?_
      filter_upwards [gt_mem_nhds hn] with y hy
      exact (abs_of_neg hy).symm
    · refine analyticAt_id.congr ?_
      filter_upwards [lt_mem_nhds hp] with y hy
      exact (abs_of_pos hy).symm
  refine ((ha.log (abs_pos.mpr hx)).mul (analyticAt_const (v := ℓ))).rexp.congr ?_
  filter_upwards [continuousAt_id.eventually_ne hx] with y hy
  exact (Real.rpow_def_of_pos (abs_pos.mpr hy) ℓ).symm

theorem family_analyticAt (ℓ c : ℝ) (hx : x ≠ 0) : AnalyticAt ℝ (family ℓ c) x :=
  (analyticAt_abs_rpow ℓ hx).add analyticAt_const

theorem T_analyticAt (ℓ c : ℝ) (hx : x ≠ -c) : AnalyticAt ℝ (T ℓ c) x :=
  (analyticAt_abs_rpow ℓ (show x + c ≠ 0 from mt eq_neg_of_add_eq_zero_left hx)).comp
    (f := fun y ↦ y + c) (analyticAt_id.add analyticAt_const)

/-- A logarithm treats both monotonicity intervals at once. -/
theorem family_nonlinearity (hℓ : 1 < ℓ) (c : ℝ) (hx : x ≠ 0) :
    nonlinearity (family ℓ c) x = (ℓ - 1) / x := by
  have hf : ContDiffAt ℝ 2 (family ℓ c) x := (family_analyticAt ℓ c hx).contDiffAt
  have hd : ContDiffAt ℝ 1 (deriv (family ℓ c)) x := hf.derivWithin (by norm_num)
  have hlog : (fun y ↦ Real.log (deriv (family ℓ c) y)) =ᶠ[𝓝 x]
      fun y ↦ Real.log ℓ + (ℓ - 1) * Real.log y := by
    filter_upwards [continuousAt_id.eventually_ne hx] with y hy
    change y ≠ 0 at hy
    have h₁ := (order_pos hℓ).ne'
    have h₂ := (Real.rpow_pos_of_pos (abs_pos.mpr hy) (ℓ - 2)).ne'
    rw [family_deriv hℓ, Real.log_mul (mul_ne_zero h₁ h₂) hy, Real.log_mul h₁ h₂,
      Real.log_rpow (abs_pos.mpr hy), Real.log_abs]
    ring
  have he := ((hd.differentiableAt one_ne_zero).hasDerivAt.log (family_deriv_ne hℓ c hx)).unique
    ((((hasDerivAt_id' x).log hx).const_mul (ℓ - 1)).const_add (Real.log ℓ)
      |>.congr_of_eventuallyEq hlog)
  unfold nonlinearity
  rw [he]
  ring

theorem family_schwarzian (hℓ : 1 < ℓ) (c : ℝ) (hx : x ≠ 0) :
    schwarzian (family ℓ c) x = (1 - ℓ ^ 2) / (2 * x ^ 2) := by
  have hf : ContDiffAt ℝ 3 (family ℓ c) x := (family_analyticAt ℓ c hx).contDiffAt
  have he : nonlinearity (family ℓ c) =ᶠ[𝓝 x] (fun y ↦ (ℓ - 1) / y) := by
    filter_upwards [continuousAt_id.eventually_ne hx] with y hy
    exact family_nonlinearity hℓ c hy
  have hd := (nonlinearity_hasDerivAt hf (family_deriv_ne hℓ c hx)).unique
    (((hasDerivAt_const x (ℓ - 1)).div (hasDerivAt_id' x) hx).congr_of_eventuallyEq he)
  rw [family_nonlinearity hℓ c hx] at hd
  rw [eq_sub_of_add_eq hd]
  field_simp
  ring

theorem family_schwarzian_neg (hℓ : 1 < ℓ) (c : ℝ) (hx : x ≠ 0) :
    schwarzian (family ℓ c) x < 0 := by
  rw [family_schwarzian hℓ c hx]
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

theorem T_schwarzian_neg (hℓ : 1 < ℓ) (c : ℝ) (hx : x ≠ -c) :
    schwarzian (T ℓ c) x < 0 := by
  let u : ℝ → ℝ := fun y ↦ y + c
  have hux : u x ≠ 0 := mt eq_neg_of_add_eq_zero_left hx
  have hd : deriv u = fun _ ↦ 1 := funext fun y ↦ ((hasDerivAt_id' y).add_const c).deriv
  have hu : ContDiffAt ℝ 3 u x := contDiffAt_id.add contDiffAt_const
  have hT : T ℓ c = family ℓ 0 ∘ u := by ext; simp [T, family, u]
  have hs : schwarzian u x = 0 := by simp [schwarzian, hd]
  rw [hT, schwarzian_comp hu (family_analyticAt ℓ 0 hux).contDiffAt (by rw [hd]; exact one_ne_zero)
    (family_deriv_ne hℓ 0 hux), hd, hs]
  simpa using family_schwarzian_neg hℓ 0 hux

end Powers

end RealPowers
