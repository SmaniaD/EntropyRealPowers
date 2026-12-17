import EntropyRealPowers.NeutralImplicit
import EntropyRealPowers.Attraction

/-!
# Dividing by the square of a spatial displacement

At a multiple zero we must factor an analytic expression in the displacement
`u` at a moving center. We prove the required division directly for the
expressions in this family. They are built out of addition, multiplication
and powers of absolute values away from zero.

For the power, divide its input by the constant term of the expansion.
The new input is one at `u = 0` for every nearby parameter. Two ordinary
divided differences with fixed base point one then give an analytic
quadratic remainder. This avoids any assumption about a formal quotient
of two-variable power series.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Neutral

variable {a ℓ : ℝ} {F G : ℝ × ℝ → ℝ}

/-- An exact local expression `A(c) + u B(c) + u² R(c,u)`, with all
coefficients analytic. Here `z.1` denotes the parameter and `z.2` the
displacement. -/
def Quadratic (F : ℝ × ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ (A B : ℝ → ℝ) (R : ℝ × ℝ → ℝ), AnalyticAt ℝ A a ∧ AnalyticAt ℝ B a ∧
    AnalyticAt ℝ R (a,0) ∧
    ∀ᶠ z in 𝓝 (a, (0 : ℝ)), F z = A z.1 + z.2 * B z.1 + z.2 ^ 2 * R z

theorem Quadratic.congr (h : Quadratic F a) (he : F =ᶠ[𝓝 (a,0)] G) :
    Quadratic G a := by
  obtain ⟨A, B, R, hA, hB, hR, h⟩ := h
  refine ⟨A, B, R, hA, hB, hR, ?_⟩
  filter_upwards [he, h] with z hz hz'
  exact hz.symm.trans hz'

theorem Quadratic.parameter {A : ℝ → ℝ} (h : AnalyticAt ℝ A a) :
    Quadratic (fun z ↦ A z.1) a :=
  ⟨A, fun _ ↦ 0, fun _ ↦ 0, h, analyticAt_const, analyticAt_const,
    Eventually.of_forall fun _ ↦ by simp⟩

theorem Quadratic.const (b : ℝ) : Quadratic (fun _ ↦ b) a :=
  Quadratic.parameter analyticAt_const

theorem Quadratic.displacement : Quadratic (fun z ↦ z.2) a :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, analyticAt_const, analyticAt_const,
    analyticAt_const, Eventually.of_forall fun _ ↦ by simp⟩

theorem Quadratic.add (hf : Quadratic F a) (hg : Quadratic G a) :
    Quadratic (fun z ↦ F z + G z) a := by
  obtain ⟨A, B, R, hA, hB, hR, h⟩ := hf
  obtain ⟨C, D, S, hC, hD, hS, h'⟩ := hg
  refine ⟨_, _, _, hA.add hC, hB.add hD, hR.add hS, ?_⟩
  filter_upwards [h, h'] with z hz hz'
  simp only [hz, hz', Pi.add_apply]
  ring

/-- Lift a function of the parameter to the parameter-displacement plane. -/
theorem parameter_analytic {A : ℝ → ℝ} (h : AnalyticAt ℝ A a) :
    AnalyticAt ℝ (fun z : ℝ × ℝ ↦ A z.1) (a,0) := h.comp_of_eq analyticAt_fst rfl

theorem Quadratic.mul (hf : Quadratic F a) (hg : Quadratic G a) :
    Quadratic (fun z ↦ F z * G z) a := by
  obtain ⟨A, B, R, hA, hB, hR, h⟩ := hf
  obtain ⟨C, D, S, hC, hD, hS, h'⟩ := hg
  have h₁ := (parameter_analytic hB).add (analyticAt_snd.mul hR)
  have h₂ := (parameter_analytic hD).add (analyticAt_snd.mul hS)
  refine ⟨_, _, _, hA.mul hC, (hA.mul hD).add (hB.mul hC),
    (((parameter_analytic hA).mul hS).add (hR.mul (parameter_analytic hC))).add
      (h₁.mul h₂), ?_⟩
  filter_upwards [h, h'] with z hz hz'
  simp only [hz, hz', Pi.mul_apply, Pi.add_apply]
  ring

/-- The two scalar divided differences used in the power calculation.
All identities include the base point itself. -/
theorem second_divided_difference {P : ℝ → ℝ} (hp : AnalyticAt ℝ P 1) :
    ∃ d : ℝ, ∃ E : ℝ → ℝ, AnalyticAt ℝ E 1 ∧
      ∀ t : ℝ, P t = P 1 + (t-1) * d + (t-1)^2 * E t := by
  obtain ⟨p, hp⟩ := hp
  refine ⟨dslope P 1 1, dslope (dslope P 1) 1,
    ⟨_, hp.dslope_fslope.dslope_fslope⟩, ?_⟩
  intro t
  have h := sub_smul_dslope P 1 t
  have h' := sub_smul_dslope (dslope P 1) 1 t
  simp only [smul_eq_mul] at h h'
  linear_combination -h - (t-1) * h'

/-- Recenter at one before taking a fixed real power. -/
theorem Quadratic.abs_rpow (hf : Quadratic F a) (h₀ : F (a,0) ≠ 0) (s : ℝ) :
    Quadratic (fun z ↦ |F z| ^ s) a := by
  obtain ⟨A, B, R, hA, hB, hR, h⟩ := hf
  have hA₀ : A a ≠ 0 := by simpa [h.self_of_nhds] using h₀
  let P : ℝ → ℝ := fun t ↦ |t| ^ s
  obtain ⟨d, E, hE, he⟩ := second_divided_difference (analyticAt_abs_rpow s one_ne_zero)
  let S : ℝ × ℝ → ℝ := fun z ↦ (B z.1 + z.2 * R z) / A z.1
  let T : ℝ × ℝ → ℝ := fun z ↦ 1 + z.2 * S z
  have hS : AnalyticAt ℝ S (a,0) :=
    ((parameter_analytic hB).add (analyticAt_snd.mul hR)).div (parameter_analytic hA) hA₀
  have hT : AnalyticAt ℝ T (a,0) := analyticAt_const.add (analyticAt_snd.mul hS)
  have hET : AnalyticAt ℝ (E ∘ T) (a,0) := hE.comp_of_eq hT (by simp [T])
  have hP : AnalyticAt ℝ (fun c ↦ P (A c)) a :=
    (analyticAt_abs_rpow s hA₀).comp hA
  have hQ : Quadratic (fun z ↦ P (T z)) a := by
    refine ⟨fun _ ↦ P 1, fun c ↦ (B c / A c) * d,
      fun z ↦ (R z / A z.1) * d + S z ^ 2 * E (T z), analyticAt_const,
      (hB.div hA hA₀).mul analyticAt_const,
      ((hR.div (parameter_analytic hA) hA₀).mul analyticAt_const).add ((hS.pow 2).mul hET), ?_⟩
    apply Eventually.of_forall
    intro z
    have hstep : T z - 1 = z.2 * S z := by simp [T]
    dsimp only [P]
    rw [he (T z), hstep]
    unfold S
    ring
  apply ((Quadratic.parameter hP).mul hQ).congr
  filter_upwards [h, (parameter_analytic hA).continuousAt.eventually_ne hA₀] with z hz hz'
  have hm : F z = A z.1 * T z := by
    rw [hz]
    dsimp [T, S] at *
    field_simp
    ring
  unfold P
  rw [hm, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

/-- Simultaneous induction for the orbit and its spatial derivative.
The moving center may be any analytic function whose orbit is regular
at the starting parameter. -/
theorem iterate_quadratic (hℓ : 1 < ℓ) {r : ℝ → ℝ} (hr : AnalyticAt ℝ r a)
    {n : ℕ} (hreg : ∀ i < n, (family ℓ a)^[i] (r a) ≠ 0) :
    Quadratic (fun z ↦ (family ℓ z.1)^[n] (r z.1 + z.2)) a ∧
      Quadratic (fun z ↦ deriv ((family ℓ z.1)^[n]) (r z.1 + z.2)) a := by
  induction n with
  | zero =>
    exact ⟨(Quadratic.parameter hr).add Quadratic.displacement, by
      simpa using (Quadratic.const (a := a) 1)⟩
  | succ n ih =>
    obtain ⟨hF, hD⟩ := ih (fun i hi ↦ hreg i (by omega))
    have h₀ : (family ℓ a)^[n] (r a + 0) ≠ 0 := by simpa using hreg n (Nat.lt_succ_self n)
    constructor
    · simp only [iterate_succ_apply']
      exact (hF.abs_rpow h₀ ℓ).add (Quadratic.parameter analyticAt_id)
    · simp only [deriv_iterate_succ (family_differentiable hℓ _), family_deriv hℓ]
      exact hD.mul (((Quadratic.const ℓ).mul (hF.abs_rpow h₀ (ℓ - 2))).mul hF)

/-- The local expression itself is analytic. -/
theorem Quadratic.analytic (h : Quadratic F a) : AnalyticAt ℝ F (a,0) := by
  obtain ⟨A, B, R, hA, hB, hR, h⟩ := h
  refine (((parameter_analytic hA).add (analyticAt_snd.mul (parameter_analytic hB))).add
    ((analyticAt_snd.pow 2).mul hR)).congr ?_
  exact EventuallyEq.symm h

/-- Identify the two coefficients of a one-variable expansion by ordinary
differentiation. The remainder may vary with the displacement. -/
theorem quadratic_coefficients {g R : ℝ → ℝ} {b d : ℝ} (hr : AnalyticAt ℝ R 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), g t = b + t * d + t ^ 2 * R t) :
    g 0 = b ∧ deriv g 0 = d ∧ deriv (deriv g) 0 = 2 * R 0 := by
  have hd : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t ↦ d + 2 * t * R t + t ^ 2 * deriv R t := by
    filter_upwards [hr.eventually_analyticAt, h.eventually_nhds] with t ht ht'
    have hu := hasDerivAt_id' t
    have he := (((hu.mul_const d).const_add b).fun_add
      ((hu.fun_pow 2).fun_mul ht.differentiableAt.hasDerivAt)).congr_of_eventuallyEq ht'
    simp only [he.deriv, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  refine ⟨by simpa using h.self_of_nhds, by simpa using hd.self_of_nhds, ?_⟩
  have hu := hasDerivAt_id' (0 : ℝ)
  have he := ((((hu.const_mul 2).fun_mul hr.differentiableAt.hasDerivAt).const_add d).fun_add
    ((hu.fun_pow 2).fun_mul hr.deriv.differentiableAt.hasDerivAt)).congr_of_eventuallyEq hd
  simpa using he.deriv

/-- If the first derivative vanishes along the entire center graph, the
linear term vanishes there. The coefficient of `u²` at the base point is
half of the second derivative. -/
theorem Quadratic.divide_square (h : Quadratic F a)
    (hzero : ∀ᶠ c in 𝓝 a, dx F (c,0) = 0) :
    ∃ R : ℝ × ℝ → ℝ, AnalyticAt ℝ R (a,0) ∧ dx (dx F) (a,0) = 2 * R (a,0) ∧
      ∀ᶠ z in 𝓝 (a, (0 : ℝ)), F z = F (z.1,0) + z.2 ^ 2 * R z := by
  obtain ⟨A, B, R, hA, hB, hR, h⟩ := h
  have hc : ContinuousAt (fun c ↦ (c, (0 : ℝ))) a := continuousAt_id.prodMk continuousAt_const
  have hcoeff : ∀ᶠ c in 𝓝 a,
      F (c,0) = A c ∧ dx F (c,0) = B c ∧ dx (dx F) (c,0) = 2 * R (c,0) := by
    filter_upwards [hc.eventually hR.eventually_analyticAt, hc.eventually h.eventually_nhds]
      with c h₁ h₂
    have ha : AnalyticAt ℝ (fun t : ℝ ↦ (c,t)) 0 := analyticAt_const.prod analyticAt_id
    exact quadratic_coefficients (g := fun t ↦ F (c,t)) (R := fun t ↦ R (c,t))
      (h₁.comp_of_eq ha rfl) (ha.continuousAt.eventually h₂)
  refine ⟨R, hR, hcoeff.self_of_nhds.2.2, ?_⟩
  have hf : ContinuousAt (fun z : ℝ × ℝ ↦ z.1) (a,0) := continuousAt_fst
  filter_upwards [h, hf.eventually hcoeff, hf.eventually hzero] with z hz hz' hz''
  rw [hz, ← hz'.2.1, hz'', hz'.1, mul_zero, add_zero]

end Neutral

end RealPowers
