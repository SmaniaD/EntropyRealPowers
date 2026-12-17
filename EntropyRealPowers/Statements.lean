import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Dynamics.TopologicalEntropy.Subset
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The four theorems with the definitions written out

A reader can check the meaning of each statement here without opening
the files in which the objects of the proof are defined. The statements
use just the real power, iterates, derivatives and the notions of topology
and dynamics in Mathlib. In particular the parameter sets in Theorem 1.2
and the function being differentiated in Theorem 1.4 are given explicitly.

This file imports only Mathlib. Each definition is a proposition including
all of its quantifiers and hypotheses. The proofs of these exact propositions
are in `EntropyRealPowers.StatementProofs`.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers.Statements

/-- Theorem 1.1. We count maximal intervals of strict monotonicity of
the iterate. For a nonempty set of bounded orbits the entropy here is
Mathlib's cover entropy. The maximum sets the value on the empty set
equal to zero. -/
def Theorem1_1 : Prop :=
  ∀ {ℓ : ℝ}, 1 < ℓ →
    let f (c x : ℝ) := |x| ^ ℓ + c
    let K (c : ℝ) := {x : ℝ | ∃ R, ∀ n : ℕ, |(f c)^[n] x| ≤ R}
    let h (c : ℝ) := max 0 (Dynamics.coverEntropy (f c) (K c))
    let a := (2 : ℝ) ^ (ℓ-1)⁻¹
    let b := (1-ℓ⁻¹) * ℓ ^ (-(ℓ-1)⁻¹)
    let L (c : ℝ) (n : ℕ) :=
      {J : Set ℝ | Maximal (fun I : Set ℝ ↦ I ⊆ K c ∧ I.OrdConnected ∧
        (StrictMonoOn ((f c)^[n]) I ∨ StrictAntiOn ((f c)^[n]) I)) J}.ncard
    (∀ c₁ c₂ : ℝ, c₁ < c₂ → h c₂ ≤ h c₁) ∧
    (∀ c ≤ -a, h c = ↑(Real.log 2)) ∧
    (∀ c ≥ (-1 : ℝ), h c = 0) ∧
    (∀ n : ℕ, 0 < n → AntitoneOn (fun c ↦ L c n) (Icc (-a) b))

/-- Theorem 1.2. We take the distance to the whole periodic orbit.
The constants in the expansion estimate are chosen after the parameter
and before the initial point and the number of iterations. -/
def Theorem1_2 : Prop :=
  ∀ {ℓ : ℝ}, 1 < ℓ →
    let f (c x : ℝ) := |x| ^ ℓ + c
    let K (c : ℝ) := {x : ℝ | ∃ R, ∀ n : ℕ, |(f c)^[n] x| ≤ R}
    let J := Icc (-((2 : ℝ) ^ (ℓ-1)⁻¹)) ((1-ℓ⁻¹) * ℓ ^ (-(ℓ-1)⁻¹))
    let attracts (c p : ℝ) (n : ℕ) :=
      0 < n ∧ (f c)^[n] p = p ∧ |deriv ((f c)^[n]) p| < 1
    let B (c p : ℝ) := {x : ℝ | Tendsto (fun n : ℕ ↦
      Metric.infDist ((f c)^[n] x) (range (fun i : ℕ ↦ (f c)^[i] p))) atTop (𝓝 0)}
    let A := {c : ℝ | ∃ p n, attracts c p n ∧ 0 ∈ B c p}
    let E := {c : ℝ | Tendsto (fun n : ℕ ↦ (f c)^[n] 0) atTop atTop}
    let expands (c : ℝ) (Y : Set ℝ) :=
      ∃ a r : ℝ, 0 < a ∧ 1 < r ∧ ∀ x ∈ Y, ∀ n : ℕ, 0 < n →
        a * r^n ≤ |deriv ((f c)^[n]) x|
    IsOpen {c : J | (c : ℝ) ∈ A} ∧ Dense {c : J | (c : ℝ) ∈ A} ∧
    IsOpen (A ∪ E) ∧ Dense (A ∪ E) ∧
    (∀ c p n, attracts c p n → expands c (K c \ B c p)) ∧
    (∀ c ∈ E, expands c (K c))

/-- Theorem 1.3. Positive period excludes the value zero assigned by
`minimalPeriod` to a nonperiodic point. -/
def Theorem1_3 : Prop :=
  ∀ {ℓ : ℝ}, 1 < ℓ → ∀ (c : ℝ) (n : ℕ), 0 < n →
    let f (u x : ℝ) := |x| ^ ℓ + u
    let Q (t : ℝ) := ∑ j ∈ Finset.range n, t^j / deriv ((f c)^[j]) c
    minimalPeriod (f c) 0 = n →
      (∀ j < n, deriv ((f c)^[j]) c ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < Q t) ∧
      deriv (fun u ↦ (f u)^[n] 0) c / deriv ((f c)^[n-1]) c = Q 1

/-- Theorem 1.4. The base parameter and the depth are fixed. The
analytic function x is defined on a neighborhood of the base parameter
and uniqueness means equality on some neighborhood. We differentiate
the power of the distance x(c) − c with respect to c. -/
def Theorem1_4 : Prop :=
  ∀ {ℓ : ℝ}, 1 < ℓ → ∀ c₀ : ℝ,
    let f (c x : ℝ) := |x| ^ ℓ + c
    let T (s : ℝ) := |s+c₀| ^ ℓ
    let a := (2 : ℝ) ^ (ℓ-1)⁻¹
    let η := min ℓ⁻¹ (1-ℓ⁻¹) / 2
    let pair (s : ℝ) (d : ℕ) :=
      0 < s ∧ s < (-c₀)^ℓ ∧ 0 < d ∧ T^[d] s = 0 ∧
      ∀ i, 0 < i → i < d → s < T^[i] s
    c₀ ∈ Ioo (-a) (-1) →
    (∀ p : ℝ, ∀ n : ℕ, 0 < n → (f c₀)^[n] p = p →
      1 < |deriv ((f c₀)^[n]) p|) →
    (∀ ε : ℝ, 0 < ε → ∃ s d, pair s d ∧ s < ε) ∧
    ∀ s₀ d, pair s₀ d → ∃ x : ℝ → ℝ,
      AnalyticAt ℝ x c₀ ∧ x c₀ = c₀+s₀ ∧
      (∀ᶠ c in 𝓝 c₀, (f c)^[d-1] (x c) = 0) ∧
      (∀ y : ℝ → ℝ, ContinuousAt y c₀ → y c₀ = c₀+s₀ →
        (∀ᶠ c in 𝓝 c₀, (f c)^[d-1] (y c) = 0) → y =ᶠ[𝓝 c₀] x) ∧
      η / (2*a^ℓ) ≤ -deriv (fun c ↦ (x c - c)^η) c₀

end RealPowers.Statements
