import EntropyRealPowers.AnalyticResults
import EntropyRealPowers.DensityPeriods

/-!
# The local function s(c) of Theorem 1.4

At the base parameter `c₀`, choose a distance `s₀` and a depth `d`. Keep
the signs of the original orbit of `s₀ + c₀` up to its first visit to zero.
The last step in the translated coordinate has derivative zero. We omit
that step and solve for the original preimage by the preceding signs.

The function `movingDistance ℓ c₀ s₀ d` takes a **new** parameter `c`.
It may be evaluated at any real number, but asserts a continuation only
in the neighborhood where the signs are admissible.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- A representative of the distance for the chosen base parameter and pair.
The word is computed once, at the base parameter. -/
def movingDistance (ℓ c₀ s₀ : ℝ) (d : ℕ) : ℝ → ℝ :=
  branchDist ℓ (itinerary (family ℓ c₀) (s₀ + c₀) (d-1))

variable {ℓ c₀ s₀ : ℝ} {d : ℕ}

/-- All evaluations and derivatives below use this same local branch. -/
theorem Preimage.distance_spec (hp : Preimage ℓ c₀ s₀ d) (hℓ : 1 < ℓ) :
    movingDistance ℓ c₀ s₀ d c₀ = s₀ ∧
    AnalyticAt ℝ (movingDistance ℓ c₀ s₀ d) c₀ ∧
    (∀ᶠ c in 𝓝 c₀, Preimage ℓ c (movingDistance ℓ c₀ s₀ d c) d) ∧
    Continues ℓ c₀ s₀ d (fun c ↦ movingDistance ℓ c₀ s₀ d c + c) := by
  cases d with
  | zero => exact (Nat.lt_irrefl _ hp.time_pos).elim
  | succ n =>
    let w := itinerary (family ℓ c₀) (s₀+c₀) n
    have hw : w.length = n := itinerary_length _ _ _
    obtain ⟨ha, he⟩ := (hp.firstHit hℓ).inverse hℓ
    have hs : branchDist ℓ w c₀ = s₀ := by
      rw [branchDist, show invF ℓ c₀ w 0 = s₀+c₀ from he, add_sub_cancel_right]
    have hb : Preimage ℓ c₀ (branchDist ℓ w c₀) (w.length+1) := by rwa [hs, hw]
    have hl := ha.local_pair hb hℓ
    have hh := ha.local_hit hℓ
    rw [itinerary_length] at hl hh
    refine ⟨hs, ha.dist_analytic, hl, ⟨congrArg (· + c₀) hs,
      ha.dist_analytic.continuousAt.add continuousAt_id, ?_⟩⟩
    simpa only [movingDistance, Nat.add_sub_cancel, branchDist, sub_add_cancel] using hh

/-- Uniqueness means equality on some neighborhood. Any continuous
choice of the preimage has the same distance there. -/
theorem Continues.distance_eq {x : ℝ → ℝ} (hx : Continues ℓ c₀ s₀ d x)
    (hp : Preimage ℓ c₀ s₀ d) (hℓ : 1 < ℓ) :
    (fun c ↦ x c - c) =ᶠ[𝓝 c₀] movingDistance ℓ c₀ s₀ d := by
  filter_upwards [hx.eq_formula hp hℓ] with c hc
  exact congrArg (· - c) hc

/-- Equation (1.8). The sum stops before the critical step, and thus
contains only reciprocals of nonzero spatial derivatives. -/
theorem Preimage.distance_deriv (hp : Preimage ℓ c₀ s₀ d) (hℓ : 1 < ℓ) :
    HasDerivAt (movingDistance ℓ c₀ s₀ d)
      (-(∑ j ∈ Finset.range d, 1 / deriv ((T ℓ c₀)^[j]) s₀)) c₀ := by
  have hx := (hp.distance_spec hℓ).2.2.2
  simpa only [C, P, one_pow, div_eq_mul_inv, add_sub_cancel_right] using hx.velocity hp hℓ

/-- Theorem 1.4 in the notation of the manuscript. We need repulsion
only for the least period of each periodic point at the base parameter.
No restriction on the cycles at neighboring parameters enters the bound. -/
theorem preimage_speed_at_parameter (hℓ : 1 < ℓ)
    (hc : -aStar ℓ < c₀) (hc' : c₀ < -1)
    (hr : ∀ p : ℝ, 0 < minimalPeriod (family ℓ c₀) p →
      1 < |deriv ((family ℓ c₀)^[minimalPeriod (family ℓ c₀) p]) p|) :
    (∀ ε : ℝ, 0 < ε → ∃ s₀ d, Preimage ℓ c₀ s₀ d ∧ s₀ < ε) ∧
    ∀ s₀ d, Preimage ℓ c₀ s₀ d →
      eta ℓ / (2 * aStar ℓ ^ ℓ) ≤ -deriv (fun c ↦ movingDistance ℓ c₀ s₀ d c ^ eta ℓ) c₀ := by
  have h := speed_of_preimages hℓ c₀ ⟨hc, hc'⟩
    ((repelling_iff_least (family_differentiable hℓ c₀)).mpr hr)
  refine ⟨h.1, ?_⟩
  intro s₀ d hp
  simpa only [add_sub_cancel_right] using h.2 s₀ d hp _ (hp.distance_spec hℓ).2.2.2

end RealPowers
