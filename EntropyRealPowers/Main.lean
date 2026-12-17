import EntropyRealPowers.CriticalPeriod
import EntropyRealPowers.MovingPreimage
import EntropyRealPowers.Entropy
import EntropyRealPowers.Density

/-!
# Entropy and hyperbolicity for every real critical order greater than one

The analytic proof gives two estimates. At a periodic critical point we use
positive transversality to continue the finite lists of signs to the left.
This gives the comparison of lap counts. In an interval of parameters where
all cycles repel except at countably many parameters, the speed estimate
forces a collision with the critical value. This gives the density argument.

We state the two results on the original parameter line, with the critical
value as parameter. Both statements have just one hypothesis, `1 < ℓ`.
To read the statements using only Mathlib, see `Theorem1_1` and `Theorem1_2`
in `Statements.lean`. Their proofs in `StatementProofs.lean` use the same
analytic estimates directly.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ : ℝ}

/-- Proposition 2.1 after applying Theorem 1.3. A finite list is
recorded in forward order. Each of its entries specifies the sign
at a point which is nonzero by the first hit condition. -/
theorem persistence_of_signs (hℓ : 1 < ℓ) {c₁ c₂ x : ℝ} {m : ℕ}
    (hle : c₁ ≤ c₂) (h : FirstHit (family ℓ c₂) x m) :
    ∃ y, FirstHit (family ℓ c₁) y m ∧
      ∀ i < m, ((family ℓ c₂)^[i] x < 0 ↔ (family ℓ c₁)^[i] y < 0) :=
  persist_signs hℓ (transversality hℓ) hle h

/-- Theorem 1.1. The bounded set can change with the parameter. The last
assertion concerns precisely those parameters for which it is an interval. -/
theorem monotonicity_of_entropy (hℓ : 1 < ℓ) :
    Antitone (entropy ℓ) ∧
    (∀ c ≤ -aStar ℓ, entropy ℓ c = ↑(Real.log 2)) ∧
    (∀ c ≥ (-1 : ℝ), entropy ℓ c = 0) ∧
    (∀ n : ℕ, 0 < n → AntitoneOn (fun c ↦ lapCount (family ℓ c) (K ℓ c) n)
      (Icc (-aStar ℓ) (cPlus ℓ))) :=
  monotonicity_of_entropy_of_transversality hℓ (transversality hℓ)

/-- The comparison on the entire real line. -/
theorem entropy_antitone (hℓ : 1 < ℓ) : Antitone (entropy ℓ) :=
  (monotonicity_of_entropy hℓ).1

/-- Each such interval contains a parameter with a periodic critical
point. We use small preimages to force the collision before reaching the
right endpoint of the interval. -/
theorem periodic_in_intervals (hℓ : 1 < ℓ) : PeriodicInIntervals ℓ :=
  (speed_of_preimages hℓ).periodicInIntervals hℓ

/-- Theorem 1.2. This includes relative openness and density of attraction
in the connectedness interval and uniform expansion outside the basin,
or on all bounded orbits in the case of escape. -/
theorem density_of_hyperbolicity (hℓ : 1 < ℓ) : DensityOfHyperbolicity ℓ :=
  density_of_hyperbolicity_of_periodicInIntervals hℓ (periodic_in_intervals hℓ)

/-- The parameter line includes the two open ranges of escape. -/
theorem hyperbolic_open_dense (hℓ : 1 < ℓ) :
    IsOpen {c | Hyperbolic ℓ c} ∧ Dense {c | Hyperbolic ℓ c} :=
  ⟨(density_of_hyperbolicity hℓ).hyperbolic_open,
    (density_of_hyperbolicity hℓ).hyperbolic_dense⟩

/-- The closure is taken in the real line, so the equality also locates
both endpoints of the parameter interval. -/
theorem closure_attracting_parameters (hℓ : 1 < ℓ) :
    closure {c | AttractingParameter ℓ c} = Icc (-aStar ℓ) (cPlus ℓ) :=
  closure_attracting hℓ (periodic_in_intervals hℓ)

end RealPowers
