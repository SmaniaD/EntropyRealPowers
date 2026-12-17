import EntropyRealPowers.Basic

/-!
# Expansion away from the critical point

We use open sets on which derivatives do not vanish. The sets in the
conclusion of the expansion theorem can be arbitrary compact subsets.
One useful feature of this statement is that the last *image* of a finite
orbit is unrestricted. It is the inputs to the chain rule that must lie
in the compact set.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The Schwarzian derivative. Only used at regular points of a C³ map. -/
def schwarzian (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv (deriv f)) x / deriv f x -
    (3 / 2 : ℝ) * (deriv (deriv f) x / deriv f x) ^ 2

/-- Each periodic orbit contained in the indicated set has multiplier of
absolute value strictly larger than one. The period need not be minimal. -/
def RepellingOn (f : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ (x : ℝ) (n : ℕ), 0 < n → f^[n] x = x →
    (∀ i < n, f^[i] x ∈ U) → 1 < |deriv (f^[n]) x|

/-- Exponential expansion on finite orbit segments. There is no restriction
on the endpoint at time `n`. -/
def ExpansionOn (f : ℝ → ℝ) (K : Set ℝ) : Prop :=
  ∃ A r : ℝ, 0 < A ∧ 1 < r ∧ ∀ (x : ℝ) (n : ℕ), 0 < n →
    (∀ i < n, f^[i] x ∈ K) → A * r ^ n ≤ |deriv (f^[n]) x|

end RealPowers
