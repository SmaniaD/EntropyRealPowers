import EntropyRealPowers.LogExpansion

/-!
# The quotient at a strict return and on the exceptional set

The quotient at a finite return is a function of the length as well
as the initial point. It is enough to specify the continuous function
on an interval by its values on finite returns and by its series on
the set of points that never go below their starting point. The two
formulas must agree at periodic minima.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The set X in Section 8. -/
def AvoidsBelow (ℓ c e : ℝ) : Set ℝ :=
  {s ∈ Icc 0 (M ℓ c) | ∀ j : ℕ, e ≤ (T ℓ c)^[j] s}

/-- The set E in Section 8, including minima of periodic orbits. -/
def NoStrictReturn (ℓ c e : ℝ) : Set ℝ :=
  {s ∈ Icc e (M ℓ c) | ∀ j : ℕ, 0 < j → s ≤ (T ℓ c)^[j] s}

/-- The finite expression for the weighted quotient. -/
def quotientAt (ℓ c t : ℝ) (d : ℕ) (s : ℝ) : ℝ :=
  s ^ eta ℓ * C (T ℓ c) s d t / L (T ℓ c) s d t

/-- Series formula valid on the exceptional set. -/
def seriesAt (ℓ c t s : ℝ) : ℝ :=
  s ^ eta ℓ * (∑' j : ℕ, t^j * P (T ℓ c) s j) / s

/-- The precise conclusions of the continuity lemma used in the
level argument. The last condition says that no open interval is
contained in the image of the exceptional set. -/
structure ReturnQuotient (ℓ c e t : ℝ) (F : ℝ → ℝ) : Prop where
  continuous : ContinuousOn F (Icc e (M ℓ c))
  finite : ∀ s ∈ Icc e (M ℓ c), ∀ d, FirstReturn (T ℓ c) s d → F s = quotientAt ℓ c t d s
  series : ∀ s ∈ NoStrictReturn ℓ c e, F s = seriesAt ℓ c t s
  omitted : ∀ a b : ℝ, a < b → ∃ v ∈ Ioo a b, v ∉ F '' NoStrictReturn ℓ c e

/-- Existence of this quotient for every positive cut and interior
weight. We will take limits in the weight only at finite returns. -/
def HasReturnQuotients (ℓ c : ℝ) : Prop :=
  ∀ e ∈ Ioo 0 (M ℓ c), ∀ t ∈ Ioo (0 : ℝ) 1, ∃ F, ReturnQuotient ℓ c e t F

end RealPowers
