import EntropyRealPowers.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Constants and functions used at two terminal points

We take α, the inverse critical order, as the parameter. All distances
in this part of the proof use the variable u, half the logarithm of the
ratio of the terminal points. The first three functions let us use one
addition formula for successive changes of the terminal point.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Displacement

open Real

variable {α u v l t x y z : ℝ}

/-- Even part of the addition formula. -/
def A (α u : ℝ) := cosh (α*u)

/-- Odd part with derivative one at zero. -/
def B (α u : ℝ) := sinh (α*u)/α

/-- The solution of W'' = α² W with W(0) = W'(0) = 1. -/
def W (α u : ℝ) := A α u + B α u

/-- Logarithmic derivative of W on the interval where W is positive. -/
def ρ (α u : ℝ) := (A α u + α^2*B α u) / W α u

/-- The factor we keep when estimating the first displacement. -/
def E (α u : ℝ) := exp (-u) * W α u

/-- The number (1+α)/h₀ − 1. -/
def d₀ (α : ℝ) := min 1 (3/4 + 4*α^2/9)

/-- The positive value of L at which the transferred lower bound
equals h₀. -/
def L₀ (α : ℝ) := log ((d₀ α + α)/(d₀ α - α))/α

/-- The value of ρ at L₀/2. -/
def ρ₀ (α : ℝ) := (d₀ α + α^2)/(1+d₀ α)

/-- Exact coefficient of the derivative in the displacement bound.
The simpler upper bound used in Part V is denoted by Last.κ. -/
def κ₀ (α : ℝ) := 1/(ρ₀ α + sqrt ((ρ₀ α)^2 - α^2))

/-- The upper bound obtained at the right endpoint L₀/2. We multiply
out the reciprocal of the quantity M₀ from the article. -/
def Ω (α : ℝ) := (exp (L₀ α) - 1) * ((d₀ α)^2 - α^2) / (1+d₀ α) + 2/(1+d₀ α)

end Displacement

end RealPowers
