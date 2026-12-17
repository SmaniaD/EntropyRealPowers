import EntropyRealPowers.NumericsLog

/-!
# The weights in the last meeting argument

The two rows in the paper use the same inequality with different weights.
We keep the five independent entries together, and compute `e`, `X₀` and
the logarithm of the constant from them. In particular, an application of
the second row has to retain the term with exponent `e = 1 / 5`.
-/

noncomputable section

namespace RealPowers.Last

open Real

/-- The parameters of the two weighted geometric means. -/
structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  r : ℝ
  η : ℝ

/-- The hypotheses on the five weights in the elimination lemma. -/
structure Admissible (q : Weights) : Prop where
  a_pos : 0 < q.a
  b_pos : 0 < q.b
  c_pos : 0 < q.c
  η_nonneg : 0 ≤ q.η
  total : q.a + q.b + q.c = 1 - q.η
  br : q.b < q.r
  half : q.r ≤ 1 / 2

/-- The exponent of `m₁` after the inverse derivatives have been removed. -/
def Weights.e (q : Weights) : ℝ := q.c - q.r

/-- The maximizing proportion of the displacement. -/
def Weights.X₀ (q : Weights) : ℝ := (1 - q.r) / (1 + q.e)

/-- We work with logarithms so that products of real powers become sums. -/
def Weights.logC (q : Weights) : ℝ :=
  q.η * log 2 + (1 - q.η) * log (1 - q.η) + (1 + q.r) * log (1 + q.r)
    + (1 + q.e) * log (1 + q.e) - q.a * log q.a - q.b * log q.b
    - 2 * q.c * log q.c - q.r * log q.r - (1 - q.r) * log (1 - q.r)
    + (q.r + q.η) * log (q.r + q.η) - (q.b + q.η) * log (q.b + q.η)
    - (q.r - q.b) * log (q.r - q.b)

/-- The weights which cancel the multiplier. -/
def row₁ : Weights := ⟨0.11, 0.11, 0.43, 0.43, 0.35⟩

/-- The weights which cancel the expression `c + p + α`. -/
def row₂ : Weights := ⟨0.19, 0.23, 0.58, 0.38, 0⟩

theorem admissible₁ : Admissible row₁ := by constructor <;> norm_num [row₁]

theorem admissible₂ : Admissible row₂ := by constructor <;> norm_num [row₂]

theorem row₁_e : row₁.e = 0 := by norm_num [Weights.e, row₁]

theorem row₂_e : row₂.e = 1 / 5 := by norm_num [Weights.e, row₂]

theorem row₁_X₀ : row₁.X₀ = 0.57 := by norm_num [Weights.X₀, Weights.e, row₁]

theorem row₂_X₀ : row₂.X₀ = 31 / 60 := by norm_num [Weights.X₀, Weights.e, row₂]

/-- The quadratic polynomial bounding `R₀ - U / 2` from below. -/
def poly (U : ℝ) : ℝ := 1 - U / 2 + 0.009 * U ^ 2

/-- The part of the logarithmic inequality independent of the critical order.
The parameter `C` will be a rational lower bound for `q.logC`. -/
def B (q : Weights) (C U : ℝ) : ℝ :=
  C + q.a * log (poly U) + 0.0089 * (q.b + q.r + q.η) * U ^ 2
    + (1 + q.e - q.η) * log U - q.r * (1 + U)

/-- The two ranges for the square of the reciprocal critical order. -/
inductive Range
  | low
  | high

/-- Constant term in the affine bound on `log τ + e * log s`. -/
def D₀ (q : Weights) : Range → ℝ
  | .low => 1.696 + 0.17 * q.e
  | .high => 1.475

/-- Coefficient of `w` in the same affine bound. -/
def D₁ (q : Weights) : Range → ℝ
  | .low => -0.675 + 0.14 * q.e
  | .high => -0.28

/-- In the second row the term containing this quantity vanishes. -/
def ε (q : Weights) (U : ℝ) : ℝ :=
  if q.η = 0 then 0 else min (1 / 8) ((1 - U) / 2)

/-- The displacement correction in the range `w ≤ 9 / 16`. -/
def P₀ (q : Weights) (w U : ℝ) : ℝ :=
  exp (-1 - U) - 0.26 * U * max 0 (1 - (1 + 2.4 * w) * q.X₀) - 0.012 * U ^ 2

/-- The gain from the displacement and the change in the derivative. -/
def G₀ (q : Weights) (w U : ℝ) : Range → ℝ
  | .low => min 0.384 (0.61 * w + P₀ q w U)
  | .high => 0.46 * w + exp (-1 - U)

/-- The expression whose strict positivity contradicts the two weighted bounds.
Here `w = α²`, and `U` varies in the interval belonging to the chosen row. -/
def scalar (q : Weights) (C : ℝ) (i : Range) (α U : ℝ) : ℝ :=
  B q C U - D₀ q i + q.r * G₀ q (α ^ 2) U i - (q.η + (1 - q.η / 2) * U) * α
    + (0.041 * (2 - q.η) * U ^ 2 + ε q U * q.η - D₁ q i) * α ^ 2

end RealPowers.Last
