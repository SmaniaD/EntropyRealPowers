import EntropyRealPowers.Inverse
import EntropyRealPowers.Curvature

/-!
# A choice of unit, a word and its two inverses

In Parts III and IV the unit is changed at a meeting or at the minimum
of a cycle. The real coordinate of a point written as `x` in this file
is `D.r * x`. We keep the parameter and order unchanged. This makes the
scale explicit in every use of an inverse.

A word lists the signs in forward order. For the ordinary inverse we
start at a positive endpoint and undo all steps. For the signed inverse
we first take the affine step at the last sign, then undo the prefix.
In particular the argument of the signed inverse may pass through zero.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The original map with a specified unit of length. All cycles of
positive minimum are assumed repelling, as in (5.1). -/
structure Model where
  ℓ : ℝ
  c : ℝ
  r : ℝ
  order : 1 < ℓ
  param : InteriorParam ℓ c
  unit_pos : 0 < r
  repel : RepelsPositive (T ℓ c)

/-- The sign of the last step. Only used for a nonempty word. -/
def lastSign (W : Word) := W.getLast?.getD false

/-- Change the last sign only. -/
def flipLast (W : Word) : Word :=
  if W = [] then [] else W.dropLast ++ [!(lastSign W)]

/-- Concatenation of `j` copies of the word. -/
def turns (W : Word) (j : ℕ) : Word := (List.replicate j W).flatten

/-- The orientation of a word, independent of its realization. -/
def orientation : Word → ℝ
  | [] => 1
  | b :: W => signed b 1 * orientation W

namespace Model

variable (D : Model)

/-- Inverse exponent. -/
abbrev α := alpha D.ℓ

/-- Exponent in the inverse derivative. -/
abbrev δ := delta D.ℓ

/-- Critical point in the chosen unit. -/
def a : ℝ := -D.c / D.r

/-- Coefficient of the power in the inverse step after changing units. -/
def rootFactor : ℝ := D.r ^ D.α / D.r

/-- The dynamics in this unit. -/
def f (x : ℝ) : ℝ := T D.ℓ D.c (D.r * x) / D.r

/-- Take a further positive change of unit by the factor `q`. -/
def rescale (q : ℝ) (hq : 0 < q) : Model :=
  { D with r := D.r * q, unit_pos := mul_pos D.unit_pos hq }

/-- Ordinary inverse of the word at a terminal value. -/
def g : Word → ℝ → ℝ
  | [], y => y
  | b :: W, y => D.a + signed b (D.rootFactor * (g W y) ^ D.α)

/-- Domain of the regular ordinary inverse. Empty words have no constraints. -/
def Domain : Word → ℝ → Prop
  | [], _ => True
  | _ :: W, y => Domain W y ∧ 0 < D.g W y

/-- Affine last step in the signed inverse. -/
def seed (W : Word) (u : ℝ) : ℝ :=
  D.a + signed (lastSign W) (D.rootFactor * u)

/-- The signed inverse of (9.2). -/
def G (W : Word) (u : ℝ) : ℝ := D.g W.dropLast (D.seed W u)

/-- Only the intermediate points, not the output of G, must be positive. -/
def SignedDomain (W : Word) (u : ℝ) : Prop :=
  W ≠ [] ∧ D.Domain W.dropLast (D.seed W u)

/-- The word of the first `n` steps, read in forward order. -/
def read (x : ℝ) : ℕ → Word
  | 0 => []
  | n+1 => decide (x < D.a) :: read (D.f x) n

/-- The point `x` maps to `y` with this list of signs. -/
structure Segment (W : Word) (x y : ℝ) : Prop where
  domain : D.Domain W y
  start : D.g W y = x

/-- Strict lower bound on all intermediate points. Neither endpoint is
tested. -/
def High (x : ℝ) (n : ℕ) (b : ℝ) : Prop :=
  ∀ i, 0 < i → i < n → b < D.f^[i] x

/-- A cycle written from its minimum, with no earlier visit to it. -/
structure Cycle (W : Word) (t : ℝ) : Prop extends D.Segment W t t where
  nonempty : W ≠ []
  pos : 0 < t
  high : D.High t W.length t

/-- A landing starts strictly below the minimum. -/
structure Landing (W : Word) (x t : ℝ) : Prop extends D.Segment W x t where
  nonempty : W ≠ []
  nonneg : 0 ≤ x
  lt : x < t
  high : D.High x W.length t

/-- The second segment of Proposition 5.3. Only the signs before its
last step are prescribed. The last image can be zero. -/
structure Witness (W : Word) (x y : ℝ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ y
  last : D.f^[W.length] x ≤ y
  high : D.High x W.length y
  signs : D.read x (W.length - 1) = W.dropLast

/-- The three quantities computed on the ordinary inverse at `y`. -/
def Pval (W : Word) (y : ℝ) := P D.f (D.g W y) W.length
def Kval (W : Word) (y : ℝ) := curv D.f (D.g W y) W.length
def Hval (W : Word) (y : ℝ) := H D.f (D.g W y) W.length

/-- Constants in the change from ordinary to signed variables. -/
def σ : ℝ := D.δ / (2 * D.α)
def γ : ℝ := D.σ⁻¹

/-- The threshold of Section 10. -/
def threshold : ℝ := max ((1 + D.α) / 2) (36 * (1 + D.α) / (63 + 16 * D.α^2))

/-- The estimate on a particular negative cycle in Theorem 10.1. -/
def CycleBound (W : Word) (t : ℝ) : Prop :=
  min D.threshold ((1 + D.α) * |D.Pval W t|) ≤ D.Hval W t

/-- Induction hypothesis (i) of Section 10. -/
def SignThrough (m : ℕ) : Prop :=
  ∀ (W : Word) (y : ℝ), W ≠ [] → W.length ≤ m → D.Domain W y →
    0 < y → D.g W y ≤ y → D.High (D.g W y) W.length y →
    (∃ x, D.Witness W x y) → 0 < D.Hval W y

/-- The cycle estimate up to and including the indicated period. -/
def CyclesThrough (m : ℕ) : Prop :=
  ∀ (W : Word) (t : ℝ), W.length ≤ m → D.Cycle W t →
    D.Pval W t < 0 → D.CycleBound W t

/-- Hypotheses for the comparison at a negative cycle, in units of the
cycle minimum. The first realization of the prefix can start below zero. -/
structure Comparison (m : ℕ) (C A : Word) (v : ℝ) : Prop where
  cycle : D.Cycle C 1
  negative : D.Pval C 1 < 0
  bound : D.CycleBound C 1
  cycle_length : C.length ≤ m
  length : A.length ≤ m
  domain : D.Domain A 1
  start : D.g A 1 < 1
  high : D.High (D.g A 1) A.length 1
  other : D.Domain A v
  terminal : 1 < v
  terminal_lt : v < D.G C (-1)
  other_nonneg : 0 ≤ D.g A v
  other_lt : D.g A v < 1
  other_high : D.High (D.g A v) A.length 1

end Model

end RealPowers
