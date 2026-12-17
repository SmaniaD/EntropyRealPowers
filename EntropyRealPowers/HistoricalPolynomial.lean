import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import EntropyRealPowers.Basic

/-!
# Simple zeros for the polynomial family

This file treats the arithmetic argument in the historical introduction. The
map here is `z ↦ z ^ d + c`, with the ordinary integer power, including over the
complex numbers. We distinguish the critical orbit, a function of the
parameter, from its representative in `ℤ[X]`.

At a return to zero the parameter is an algebraic integer. The derivative has
the form `1 + d * b` with `b` also integral. If it vanished, the inverse of
`d` would be integral. Applying the rational root argument to a monic equation
for this inverse would give `d ∣ 1` in `ℤ`.

For first repetitions away from zero, we factor the relation over `ℂ` and
identify the unique vanishing factor. The final section gives both images in
the correspondence of bidegree `(4, 2)`.
-/

open Function Polynomial
noncomputable section

namespace RealPowers.HistoricalPolynomial

variable {d n : ℕ}

/-- The unicritical polynomial acting on the phase coordinate. -/
def step {R : Type*} [CommRing R] (d : ℕ) (c z : R) : R := z ^ d + c

/-- The image of zero after `n` iterations, as a function of the parameter. -/
def orbit {R : Type*} [CommRing R] (d n : ℕ) (c : R) : R := (step d c)^[n] 0

theorem orbit_zero {R : Type*} [CommRing R] (d : ℕ) (c : R) : orbit d 0 c = 0 := rfl

theorem orbit_succ {R : Type*} [CommRing R] (d n : ℕ) (c : R) :
    orbit d (n + 1) c = orbit d n c ^ d + c :=
  iterate_succ_apply' (step d c) n 0

/-- The parameter polynomial `P d n` represents the critical orbit at time `n`.
The variable `X` is the parameter. The phase coordinate was initialized at zero. -/
def P (d : ℕ) : ℕ → ℤ[X]
  | 0 => 0
  | n + 1 => P d n ^ d + X

theorem P_zero (d : ℕ) : P d 0 = 0 := rfl

theorem P_one (hd : 2 ≤ d) : P d 1 = X := by
  rw [P, P, zero_pow (by omega : d ≠ 0), zero_add]

/-- Evaluating the integral polynomial agrees with taking the actual iterate. -/
theorem aeval_P {R : Type*} [CommRing R] (d n : ℕ) (c : R) :
    aeval c (P d n) = orbit d n c := by
  induction n with
  | zero => exact map_zero (aeval c : ℤ[X] →ₐ[ℤ] R)
  | succ n ih => rw [P, map_add, map_pow, ih, aeval_X, orbit_succ]

theorem orbit_one {R : Type*} [CommRing R] (hd : 2 ≤ d) (c : R) :
    orbit d 1 c = c := by
  rw [← aeval_P, P_one hd, aeval_X]

/-- The degree grows by a factor `d` at each step after the first. In particular,
the added term `X` cannot affect the leading coefficient. -/
theorem monic_degree (hd : 2 ≤ d) (n : ℕ) :
    (P d (n + 1)).Monic ∧ (P d (n + 1)).natDegree = d ^ n := by
  induction n with
  | zero =>
    rw [P_one hd, pow_zero]
    exact ⟨monic_X, natDegree_X⟩
  | succ n ih =>
    have hdeg : (P d (n + 1) ^ d).natDegree = d ^ (n + 1) := by
      rw [ih.1.natDegree_pow, ih.2, pow_succ']
    have hlt : (X : ℤ[X]).natDegree < (P d (n + 1) ^ d).natDegree := by
      rw [natDegree_X, hdeg]
      exact one_lt_pow₀ (by omega : 1 < d) (Nat.succ_ne_zero _)
    rw [P]
    exact ⟨(ih.1.pow d).add_of_left (degree_lt_degree hlt),
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans hdeg⟩

theorem monic (hd : 2 ≤ d) (hn : 0 < n) : (P d n).Monic := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (monic_degree hd m).1

/-- The formal recurrence in the polynomial ring, before choosing a parameter. -/
theorem derivative_P_succ (d n : ℕ) :
    derivative (P d (n + 1)) =
      Polynomial.C (d : ℤ) * P d n ^ (d - 1) * derivative (P d n) + 1 := by
  rw [P, map_add, derivative_pow, derivative_X]

section Arithmetic

variable {R : Type*} [CommRing R] {c : R}

theorem aeval_derivative_succ (d n : ℕ) (c : R) :
    aeval c (derivative (P d (n + 1))) =
      (d : R) * orbit d n c ^ (d - 1) * aeval c (derivative (P d n)) + 1 := by
  rw [derivative_P_succ, map_add, map_mul, map_mul, map_pow, aeval_P, aeval_C, map_one]
  simp

/-- The monic equation for `c` is supplied by the return to zero itself. -/
theorem integral_of_return (hd : 2 ≤ d) (hn : 0 < n) (h : orbit d n c = 0) :
    IsIntegral ℤ c :=
  ⟨P d n, monic hd hn, (aeval_P d n c).trans h⟩

/-- Every integral polynomial in an algebraic integer `c` is integral, since it
lies in the finitely generated `ℤ`-module `ℤ[c]`. -/
theorem integral_aeval (hc : IsIntegral ℤ c) (p : ℤ[X]) : IsIntegral ℤ (aeval c p) :=
  .of_mem_of_fg _ hc.fg_adjoin_singleton _ (aeval_mem_adjoin_singleton ℤ c)

/-- The arithmetic content of the derivative recurrence. The integer `d`
divides the difference between the derivative and one at every integral
parameter, even without a critical relation. -/
theorem derivative_form (d : ℕ) (hn : 0 < n) (hc : IsIntegral ℤ c) :
    ∃ b : R, IsIntegral ℤ b ∧ aeval c (derivative (P d n)) = 1 + (d : R) * b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let p := P d m ^ (d - 1) * derivative (P d m)
  refine ⟨aeval c p, integral_aeval hc p, ?_⟩
  dsimp only [p]
  rw [aeval_derivative_succ, map_mul, map_pow, aeval_P, mul_assoc, add_comm]

variable [CharZero R]

/-- If `1 + d b = 0`, the integral element `-b` satisfies `d (-b) = 1`.
Clear denominators in a monic integral equation for `-b`. All terms except
the leading term are divisible by `d`, so `d` must divide one in `ℤ`. -/
theorem one_add_mul_ne_zero (hd : 2 ≤ d) {b : R} (hb : IsIntegral ℤ b) :
    1 + (d : R) * b ≠ 0 := by
  intro h
  have hinj : Injective (algebraMap ℤ R) := Int.cast_injective
  obtain ⟨p, hp, hroot⟩ := hb.neg
  have hinv : algebraMap ℤ R (d : ℤ) * (-b) = algebraMap ℤ R 1 := by
    rw [map_one]
    change ((d : ℤ) : R) * (-b) = 1
    rw [Int.cast_natCast, mul_neg, eq_neg_of_add_eq_zero_right h, neg_neg]
  have hdiv := dvd_pow_natDegree_of_eval₂_eq_zero hinj hp (d : ℤ) 1 (-b) hroot hinv
  rw [one_pow] at hdiv
  have hu := Int.isUnit_iff.mp (isUnit_of_dvd_one hdiv)
  omega

/-- The derivative does not vanish at any algebraic integer. -/
theorem derivative_ne_zero_of_integral (hd : 2 ≤ d) (hn : 0 < n)
    (hc : IsIntegral ℤ c) : aeval c (derivative (P d n)) ≠ 0 := by
  obtain ⟨b, hb, heq⟩ := derivative_form d hn hc
  rw [heq]
  exact one_add_mul_ne_zero hd hb

/-- Gleason's argument applies at any positive return time. No minimality
assumption on the period is needed. -/
theorem gleason (hd : 2 ≤ d) (hn : 0 < n) (h : orbit d n c = 0) :
    aeval c (derivative (P d n)) ≠ 0 :=
  derivative_ne_zero_of_integral hd hn (integral_of_return hd hn h)

/-- Equivalently every zero of the polynomial with coefficients extended to
the parameter ring has multiplicity exactly one. -/
theorem rootMultiplicity_eq_one (hd : 2 ≤ d) (hn : 0 < n)
    (h : ((P d n).map (algebraMap ℤ R)).IsRoot c) :
    ((P d n).map (algebraMap ℤ R)).rootMultiplicity c = 1 := by
  have hp := ((monic hd hn).map (algebraMap ℤ R)).ne_zero
  apply le_antisymm _ ((rootMultiplicity_pos hp).mpr h)
  apply le_of_not_gt
  intro hm
  have h' := ((one_lt_rootMultiplicity_iff_isRoot hp).mp hm).2
  have hr : orbit d n c = 0 := by
    rw [← aeval_P, aeval_def, eval₂_eq_eval_map]
    exact h
  apply gleason hd hn hr
  rw [aeval_def, eval₂_eq_eval_map]
  rw [derivative_map] at h'
  exact h'

end Arithmetic

/-- The excluded value of `b` in the field formulation of the argument. -/
theorem neg_one_div_not_integral (K : Type*) [Field K] [CharZero K] (hd : 2 ≤ d) :
    ¬ IsIntegral ℤ (-1 / (d : K)) := by
  intro h
  apply one_add_mul_ne_zero hd h
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel₀ _ hd0, add_neg_cancel]

section ParameterDerivative

variable {K : Type*} [NontriviallyNormedField K] {c : K}

/-- The formal derivative represents the actual derivative in the parameter. -/
theorem orbit_hasDerivAt (d n : ℕ) (c : K) :
    HasDerivAt (orbit d n) (aeval c (derivative (P d n))) c := by
  simpa only [aeval_P] using (P d n).hasDerivAt_aeval c

theorem deriv_orbit_succ (d n : ℕ) (c : K) :
    deriv (orbit d (n + 1)) c =
      (d : K) * orbit d n c ^ (d - 1) * deriv (orbit d n) c + 1 := by
  rw [(orbit_hasDerivAt d (n + 1) c).deriv, (orbit_hasDerivAt d n c).deriv,
    aeval_derivative_succ]

/-- In particular the complex parameter derivative at a return is nonzero. -/
theorem deriv_orbit_ne_zero [CharZero K] (hd : 2 ≤ d) (hn : 0 < n)
    (h : orbit d n c = 0) : deriv (orbit d n) c ≠ 0 := by
  rw [(orbit_hasDerivAt d n c).deriv]
  exact gleason hd hn h

end ParameterDerivative

/-- For even integer orders the real family in the paper is exactly the
restriction of the polynomial family to real parameters and real points. -/
theorem family_eq_step (he : Even d) : family (d : ℝ) = step d := by
  funext c z
  rw [family, step, Real.rpow_natCast, he.pow_abs]

/-- Specialization to the critical iterate in the original real coordinate.
This argument gives nonvanishing and does not determine the crossing sign. -/
theorem gleason_real_even (hd : 2 ≤ d) (he : Even d) (hn : 0 < n) {c : ℝ}
    (h : (family (d : ℝ) c)^[n] 0 = 0) :
    deriv (fun u ↦ (family (d : ℝ) u)^[n] 0) c ≠ 0 := by
  rw [family_eq_step he] at h ⊢
  exact deriv_orbit_ne_zero (c := c) hd hn h

section Repetitions

/-- The first repeated value occurs at time `N` and has earlier index `m > 0`.
Distinctness before `N` includes the initial point at time zero. -/
structure FirstRepetition {K : Type*} [Field K] (d N m : ℕ) (c : K) : Prop where
  positive : 0 < m
  earlier : m < N
  repeat_eq : orbit d N c = orbit d m c
  distinct : ∀ i j : ℕ, i < j → j < N → orbit d i c ≠ orbit d j c

variable {K : Type*} [Field K] {N m : ℕ} {c : K}

/-- Equality of the images gives equality of the powers. Minimality rules out
equality of their bases. -/
theorem FirstRepetition.predecessors (h : FirstRepetition d N m c) :
    orbit d (N - 1) c ≠ orbit d (m - 1) c ∧
    orbit d (N - 1) c ^ d = orbit d (m - 1) c ^ d := by
  have hm := h.positive
  have hN := h.earlier
  refine ⟨(h.distinct (m - 1) (N - 1) (by omega) (by omega)).symm, ?_⟩
  have heq : orbit d (N - 1 + 1) c = orbit d (m - 1 + 1) c := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hm, h.repeat_eq]
  rw [orbit_succ, orbit_succ] at heq
  exact add_right_cancel heq

/-- If either predecessor were zero, equality of powers would force both to
be zero. In particular the quotient below is defined. -/
theorem FirstRepetition.predecessors_ne_zero (h : FirstRepetition d N m c)
    (hd : 2 ≤ d) : orbit d (N - 1) c ≠ 0 ∧ orbit d (m - 1) c ≠ 0 := by
  obtain ⟨hne, heq⟩ := h.predecessors
  have hd0 : d ≠ 0 := by omega
  constructor
  · intro hz
    rw [hz, zero_pow hd0] at heq
    exact hne (hz.trans ((pow_eq_zero_iff hd0).mp heq.symm).symm)
  · intro hz
    rw [hz, zero_pow hd0] at heq
    exact hne (((pow_eq_zero_iff hd0).mp heq).trans hz.symm)

/-- The preperiod cannot be one. Otherwise the earlier predecessor would
be the initial point zero. -/
theorem FirstRepetition.two_le (h : FirstRepetition d N m c) (hd : 2 ≤ d) : 2 ≤ m := by
  by_contra hsmall
  have hm : m - 1 = 0 := by omega
  apply (h.predecessors_ne_zero hd).2
  rw [hm, orbit_zero]

/-- The quotient of the two predecessors is a nontrivial `d`-th root of unity.
Its order need not be exactly `d`. -/
theorem FirstRepetition.quotient (h : FirstRepetition d N m c) (hd : 2 ≤ d) :
    (orbit d (N - 1) c / orbit d (m - 1) c) ^ d = 1 ∧
    orbit d (N - 1) c / orbit d (m - 1) c ≠ 1 := by
  obtain ⟨hne, heq⟩ := h.predecessors
  have hv := (h.predecessors_ne_zero hd).2
  constructor
  · rw [div_pow, heq, div_self (pow_ne_zero d hv)]
  · exact mt (div_eq_one_iff_eq hv).mp hne

/-- The earlier predecessor is nonzero, so the equation for a vanishing
factor determines its coefficient uniquely, even among all elements of the
field. The quotient calculation places this coefficient among the nontrivial
roots of unity. -/
theorem FirstRepetition.vanishing_factor (h : FirstRepetition d N m c) (hd : 2 ≤ d) :
    ∃ ω ∈ nthRootsFinset d (1 : K), ω ≠ 1 ∧
      ∀ ζ : K, orbit d (N - 1) c - ζ * orbit d (m - 1) c = 0 ↔ ζ = ω := by
  obtain ⟨hpow, hne⟩ := h.quotient hd
  have hd' : 0 < d := by omega
  refine ⟨_, (mem_nthRootsFinset hd' 1).mpr hpow, hne, ?_⟩
  intro ζ
  rw [sub_eq_zero, eq_div_iff (h.predecessors_ne_zero hd).2]
  exact eq_comm

/-- In degree two the two predecessors must be opposite points. -/
theorem FirstRepetition.quadratic (h : FirstRepetition 2 N m c) :
    orbit 2 (N - 1) c = -orbit 2 (m - 1) c :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp h.predecessors.2).resolve_left h.predecessors.1

end Repetitions

section Factorization

variable {N m : ℕ}

/-- At every complex parameter the terms `+ c` in the last two iterates
cancel. We can then factor the difference of powers using all `d`-th roots
of unity. This identity also holds when either predecessor is zero. -/
theorem orbit_factorization (hd : 2 ≤ d) (hm : 0 < m) (hmN : m < N) (c : ℂ) :
    orbit d N c - orbit d m c =
      ∏ ω ∈ nthRootsFinset d (1 : ℂ), (orbit d (N - 1) c - ω * orbit d (m - 1) c) := by
  have hstep (j : ℕ) (hj : 0 < j) : orbit d j c = orbit d (j - 1) c ^ d + c := by
    simpa only [Nat.sub_add_cancel hj] using orbit_succ d (j - 1) c
  rw [hstep N (hm.trans hmN), hstep m hm, add_sub_add_right_eq_sub]
  exact (Complex.isPrimitiveRoot_exp d (by omega)).pow_sub_pow_eq_prod_sub_mul _ _ (by omega)

/-- The same integral polynomial viewed in the ring `ℂ[X]`. -/
def complexP (d n : ℕ) : ℂ[X] := (P d n).map (algebraMap ℤ ℂ)

theorem eval_complexP (d n : ℕ) (c : ℂ) : (complexP d n).eval c = orbit d n c := by
  rw [complexP, ← eval₂_eq_eval_map, ← aeval_def, aeval_P]

/-- The complete factorization of the critical relation in `ℂ[X]`.
The indexing set includes the root one. -/
theorem relation_factorization (hd : 2 ≤ d) (hm : 0 < m) (hmN : m < N) :
    complexP d N - complexP d m =
      ∏ ω ∈ nthRootsFinset d (1 : ℂ),
        (complexP d (N - 1) - Polynomial.C ω * complexP d (m - 1)) := by
  apply Polynomial.funext
  intro c
  simp only [eval_sub, eval_prod, eval_mul, eval_C, eval_complexP]
  exact orbit_factorization hd hm hmN c

/-- At a first repetition precisely one factor in `relation_factorization`
vanishes, and the factor indexed by one does not vanish. This asserts
uniqueness of the factor, independently of the multiplicity of its zero. -/
theorem FirstRepetition.unique_vanishing_factor {c : ℂ} (h : FirstRepetition d N m c)
    (hd : 2 ≤ d) :
    (∃! ω : ℂ, ω ∈ nthRootsFinset d (1 : ℂ) ∧
      (complexP d (N - 1) - Polynomial.C ω * complexP d (m - 1)).IsRoot c) ∧
    ¬ (complexP d (N - 1) - complexP d (m - 1)).IsRoot c := by
  obtain ⟨ω, hω, _, hiff⟩ := h.vanishing_factor hd
  simp only [IsRoot.def, eval_sub, eval_mul, eval_C, eval_complexP]
  refine ⟨⟨ω, ⟨hω, (hiff ω).mpr rfl⟩, ?_⟩, sub_ne_zero.mpr h.predecessors.1⟩
  intro ζ hζ
  exact (hiff ζ).mp hζ.2

end Factorization

section Correspondence

variable {K : Type*} [Field K]

/-- For `(p,q) = (4,2)` the possible images are exactly `c + z²` and `c - z²`,
including their coincidence at the critical point. -/
theorem correspondence_four_two (c z w : K) :
    (w - c) ^ 2 = z ^ 4 ↔ w = c + z ^ 2 ∨ w = c - z ^ 2 := by
  rw [show z ^ 4 = (z ^ 2) ^ 2 from pow_mul z 2 2, sq_eq_sq_iff_eq_or_eq_neg,
    sub_eq_iff_eq_add', sub_eq_iff_eq_add', sub_eq_add_neg c]

/-- Away from zero the two possible images are distinct in characteristic zero. -/
theorem correspondence_four_two_distinct [CharZero K] (c : K) {z : K} (hz : z ≠ 0) :
    c + z ^ 2 ≠ c - z ^ 2 := by
  rw [sub_eq_add_neg]
  intro h
  have h2 : 2 * z ^ 2 = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp (add_left_cancel h)
  exact (mul_ne_zero two_ne_zero (pow_ne_zero 2 hz)) h2

end Correspondence

end RealPowers.HistoricalPolynomial
