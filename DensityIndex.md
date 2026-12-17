# Density of hyperbolicity and the lower bound at first returns

This index follows Sections 3, 4, 7, 8 and 14 of
[the manuscript](docs/entropy-and-hyperbolicity-real-powers.tex).
It also covers Lemma 17.4 and Proposition 17.5.
Lean names below are relative to `RealPowers`. A link gives the module
where a declaration is defined. Some statements intentionally expose
the input from a later section so one can check each implication
separately.

## Two routes through the proof

* **Theorem 1.2.** [Density](EntropyRealPowers/Density.lean) states all
  six conclusions in `DensityOfHyperbolicity`. The proof
  `density_of_hyperbolicity_of_periodicInIntervals` uses the consequence
  `PeriodicInIntervals` of Theorem 1.4.
  [Speed](EntropyRealPowers/Speed.lean) proves that consequence in
  `SpeedOfPreimages.periodicInIntervals`. The unconditional result
  `density_of_hyperbolicity` is in [Main](EntropyRealPowers/Main.lean).
  Local finiteness and both expansion assertions are proved independently
  of the speed estimate.
* **Theorem 5.1.** [Speed](EntropyRealPowers/Speed.lean) defines
  `ReturnBound`, including both inequalities and both endpoints of the
  weight interval. [LowerBound](EntropyRealPowers/LowerBound.lean) proves
  `returnBound_of_estimates`. Its two inputs beyond the hypotheses of
  Theorem 5.1 are the sign on rising segments (`SignOn`) and the scale
  inequality (`MinimumScale`). For the translated map these follow
  from [Witness](EntropyRealPowers/Witness.lean), `signOn_of_signThrough`,
  and [ScaleBound](EntropyRealPowers/ScaleBound.lean),
  `smallest_intermediate`, applied at each length. Both use the
  induction on inverse branches. [AnalyticResults](EntropyRealPowers/AnalyticResults.lean)
  combines `sign_on_rising` and `minimum_scale` in `first_return_bound`.

The notation `f^[n] x` means the $n$-th iterate at $x$. In
[Basic](EntropyRealPowers/Basic.lean), `family ℓ c` is the original map,
`T ℓ c` is the translated map, and `alpha`, `delta`, `eta`, `aStar`,
`cPlus` and `M` are the constants from the article. The hypothesis
`InteriorParam ℓ c` means $-a_*<c<-1$. The invariance and size
estimates for $[0,M]$ are in [Core](EntropyRealPowers/Core.lean).

## Section 3 · Intervals without an attracting cycle

### Periods and basins

[Orbit](EntropyRealPowers/Orbit.lean) defines `Repelling`,
`RepelsPositive`, `CriticalPeriodic` and `PeriodicInIntervals`.
[DensityBasin](EntropyRealPowers/DensityBasin.lean) defines
`Attracting`, `cycleOrbit` and `basin`. Membership in the basin means
that the distance to the entire orbit tends to zero. The orbit is finite
by `cycleOrbit_finite`. The multiplier is independent of the point by
`deriv_at_cycle`.

For bookkeeping, a periodic point is accompanied by a positive return
time, which may be larger than the least period. [DensityPeriods](EntropyRealPowers/DensityPeriods.lean)
proves `multiplier_power`, `Attracting.least`,
`attractingParameter_iff_least`, `neutralParameter_iff_least`,
`repelling_iff_least` and `repellingOn_iff_least`. The last result
needs smoothness only on the open set in Section 4.

### Schwarzian estimates and Lemma 3.1

| Mathematical statement | Lean module and declarations |
| --- | --- |
| Nonlinearity, Schwarzian and the two composition rules | [ExpansionDefs](EntropyRealPowers/ExpansionDefs.lean) `schwarzian`, [Schwarzian](EntropyRealPowers/Schwarzian.lean) `nonlinearity`, `nonlinearity_hasDerivAt`, `nonlinearity_comp`, `schwarzian_comp` |
| First and second derivatives of the inverse square root of the absolute derivative | [Schwarzian](EntropyRealPowers/Schwarzian.lean) `inverseRootDeriv_eq`, `inverseRootDeriv_hasDerivAt`, `inverseRootDeriv_second`, `inverseRootDeriv_strictMono` |
| Formula for the power family and negativity along regular iterates | [Schwarzian](EntropyRealPowers/Schwarzian.lean) `family_nonlinearity`, `family_schwarzian`, `family_schwarzian_neg`, `schwarzian_iterate_neg` |
| Critical points of iterates and convergence in one phase | [Attraction](EntropyRealPowers/Attraction.lean) `family_iterate_deriv_ne_iff`, `family_iterate_schwarzian_neg`, `critical_attraction` |
| **Lemma 3.1** in the basin formulation | [DensityBasin](EntropyRealPowers/DensityBasin.lean) `mem_basin_of_iterate_limit`, `zero_mem_basin_of_nonrepelling`, `Attracting.zero_mem_basin` |
| Consequence for a periodic critical orbit used in Section 5 | [Attraction](EntropyRealPowers/Attraction.lean) `zero_on_nonrepelling_orbit`, `repelsPositive_of_periodic` |

The proof of Lemma 3.1 uses one argument for attracting and neutral
cycles. We double the period. If the derivative vanishes at the
fixed point, the cycle already contains the critical point. Otherwise
we choose a side on which the tangent to the inverse square root of
the derivative is nondecreasing as we move away from the fixed point.
Strict convexity bounds the derivative of the doubled iterate strictly
below one on that side up to the first critical point.
[AttractionInterval](EntropyRealPowers/AttractionInterval.lean) proves
convergence there in `Attraction.attracted_before_critical`. If no
critical point existed, the same argument would apply to a point on an
escaping tail. This proves `Attraction.exists_critical_attracted`
without a Taylor expansion at a neutral point.

### Lemmas 3.2 and 3.3

* [NeutralImplicit](EntropyRealPowers/NeutralImplicit.lean) proves
  **Lemma 3.2** as `Neutral.analytic_implicit`, with existence and local
  uniqueness. The proof applies Mathlib's analytic inverse function
  theorem to the map that leaves the parameter fixed and replaces the
  spatial coordinate by the equation. `Neutral.vertical_inverse`
  also permits a varying right-hand side.
* In the cubic case [NeutralQuadratic](EntropyRealPowers/NeutralQuadratic.lean)
  proves that the quadratic remainder divides analytically by the
  square of the displacement. The property `Neutral.Quadratic` is
  preserved step by step along the orbit, by `Neutral.iterate_quadratic`.
  [NeutralChart](EntropyRealPowers/NeutralChart.lean) supplies
  `Neutral.centered_factorization`, `Neutral.exists_chart` and
  `Neutral.Chart.unique_sign`. The last assertion uses Rolle's theorem
  to exclude two distinct double roots at one parameter.
* [NeutralBranch](EntropyRealPowers/NeutralBranch.lean) gives
  `Neutral.not_odd_order`, `Neutral.even_order_root` and
  `Neutral.analytic_branch`. [NeutralLocal](EntropyRealPowers/NeutralLocal.lean)
  applies these to `Neutral.equation` via `Neutral.double_zero_persists`
  and `Neutral.multiple_persists`.
* [Neutral](EntropyRealPowers/Neutral.lean) passes from a sequence of
  parameters to a sequence of parameter–point pairs in
  `Neutral.lift_accumulation`. The uniform escape radius bounds the
  second coordinates. Then `Neutral.accumulation_interior` and
  `Neutral.no_accumulation` give `Neutral.multiple_finite`.
  **Lemma 3.3** is `neutral_finite_on_compact` and `neutral_countable`.
  The first assertion allows a neutral point whose least period divides
  the given return time.
  [DensityPeriods](EntropyRealPowers/DensityPeriods.lean) records
  `Neutral.multiple_closed` and the exact-period corollary
  `neutral_finite_exact_period`.

### Density and openness

[DensityOpen](EntropyRealPowers/DensityOpen.lean) defines
`AttractingParameter` and `Hyperbolic`. The critical orbit escapes
exactly outside the closed parameter interval by
`escaping_iff_not_mem`. For an attracting cycle, `crossing_interval`
and `Attracting.persists` use a crossing of the diagonal that persists
under small parameter changes. The derivative remains below one in
modulus throughout this interval. Lemma 3.1 places zero in the new
basin. This proves `isOpen_attracting` and `isOpen_hyperbolic`.

On $(-a_*,-1)$, [Density](EntropyRealPowers/Density.lean)
uses `neutral_of_not_repelling` and `exists_attracting_below_neg_one`.
The needed continuation of a fixed list of signs is
`Admissible.pair_on_connected` in [Continuation](EntropyRealPowers/Continuation.lean).
[Speed](EntropyRealPowers/Speed.lean) applies the mean value theorem
in `decrease_off_countable`. Failure of the speed bound at the point
given by that theorem would persist on a neighborhood, which cannot be
contained in the countable exceptional set.

At $-1$ and zero the critical point is periodic. See `attracting_neg_one`
and `attracting_zero`. The other two ranges are
`attracting_of_neg_one_le` and `attracting_of_pos`.
[DensityPeriods](EntropyRealPowers/DensityPeriods.lean) gives the
orbit limits in `negative_critical_limit` and `positive_critical_limit`.
The interval statements combine in `exists_attracting_between`,
`closure_attracting`, `dense_attracting_relative` and
`dense_hyperbolic` in [Density](EntropyRealPowers/Density.lean).

## Section 4 · Expansion away from the critical point

[ExpansionDefs](EntropyRealPowers/ExpansionDefs.lean) defines
`RepellingOn` on an open set and `ExpansionOn` for finite orbit
segments. In both definitions the inputs to the iterate are the
points of indices $0,\ldots,n-1$. In the expansion estimate the last
image can leave the set.

### Lemma 4.1

In [ExpansionIntervals](EntropyRealPowers/ExpansionIntervals.lean),
`Expansion.inputs` describes survival up to a fixed time and
`Expansion.trapped` describes survival for all time.
`Expansion.component` is the component of the invariant compact set
containing the chosen orbit point. The main steps are as follows.

1. `Expansion.component_forward` and `Expansion.component_width_pos`
   show that the components contain the corresponding image intervals
   and have positive length.
2. `Expansion.no_periodic_interval` and
   `Expansion.components_disjoint` rule out repetitions. We apply
   `Expansion.exists_fixed_deriv_le` to a doubled iterate. A crossing
   of the diagonal from above gives a fixed point with derivative at
   most one. This avoids taking a limit of iterates in this step.
3. [ExpansionDistortion](EntropyRealPowers/ExpansionDistortion.lean)
   proves `Expansion.summable_width` and `Expansion.short_tail`.
   The logarithmic distortion bound is `Expansion.distortion_sum`.
   Exponentiation gives `Expansion.distortion_ratio`.
4. `Expansion.enlarged_width` and `Expansion.enlarged_trapped` keep
   the image lengths below four times the corresponding component
   lengths. We double a late component by extending just its right
   endpoint. One extension suffices to contradict maximality in
   `Expansion.no_trapped_interval`.
5. For **Lemma 4.1**, `small_intervals`, we take a subinterval of
   length $\tau$ in each proposed counterexample. Compactness gives a
   convergent subsequence of left endpoints. Each fixed offset from
   the limiting left endpoint gives a point trapped forever.

### Proposition 4.2 and the expansion in Theorem 1.2

[ExpansionFormulas](EntropyRealPowers/ExpansionFormulas.lean) proves
`schwarzian_iterate_sum` along regular orbits. The strict sign used
in [Expansion](EntropyRealPowers/Expansion.lean) is
`schwarzian_iterate_neg`. The upper and lower estimates of the same
image length are `Expansion.length_upper` and
`Expansion.length_lower_of_separation`. The first follows by choosing
the side on which the inverse square root increases. The second uses
`Expansion.endpoint_separated` and Lemma 4.1. Their incompatibility
gives a block of length $m$ with derivative of modulus greater than two.
`Expansion.expansion_of_block` uses $r=2^{1/m}$ and $A=(b/r)^{m-1}$,
where $b$ is a positive lower bound at one step with $b\le1$. The
conclusion of **Proposition 4.2** is `expansion_on_compact`.

[DensityExpansion](EntropyRealPowers/DensityExpansion.lean) defines
`UniformExpansion` and `EscapingParameter`. The basin is open by
`Attracting.isOpen_basin` in [DensityBasin](EntropyRealPowers/DensityBasin.lean).
The condition on cycles follows from Lemma 3.1 via
`Attracting.repelling_off_cycle` or `EscapingParameter.repelling`.
The two applications of `family_expansion` are `Attracting.expansion`
and `EscapingParameter.expansion`. In each case forward invariance lets
`ExpansionOn.uniform` remove the finite survival hypothesis.

## Section 7 · Successive minima

[Weight](EntropyRealPowers/Weight.lean) contains **Proposition 7.1**,
`successive_minima`. It holds for every exponent $0<p\le\alpha/2$,
even if the return ends at its starting point.

* `returnRatio` is $q_i$. Its absolute value is less than one by
  `FirstReturn.ratio_lt_one`, and `Weight.ratio_zero` identifies its
  value at a zero endpoint. `weightTerm` uses the original left and
  right indices even when summing over a shorter initial segment.
* `Weight.records` selects indices with left index zero.
  `Weight.mem_records_iff` identifies them with the strict successive minima.
  `Weight.exists_minimum`, `Weight.records_at_minimum`,
  `Weight.leftH_minimum` and `Weight.rightTime_minimum` describe what
  happens at the smallest intermediate point.
* `Weight.endpoint_ratio` gives the relative position of the endpoint
  if $H<1$. `Weight.scaled_bound` applies the scale estimate to the
  full segment and to its last part, using the same lower bound on
  their intermediate points.
* `Weight.change_records` changes the reference value from $r$ to
  the minimum $b$. The identity in `Weight.combine` cancels the term
  involving $q_i$. This proves the estimate for the record indices
  in `Weight.record_bound` without any positivity assumption on the
  other terms.
* `FirstReturn.weightTerm_pos` uses the sign theorem on rising
  segments. `Weight.initial_segment` restores all remaining summands.
  Taking the segment up to the first return proves the proposition.
  Its two analytic inputs are `sign_on_rising` and `minimum_scale` in
  [AnalyticResults](EntropyRealPowers/AnalyticResults.lean).

## Section 8 · A continuous quotient at the first return

### Definitions

| Manuscript | Lean |
| --- | --- |
| First return of length $d$ | [Orbit](EntropyRealPowers/Orbit.lean) `FirstReturn` |
| Signed inverse product and finite sum $C$ | [Sums](EntropyRealPowers/Sums.lean) `P`, `C` |
| Product with the last image, extended across zero | [Products](EntropyRealPowers/Products.lean) `Py`, `Py_succ` |
| Denominator $L_t$ | [Products](EntropyRealPowers/Products.lean) `L`, [LogExpansion](EntropyRealPowers/LogExpansion.lean) `L_bounds` gives $0<L_t<2s$ |
| $X_e$, the points never below $e$ | [QuotientDefs](EntropyRealPowers/QuotientDefs.lean) `AvoidsBelow` |
| $E_e$, the points never below their own starting point | [QuotientDefs](EntropyRealPowers/QuotientDefs.lean) `NoStrictReturn` |
| $F_t=s^\eta\rho_t$ | [QuotientDefs](EntropyRealPowers/QuotientDefs.lean) `quotientAt` for finite returns and `seriesAt` on $E_e$ |
| Agreement of formulas, continuity and omission of values | [QuotientDefs](EntropyRealPowers/QuotientDefs.lean) `ReturnQuotient`, `HasReturnQuotients` |

The two formulas include the factor $s^\eta$ directly.
[QuotientEstimates](EntropyRealPowers/QuotientEstimates.lean) proves
`FirstReturn.periodic_minimum` and `noStrictReturn_iff`. A point of
$E_e$ either never returns or first returns at equality, in which case
its first return time is its least period. The compactness of both sets,
their inclusion and the forward invariance of $X_e$ are
`avoidsBelow_compact`, `noStrictReturn_compact`,
`noStrictReturn_subset` and `avoidsBelow_invariant` in
[Avoidance](EntropyRealPowers/Avoidance.lean).

### Expansion, distortion and Lemma 8.1

Names in the next three paragraphs are relative to `RealPowers.Avoidance`.
The input condition `Safe` means that the first $k$ inputs lie in
`away`, the part of the invariant interval at distance at least
`margin` $=e^\alpha/2$ from the critical point. In
[Avoidance](EntropyRealPowers/Avoidance.lean), `repels_off_critical`
checks the periodic hypothesis of Proposition 4.2.
`away_expansion` and `decay_exists` give the constants in `Decay`.
`safe_of_avoids` and `safe_before_return` give the two types of
segments to which they apply.

[QuotientEstimates](EntropyRealPowers/QuotientEstimates.lean) records
`Decay.return_before` and `Decay.return_last` with the same constant
`Decay.returnConstant`. Only the second estimate uses the last
image as a factor. `Decay.pullback`, `Decay.distortion_partial` and
`Decay.distortion` give the distortion estimate with the constant
in the manuscript. The formulas for the local derivatives are
`RealPowers.T_local_formulas` and `RealPowers.T_log_deriv` in
[ExpansionFormulas](EntropyRealPowers/ExpansionFormulas.lean).

[DistortionInverse](EntropyRealPowers/DistortionInverse.lean) gives
another proof useful for the series. First bound the derivative of
the signed inverse product by a geometric sum in `Decay.curv_partial`
and `Decay.P_deriv_bound`. Then Cauchy's mean value theorem applied
to the logarithm of its modulus and the forward iterate gives
`Decay.log_distortion`. This controls changes of the logarithm by
the distance between the two final images. The estimates we need for
gaps and series are `Decay.relative_growth` and `Decay.small_inverse`.

For **Lemma 8.1** the construction of a finite cover is explicit.

1. [Avoidance](EntropyRealPowers/Avoidance.lean) proves
   `avoidsBelow_gap` from Lemma 4.1. For an interval meeting $X_e$,
   `Avoidance.separation_time` stops when the image of some point
   first lies at least $e^\alpha/2$ from the image of a chosen point
   of $X_e$. This works even if the endpoints lie on the same side of
   the critical point.
2. [AvoidGaps](EntropyRealPowers/AvoidGaps.lean) obtains a gap of
   uniform size at this scale by compactness in
   `Avoidance.uniform_gap`. Pulling back its center gives
   `Avoidance.relative_gaps`.
3. [AvoidLength](EntropyRealPowers/AvoidLength.lean) defines
   `Avoidance.Covered` and `Avoidance.LengthZero` using finite lists
   of closed intervals. At each step `Avoidance.repeated_cover`
   removes the relative gap and keeps the two remaining intervals.
   Their total length decreases geometrically. The conclusions are
   `avoidsBelow_length_zero` and `noStrictReturn_length_zero`.
   `Avoidance.LengthZero.omits` rules out nondegenerate intervals.
   [QuotientEstimates](EntropyRealPowers/QuotientEstimates.lean)
   proves `Avoidance.LengthZero.image` for arbitrary Lipschitz
   maps on a set with these finite covers.

### Lemma 8.2

[QuotientSeries](EntropyRealPowers/QuotientSeries.lean) proves the
Lipschitz bound individually for every inverse product, with the same
constant for all lengths. Before separation use the derivative bound.
After separation split the product there, since its first part is
already bounded by a constant times the initial distance. The relevant
declarations are `Avoidance.Decay.P_lipschitz`,
`Avoidance.Decay.orbitSum_lipschitz` and
`Avoidance.Decay.series_lipschitz`. At a periodic minimum,
`Avoidance.orbitSum_split` splits the series after **any** return to
equality. This yields `Avoidance.quotientAt_periodic` even for a
multiple of the least period.

[QuotientStopped](EntropyRealPowers/QuotientStopped.lean) defines
`Avoidance.joined` at every starting point by two sums.
`Avoidance.beforeTerm` keeps exactly the terms before the first
return. `Avoidance.lastTerm` contributes at most one nonzero term
to the correction of the denominator. The identities are
`Avoidance.joined_finite`, `Avoidance.joined_infinite` and
`Avoidance.joined_series`. The absolute tail and denominator
estimates in [QuotientEstimates](EntropyRealPowers/QuotientEstimates.lean)
are `Avoidance.Decay.tail_bound`, `Avoidance.Decay.stopped_tail_bound`
and `Avoidance.Decay.denominator_error`, uniform for $0\le t\le1$.

For continuity we fix $0<t<1$. In `Avoidance.joined_long_limit`,
dominated convergence applies to both sums since a constant times
$t^j$ bounds the term of index $j$. This includes sequences containing
points with no return. [Quotient](EntropyRealPowers/Quotient.lean)
handles each fixed return time in `Avoidance.joined_fixed_limit`.
The filter argument `Avoidance.tendsto_by_excluding` combines these
cases. At a strict return use `Avoidance.return_near_strict` and
`Avoidance.quotientAt_continuous`.

The two conclusions are `Avoidance.joined_continuous` and
`ReturnQuotient.image_length_zero`. The function satisfying all the
conditions is supplied by `hasReturnQuotients`.
[QuotientEstimates](EntropyRealPowers/QuotientEstimates.lean) proves
its uniqueness on the interval in `ReturnQuotient.eq_joined` and
the claimed Lipschitz bound in `ReturnQuotient.lipschitz_on_noStrictReturn`.

### The minimum at the right endpoint and Theorem 5.1

[LowerBoundStep](EntropyRealPowers/LowerBoundStep.lean) treats the
derivative at a strict return. `LowerBound.quotient_identity` and
`LowerBound.power_comparison` give the factors for comparing
the return sum at each intermediate point with its value at the
start. `LowerBound.term_bound` and `LowerBound.sum_bound` insert
these comparisons into the derivative. Proposition 7.1 and the
estimate for the denominator give `LowerBound.numerator_lt`
and `LowerBound.quotient_deriv_neg`.

[LowerBound](EntropyRealPowers/LowerBound.lean) first uses
`LowerBound.anchor` at $M$. If some value were smaller, Lemma 8.2
would give a positive intermediate level omitted by the exceptional
image. `LowerBound.last_level` chooses its last occurrence. The
negative derivative then gives strictly smaller values immediately
to its right by `LowerBound.smaller_near`, a contradiction.
The minimum assertion is `LowerBound.endpoint_minimum`. For a fixed
starting point $s>0$, `LowerBound.interior_weight` takes $e=s/2$.
At fixed finite return time the set of weights satisfying the inequality
is closed, giving both endpoints in `returnBound_of_estimates`.

### Two parameter derivatives and Lemma 8.3

* For **Theorem 1.3**, [Critical](EntropyRealPowers/Critical.lean)
  separates the parameter ranges in `FirstHit.param_cases`. At a
  periodic critical point, `return_sum_nonpos` and `periodic_sum_pos`
  compare the value at zero with the value at one fixed positive
  starting point. This preserves strict positivity in
  `positiveTransversality_of_bounds`.
* For **Lemma 8.3**, [Accumulation](EntropyRealPowers/Accumulation.lean)
  proves `Accumulation.positive_at_zero`, `Accumulation.regular_on`
  and `Accumulation.no_return`. Without a preimage, the upper half
  of a small interval starting at zero would be in $X_e$, contrary
  to `avoidsBelow_gap`. This gives `Accumulation.exists_hit`.
  Choosing the last minimum before the hit in
  `Accumulation.preimage_of_hit` gives all strict inequalities in
  `smallPreimages`.
* For **Theorem 1.4**, [Continuation](EntropyRealPowers/Continuation.lean)
  defines `Continues` for a local branch $y(u)$ in the original
  coordinate. The translated starting point is $s(u)=y(u)-u$.
  `Preimage.exists_continuation`, `Continues.unique`,
  `Continues.analytic` and `Continues.velocity` justify using this
  function and differentiating it. [Speed](EntropyRealPowers/Speed.lean)
  applies Theorem 5.1 at $t=1$ in `ReturnBound.speed` and combines
  this with existence in `speed_of_returnBound`.

The final forms `positive_transversality` and `speed_of_preimages`
are in [AnalyticResults](EntropyRealPowers/AnalyticResults.lean).

## Section 14 · A positive last part

[Period](EntropyRealPowers/Period.lean) defines `Model.PeriodData`
after scaling the first meeting to one. This structure carries the
witness sign through the current length. Proposition 14.4 needs only
this part of the induction hypothesis. The estimate at shorter periods
is added in `Model.BadCycle` for the negative suffix case. The two
steps are combined in `Model.sign_and_cycles` in
[Induction](EntropyRealPowers/Induction.lean), where
`Model.cycle_bound` gives the estimate for every negative cycle.
[PeriodSplit](EntropyRealPowers/PeriodSplit.lean) identifies the
middle point $v=g_E(x)$ in `Model.PeriodData.prefix_segment`
and `Model.PeriodData.suffix_segment`. The inverse derivative and
curvature sum split by `Model.PeriodData.P_at_x` and
`Model.PeriodData.H_at_x`.

* **Lemma 14.1.** [PositiveTransfer](EntropyRealPowers/PositiveTransfer.lean)
  defines `Positive.h`. The chain of lower bounds is
  `Model.Domain.transfer_lower` and `Model.transfer_linear` for a
  nonempty branch. Strict decrease and the cubic exponential correction
  are `Positive.h_decreases` and `Positive.transfer_exp`.
  The proof differentiates the product of the gap with the exponential.
  This also works where the gap is nonpositive.
* **Lemma 14.2.** In [PositiveOrder](EntropyRealPowers/PositiveOrder.lean)
  the names are relative to `Model.PeriodData`.
  `prefix_signed_inside` proves extension throughout $(-1,1)$, and
  `prefix_signed_minus_one` adds the missing left endpoint. Together
  these cover $[-1,v^\alpha]$ since $0<v<1$. The two required
  inequalities are `prefix_minus_one_le` and `prefix_minus_root_le`.
  The proof of the second uses `prefix_of_suffix_positive`.
* [PositiveChord](EntropyRealPowers/PositiveChord.lean) gives
  `Model.PeriodData.suffix_chord` and `Model.PeriodData.prefix_chord`.
  Assuming the cycle estimate fails, `Model.PeriodData.positive_failure`
  derives every field of `Positive.Failure` in
  [PositiveData](EntropyRealPowers/PositiveData.lean). In this structure
  $q$ is the derivative denoted by $d_0$ in the manuscript.
* **Lemma 14.3.** [PositiveFunctions](EntropyRealPowers/PositiveFunctions.lean)
  supplies the logarithmic variable through `Positive.h_in_length`.
  [PositiveLong](EntropyRealPowers/PositiveLong.lean) uses the prefix
  estimate at $-1$. The long interval would imply
  `Positive.Failure.middle_lt_one`, and `Positive.log_ratio` controls
  the quotient of the two hyperbolic sines. The conclusion
  `Positive.Failure.length_lt` gives the slightly stronger $L<8/3$.
* **Proposition 14.4.** [Positive](EntropyRealPowers/Positive.lean)
  applies the second prefix estimate at $-x^\alpha$ in
  `Positive.Failure.near_bound` and `Positive.Failure.short_strict`.
  [PositiveGrowth](EntropyRealPowers/PositiveGrowth.lean) proves
  `Positive.fixed_proportions` and `Positive.short_comparison`
  by comparing derivatives at fixed proportions of the two lengths.
  The endpoint $L=8/3$ is treated in
  [PositiveEndpoint](EntropyRealPowers/PositiveEndpoint.lean) by
  `Positive.endpoint_factor`, `Positive.endpoint_product`,
  `Positive.endpoint_denominator` and `Positive.endpoint_quadratic`.
  `Positive.Failure.impossible` yields `Model.positiveLastPart`.

## Section 17 · Compensation and the uniform bound

[ChainCompensation](EntropyRealPowers/ChainCompensation.lean) proves
**Lemma 17.4** in `Displacement.compensation`. For
$\alpha\ge1/2$ use `Displacement.sinh_scaling`. For $\alpha<1/2$
and $v\le4/3$, `Displacement.E_negative` and
`Displacement.E_positive` differentiate weighted products. This gives
`Displacement.E_pair`. The comparison `Displacement.sinh_ratio`
uses the estimate of Section 14 at logarithmic length $2u$.

[ChainUniform](EntropyRealPowers/ChainUniform.lean) contains the scalar
part of **Proposition 17.5**. `Displacement.common_time` chooses a single
$v$ for both inequalities. In the case $c_*<D_*$,
`Displacement.short_start` gives $\tau_0<7/3$ and a lower bound
for $c_*$. We may use $v=1/4$ by `Displacement.ρ_quarter` and
`Displacement.quarter_bound`. Here the elementary estimate
$E(1/4)\ge15/16$ allows the universal lower bound $3$ for the
ceiling. The identity `Displacement.E_sub` puts the two factors in
the form needed for Lemma 17.4. The scalar conclusions are
`Displacement.uniform_start` and `Displacement.uniform`.

[ChainEnd](EntropyRealPowers/ChainEnd.lean) applies both estimates
to a chain in `Model.BadCycle.uniform_tau`. It includes the initial
cycle as well as every later cycle.
