# The 70 numbered results

The first column links to each statement in the [manuscript](docs/entropy-and-hyperbolicity-real-powers.tex).
The last column links to the corresponding declarations. All names are relative
to `RealPowers`. Some rows have more than one link because a statement
contains several conclusions or has a useful second formulation. The proofs
use the hypotheses in the surrounding sections of the article. The four
results of Section 1 have formulations in [Statements.lean](EntropyRealPowers/Statements.lean)
that import only Mathlib. [StatementProofs.lean](EntropyRealPowers/StatementProofs.lean)
proves each of the four propositions directly. The
[reading guide](docs/pdf/reading-the-lean-statements.pdf) explains
the Lean code line by line. Pages 12–15 pair Theorems 1.1–1.4 with
their complete Lean declarations, one theorem per page.

```lean
import EntropyRealPowers
open RealPowers

#check monotonicity_of_entropy
#print DensityOfHyperbolicity
#check density_of_hyperbolicity
#check transversality_at_period
#check preimage_speed_at_parameter
```

For the argument behind the table see the guides to
[entropy and laps](EntropyIndex.md),
[attraction, expansion and the quotient](DensityIndex.md),
[the sign and the induction](InductionIndex.md),
[the comparison of inverse branches](ComparisonIndex.md) and
[the last meeting](LastIndex.md).
The [historical introduction](HistoricalIndex.md) has a separate guide
to its unnumbered calculations.
The [audit](Audit.lean) checks the linked declarations and the axiom
dependencies of the library.

## The four results and their dynamical consequences

| Result | Statement | Lean declarations |
| --- | --- | --- |
| [Theorem 1.1](docs/entropy-and-hyperbolicity-real-powers.tex#L125) | Monotonicity of entropy | [`Statements.monotonicity`](EntropyRealPowers/StatementProofs.lean#L21), [`monotonicity_of_entropy`](EntropyRealPowers/Main.lean#L40), [`entropy_antitone`](EntropyRealPowers/Main.lean#L49) |
| [Theorem 1.2](docs/entropy-and-hyperbolicity-real-powers.tex#L140) | Density of hyperbolicity | [`Statements.hyperbolicity`](EntropyRealPowers/StatementProofs.lean#L29), [`density_of_hyperbolicity`](EntropyRealPowers/Main.lean#L61), [`hyperbolic_open_dense`](EntropyRealPowers/Main.lean#L65) |
| [Theorem 1.3](docs/entropy-and-hyperbolicity-real-powers.tex#L251) | Positive transversality | [`Statements.transversality`](EntropyRealPowers/StatementProofs.lean#L48), [`positive_transversality`](EntropyRealPowers/AnalyticResults.lean#L65), [`transversality_at_period`](EntropyRealPowers/CriticalPeriod.lean#L48) |
| [Theorem 1.4](docs/entropy-and-hyperbolicity-real-powers.tex#L362) | Speed of preimages | [`Statements.speed`](EntropyRealPowers/StatementProofs.lean#L55), [`speed_of_preimages`](EntropyRealPowers/AnalyticResults.lean#L75), [`preimage_speed_at_parameter`](EntropyRealPowers/MovingPreimage.lean#L70), [`Preimage.distance_spec`](EntropyRealPowers/MovingPreimage.lean#L30), [`Continues.distance_eq`](EntropyRealPowers/MovingPreimage.lean#L53) |
| [Proposition 2.1](docs/entropy-and-hyperbolicity-real-powers.tex#L918) | Persistence of a list of signs | [`persist_signs`](EntropyRealPowers/Words.lean#L93), [`persistence_of_signs`](EntropyRealPowers/Main.lean#L32) |
| [Proposition 2.2](docs/entropy-and-hyperbolicity-real-powers.tex#L1006) | Entropy and laps | [`PiecewiseStrictMonotone.entropy_and_laps`](EntropyRealPowers/LapSubdivision.lean#L106) |
| [Lemma 3.1](docs/entropy-and-hyperbolicity-real-powers.tex#L1165) | Attraction of the critical point | [`critical_attraction`](EntropyRealPowers/Attraction.lean#L101), [`zero_mem_basin_of_nonrepelling`](EntropyRealPowers/DensityBasin.lean#L188) |
| [Lemma 3.2](docs/entropy-and-hyperbolicity-real-powers.tex#L1229) | A scalar analytic implicit function | [`Neutral.analytic_implicit`](EntropyRealPowers/NeutralImplicit.lean#L92) |
| [Lemma 3.3](docs/entropy-and-hyperbolicity-real-powers.tex#L1257) | Local finiteness at fixed period | [`neutral_finite_on_compact`](EntropyRealPowers/Neutral.lean#L117), [`neutral_finite_exact_period`](EntropyRealPowers/DensityPeriods.lean#L105), [`neutral_countable`](EntropyRealPowers/Neutral.lean#L124) |
| [Lemma 4.1](docs/entropy-and-hyperbolicity-real-powers.tex#L1450) | Lengths of intervals | [`small_intervals`](EntropyRealPowers/ExpansionDistortion.lean#L267) |
| [Proposition 4.2](docs/entropy-and-hyperbolicity-real-powers.tex#L1530) | Expansion on finite orbit segments | [`expansion_on_compact`](EntropyRealPowers/Expansion.lean#L193) |

## First returns and their sums

| Result | Statement | Lean declarations |
| --- | --- | --- |
| [Theorem 5.1](docs/entropy-and-hyperbolicity-real-powers.tex#L1677) | A lower bound independent of the return time | [`first_return_bound`](EntropyRealPowers/AnalyticResults.lean#L60) |
| [Theorem 5.2](docs/entropy-and-hyperbolicity-real-powers.tex#L1744) | Sign on an inverse branch | [`sign_on_inverse`](EntropyRealPowers/AnalyticResults.lean#L44), [`analytic_inverse`](EntropyRealPowers/Witness.lean#L133) |
| [Proposition 5.3](docs/entropy-and-hyperbolicity-real-powers.tex#L1768) | Continuation using a second segment | [`witness_sign`](EntropyRealPowers/AnalyticResults.lean#L27) |
| [Proposition 5.4](docs/entropy-and-hyperbolicity-real-powers.tex#L1815) | Decomposition at the minimum | [`decomposition_at_minimum`](EntropyRealPowers/Rising.lean#L104), [`derivative_by_minima`](EntropyRealPowers/OrbitEstimates.lean#L89), [`FirstReturn.from_intermediate`](EntropyRealPowers/Minimum.lean#L72) |
| [Proposition 6.1](docs/entropy-and-hyperbolicity-real-powers.tex#L1881) | Expansion at the first return | [`firstReturn_expansion`](EntropyRealPowers/LogExpansion.lean#L192), [`log_expansion`](EntropyRealPowers/LogExpansion.lean#L222) |
| [Proposition 6.2](docs/entropy-and-hyperbolicity-real-powers.tex#L1966) | The smallest intermediate point | [`bound_at_smallest_intermediate`](EntropyRealPowers/OrbitEstimates.lean#L73), [`minimum_scale`](EntropyRealPowers/AnalyticResults.lean#L54), [`H_one`](EntropyRealPowers/Curvature.lean#L37) |
| [Proposition 7.1](docs/entropy-and-hyperbolicity-real-powers.tex#L2083) | An inequality for the successive minima | [`successive_minima_estimate`](EntropyRealPowers/ReturnEstimates.lean#L21), [`successive_minima`](EntropyRealPowers/Weight.lean#L295) |
| [Lemma 8.1](docs/entropy-and-hyperbolicity-real-powers.tex#L2240) | Orbits avoiding a neighborhood of zero | [`avoidsBelow_length_zero`](EntropyRealPowers/AvoidLength.lean#L156), [`noStrictReturn_length_zero`](EntropyRealPowers/AvoidLength.lean#L164) |
| [Lemma 8.2](docs/entropy-and-hyperbolicity-real-powers.tex#L2293) | Continuity and exceptional values | [`continuous_return_quotient`](EntropyRealPowers/ReturnEstimates.lean#L32), [`Avoidance.joined_continuous`](EntropyRealPowers/Quotient.lean#L114), [`ReturnQuotient.image_length_zero`](EntropyRealPowers/Quotient.lean#L158) |
| [Lemma 8.3](docs/entropy-and-hyperbolicity-real-powers.tex#L2469) | Accumulation of preimages | [`smallPreimages`](EntropyRealPowers/Accumulation.lean#L135) |

## The sign and the simultaneous induction

| Result | Statement | Lean declarations |
| --- | --- | --- |
| [Lemma 9.1](docs/entropy-and-hyperbolicity-real-powers.tex#L2674) | Estimates from a tangent and a chord | [`tangent_bounds`](EntropyRealPowers/Tangent.lean#L254) |
| [Lemma 9.2](docs/entropy-and-hyperbolicity-real-powers.tex#L2714) | First meeting | [`Model.first_meeting`](EntropyRealPowers/Meeting.lean#L166), [`Model.Meeting.split`](EntropyRealPowers/Meeting.lean#L211), [`Model.one_letter_below`](EntropyRealPowers/Meeting.lean#L111) |
| [Theorem 10.1](docs/entropy-and-hyperbolicity-real-powers.tex#L2817) | Estimate at the minimum of a negative cycle | [`Model.cycle_bound`](EntropyRealPowers/Induction.lean#L49), [`negative_cycle_estimate`](EntropyRealPowers/OrbitEstimates.lean#L61) |
| [Proposition 10.2](docs/entropy-and-hyperbolicity-real-powers.tex#L2863) | Comparison at a negative cycle | [`Model.Comparison.bounds`](EntropyRealPowers/ComparisonBounds.lean#L151), [`Model.allComparisons`](EntropyRealPowers/FirstCycle.lean#L29) |
| [Lemma 10.3](docs/entropy-and-hyperbolicity-real-powers.tex#L2886) | Passage to the next length | [`Model.next_sign`](EntropyRealPowers/OrbitEstimates.lean#L26) |
| [Proposition 10.4](docs/entropy-and-hyperbolicity-real-powers.tex#L2940) | Passage to the next period | [`Model.cycle_step`](EntropyRealPowers/Induction.lean#L34) |
| [Lemma 11.1](docs/entropy-and-hyperbolicity-real-powers.tex#L2984) | The adjacent periodic minimum | [`Model.NegativeCycle.adjacent_minimum`](EntropyRealPowers/ComparisonResults.lean#L27) |
| [Lemma 11.2](docs/entropy-and-hyperbolicity-real-powers.tex#L3050) | The two possible periods | [`Model.NegativeCycle.partner_period`](EntropyRealPowers/PartnerPeriod.lean#L120), [`Model.NegativeCycle.left_high`](EntropyRealPowers/PartnerPeriod.lean#L38) |
| [Lemma 11.3](docs/entropy-and-hyperbolicity-real-powers.tex#L3202) | Estimate at entry | [`Model.VisitList.entry_bound`](EntropyRealPowers/ComparisonVisits.lean#L88), [`Model.NegativeCycle.entry_bound`](EntropyRealPowers/Entry.lean#L141) |
| [Lemma 12.1](docs/entropy-and-hyperbolicity-real-powers.tex#L3319) | Displacement in two turns | [`Model.NegativeCycle.two_displacements`](EntropyRealPowers/MeetingEstimates.lean#L26), [`Model.NegativeCycle.partner_gap`](EntropyRealPowers/MeetingEstimates.lean#L40), [`Model.NegativeCycle.displacement_at`](EntropyRealPowers/SpaceModel.lean#L83), [`Comparison.Displacement.grow_linear`](EntropyRealPowers/SpaceGap.lean#L125), [`Comparison.Displacement.gap`](EntropyRealPowers/SpaceGap.lean#L183) |
| [Lemma 12.2](docs/entropy-and-hyperbolicity-real-powers.tex#L3389) | Space for a landing | [`Model.NegativeCycle.negative_landing`](EntropyRealPowers/SpaceLanding.lean#L131), [`Model.Cycle.positive_landing`](EntropyRealPowers/SpaceLanding.lean#L59), [`Model.NegativeCycle.high_terminal`](EntropyRealPowers/PartnerBranches.lean#L132), [`Model.NegativeCycle.positive_lt`](EntropyRealPowers/SpacePositive.lean#L27), [`Model.NegativeCycle.positive_space`](EntropyRealPowers/SpacePositive.lean#L83) |
| [Lemma 13.1](docs/entropy-and-hyperbolicity-real-powers.tex#L3488) | Small inverse multiplier | [`Model.Comparison.small_multiplier`](EntropyRealPowers/ComparisonResults.lean#L50), [`Model.VisitList.small_visit`](EntropyRealPowers/ComparisonBounds.lean#L31) |
| [Lemma 13.2](docs/entropy-and-hyperbolicity-real-powers.tex#L3588) | Inequalities at the cut | [`Comparison.cut_entry`](EntropyRealPowers/CutInequalities.lean#L21), [`Comparison.cut_medium`](EntropyRealPowers/CutInequalities.lean#L35), [`Comparison.cut_large`](EntropyRealPowers/CutInequalities.lean#L50), [`Comparison.cut_later`](EntropyRealPowers/CutInequalities.lean#L78) |
| [Lemma 13.3](docs/entropy-and-hyperbolicity-real-powers.tex#L3670) | Intermediate inverse multiplier | [`Model.Comparison.intermediate_multiplier`](EntropyRealPowers/ComparisonResults.lean#L61), [`Model.VisitList.medium_upper`](EntropyRealPowers/ComparisonBounds.lean#L74) |
| [Lemma 13.4](docs/entropy-and-hyperbolicity-real-powers.tex#L3768) | A power estimate | [`Comparison.coth_bound`](EntropyRealPowers/ComparisonCoth.lean#L130), [`Comparison.power_bound`](EntropyRealPowers/ComparisonCoth.lean#L109) |
| [Lemma 13.5](docs/entropy-and-hyperbolicity-real-powers.tex#L3806) | Large inverse multiplier | [`Model.NegativeCycle.first_test`](EntropyRealPowers/SpaceModel.lean#L137), [`Model.NegativeCycle.second_negative`](EntropyRealPowers/SpaceModel.lean#L144), [`Model.NegativeCycle.forced_negative`](EntropyRealPowers/SpaceModel.lean#L153), [`Model.Comparison.large_multiplier`](EntropyRealPowers/ComparisonResults.lean#L73) |
| [Lemma 13.6](docs/entropy-and-hyperbolicity-real-powers.tex#L3888) | One visit | [`Comparison.one_visit`](EntropyRealPowers/ComparisonOneVisit.lean#L139), [`Model.VisitList.large`](EntropyRealPowers/ComparisonBounds.lean#L126) |

## The two signs of the suffix

| Result | Statement | Lean declarations |
| --- | --- | --- |
| [Lemma 14.1](docs/entropy-and-hyperbolicity-real-powers.tex#L4108) | Transferring a lower bound | [`Positive.h_decreases`](EntropyRealPowers/PositiveTransfer.lean#L58), [`Model.Domain.transfer_lower`](EntropyRealPowers/PositiveTransfer.lean#L175), [`Model.transfer_linear`](EntropyRealPowers/PositiveTransfer.lean#L199), [`Positive.transfer_exp`](EntropyRealPowers/PositiveTransfer.lean#L160) |
| [Lemma 14.2](docs/entropy-and-hyperbolicity-real-powers.tex#L4189) | Order of the preimages | [`Model.PeriodData.prefix_signed_inside`](EntropyRealPowers/PositiveOrder.lean#L30), [`Model.PeriodData.prefix_signed_minus_one`](EntropyRealPowers/PositiveOrder.lean#L47), [`Model.PeriodData.prefix_minus_one_le`](EntropyRealPowers/PositiveOrder.lean#L55), [`Model.PeriodData.prefix_minus_root_le`](EntropyRealPowers/PositiveOrder.lean#L111) |
| [Lemma 14.3](docs/entropy-and-hyperbolicity-real-powers.tex#L4251) | The distance to the meeting | [`Model.PeriodData.positive_failure`](EntropyRealPowers/PositiveChord.lean#L129), [`Positive.Failure.length_lt`](EntropyRealPowers/PositiveLong.lean#L252) |
| [Proposition 14.4](docs/entropy-and-hyperbolicity-real-powers.tex#L4311) | Positive last part | [`Model.positiveLastPart`](EntropyRealPowers/Positive.lean#L94) |
| [Proposition 15.1](docs/entropy-and-hyperbolicity-real-powers.tex#L4565) | Position and derivative of the prefix | [`Model.PeriodData.negative_of_failure`](EntropyRealPowers/MeetingEstimates.lean#L53), [`Model.BadCycle.position`](EntropyRealPowers/PrefixPosition.lean#L175) |
| [Lemma 16.1](docs/entropy-and-hyperbolicity-real-powers.tex#L4703) | Tangent estimates in logarithmic coordinates | [`Model.Domain.tangent_estimates`](EntropyRealPowers/LogEstimates.lean#L32), [`Model.Domain.opposite_estimates`](EntropyRealPowers/LogEstimates.lean#L57), [`Displacement.two_tangents`](EntropyRealPowers/LogTangent.lean#L54), [`Displacement.opposite_tangent`](EntropyRealPowers/LogTangent.lean#L65) |
| [Lemma 16.2](docs/entropy-and-hyperbolicity-real-powers.tex#L4782) | First displacement | [`Displacement.first_displacement`](EntropyRealPowers/FirstDisplacement.lean#L71), [`Model.BadCycle.first`](EntropyRealPowers/FirstCycle.lean#L71) |
| [Lemma 16.3](docs/entropy-and-hyperbolicity-real-powers.tex#L4898) | Bounds depending on the order | [`Displacement.order_bounds`](EntropyRealPowers/OrderBounds.lean#L44) |
| [Proposition 16.4](docs/entropy-and-hyperbolicity-real-powers.tex#L5010) | Only one negative turn | [`Model.Cycle.single_turn_of_failure`](EntropyRealPowers/MeetingEstimates.lean#L64), [`Model.BadCycle.single_turn`](EntropyRealPowers/SingleTurn.lean#L100) |
| [Lemma 17.1](docs/entropy-and-hyperbolicity-real-powers.tex#L5040) | A positive landing | [`Last.LandingAt.estimates`](EntropyRealPowers/LastWindowEstimates.lean#L28) |
| [Lemma 17.2](docs/entropy-and-hyperbolicity-real-powers.tex#L5118) | Distortion on adjacent intervals | [`Model.distortion_ge_one`](EntropyRealPowers/ChainDistortion.lean#L29), [`Model.adjacent_distortion`](EntropyRealPowers/ChainDistortion.lean#L73), [`Model.adjacent_chords`](EntropyRealPowers/ChainDistortion.lean#L56) |
| [Lemma 17.3](docs/entropy-and-hyperbolicity-real-powers.tex#L5148) | Comparison along the sequence | [`Model.Chain.comparison`](EntropyRealPowers/ChainComparison.lean#L121) |
| [Lemma 17.4](docs/entropy-and-hyperbolicity-real-powers.tex#L5319) | An inequality for two displacements | [`Displacement.compensation`](EntropyRealPowers/ChainCompensation.lean#L165) |
| [Proposition 17.5](docs/entropy-and-hyperbolicity-real-powers.tex#L5370) | Uniform bound along the sequence | [`Model.BadCycle.uniform_tau`](EntropyRealPowers/ChainEnd.lean#L35) |

## The two last inverse branches

| Result | Statement | Lean declarations |
| --- | --- | --- |
| [Lemma 18.1](docs/entropy-and-hyperbolicity-real-powers.tex#L5602) | The common interval | [`LastPair.first`](EntropyRealPowers/LastFirst.lean#L149), [`LastWindow.common_length`](EntropyRealPowers/LastWindowEstimates.lean#L123), [`LastWindow.common_derivatives`](EntropyRealPowers/LastWindowEstimates.lean#L105), [`LastPair.beta`](EntropyRealPowers/LastBeta.lean#L161) |
| [Lemma 18.2](docs/entropy-and-hyperbolicity-real-powers.tex#L5676) | Distance to the partner | [`LastPair.hc_estimate`](EntropyRealPowers/LastPair.lean#L186), [`LastPair.log_beta`](EntropyRealPowers/LastBeta.lean#L165) |
| [Lemma 18.3](docs/entropy-and-hyperbolicity-real-powers.tex#L5740) | The last part of the decreasing inverse | [`LastWindow.decreasing_tail`](EntropyRealPowers/LastPositiveTail.lean#L101) |
| [Lemma 18.4](docs/entropy-and-hyperbolicity-real-powers.tex#L5832) | A negative last part for the increasing inverse | [`LastWindow.negative_alternative`](EntropyRealPowers/LastNegativeTail.lean#L148), [`LastWindow.negative_description`](EntropyRealPowers/LastExtend.lean#L76) |
| [Lemma 18.5](docs/entropy-and-hyperbolicity-real-powers.tex#L5917) | Excluding a double turn | [`LastWindow.no_double`](EntropyRealPowers/LastDouble.lean#L62), [`LastWindow.increasing_tail`](EntropyRealPowers/LastDouble.lean#L97) |
| [Lemma 18.6](docs/entropy-and-hyperbolicity-real-powers.tex#L6072) | Identification of the prefix | [`LastWindow.identification_of_prefix`](EntropyRealPowers/LastExtend.lean#L159) |
| [Proposition 18.7](docs/entropy-and-hyperbolicity-real-powers.tex#L6142) | Order of the two meetings | [`LastPair.order`](EntropyRealPowers/LastExtend.lean#L203), [`LastWindow.extension_at`](EntropyRealPowers/LastExtend.lean#L187) |
| [Lemma 19.1](docs/entropy-and-hyperbolicity-real-powers.tex#L6238) | Derivative at a positive landing | [`Last.LandingAt.derivative_lt`](EntropyRealPowers/LastLandingScale.lean#L98), [`Last.Landing.Positive.meeting`](EntropyRealPowers/LastLandingMeet.lean#L153) |
| [Lemma 19.2](docs/entropy-and-hyperbolicity-real-powers.tex#L6303) | A positive landing with large derivative | [`Last.LandingAt.coeff_strong`](EntropyRealPowers/LastLandingScale.lean#L82), [`Last.LandingAt.diagonal`](EntropyRealPowers/LastLandingScale.lean#L113) |
| [Lemma 19.3](docs/entropy-and-hyperbolicity-real-powers.tex#L6426) | Separation of two minima | [`Last.separation`](EntropyRealPowers/LastSeparation.lean#L139), [`Last.separation_scaled`](EntropyRealPowers/LastWindowEstimates.lean#L60) |
| [Proposition 19.4](docs/entropy-and-hyperbolicity-real-powers.tex#L6464) | Meeting at the partner | [`LastCase.partner_meeting`](EntropyRealPowers/LastExtend.lean#L34) |
| [Lemma 20.1](docs/entropy-and-hyperbolicity-real-powers.tex#L6664) | The derivative of the prefix | [`LastCase.prefix_estimates`](EntropyRealPowers/LastExtend.lean#L43), [`LastCase.prefix_derivative`](EntropyRealPowers/LastTurnPrefix.lean#L135) |
| [Lemma 20.2](docs/entropy-and-hyperbolicity-real-powers.tex#L6730) | The three lengths | [`LastCase.three_lengths`](EntropyRealPowers/LastExtend.lean#L52) |
| [Lemma 20.3](docs/entropy-and-hyperbolicity-real-powers.tex#L6831) | A lower bound for the length | [`LastCase.length_lower`](EntropyRealPowers/LastCase.lean#L107) |
| [Lemma 21.1](docs/entropy-and-hyperbolicity-real-powers.tex#L7014) | Elimination of the inverse derivatives | [`Last.eliminate_log`](EntropyRealPowers/LastElimination.lean#L180), [`Last.eliminate`](EntropyRealPowers/LastElimination.lean#L229) |
| [Lemma 21.2](docs/entropy-and-hyperbolicity-real-powers.tex#L7174) | Displacement and change of the derivative | [`Last.gain_estimate`](EntropyRealPowers/LastGain.lean#L293) |
| [Lemma 21.3](docs/entropy-and-hyperbolicity-real-powers.tex#L7342) | The final inequality in two variables | [`Last.scalar_pos`](EntropyRealPowers/ScalarConcavity.lean#L231) |
| [Proposition 21.4](docs/entropy-and-hyperbolicity-real-powers.tex#L7438) | Exclusion of the last meeting | [`LastCase.impossible`](EntropyRealPowers/LastCase.lean#L113), [`LastPair.extend`](EntropyRealPowers/LastExtend.lean#L221) |
