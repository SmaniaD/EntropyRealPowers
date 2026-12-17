# The two last inverse branches

This guide covers Lemma 17.1 and every numbered result in Sections 18–21 of
[the article](docs/entropy-and-hyperbolicity-real-powers.tex).
All declaration names below are relative to `RealPowers`. One import is enough
for the whole argument.

```lean
import EntropyRealPowers.LastExtend

open RealPowers

#check LastPair.first
#check LastPair.order
#check LastCase.impossible
#check LastPair.extend
#print axioms LastPair.extend
```

The increasing word $A$ of the article is usually called `W` in these
modules. `C` is the decreasing word. The notation `Last.A D W y` means
$1-\delta H_W(y)$. The opposite word $\overline C$ is `flipLast C`, and
`turns C j` concatenates $j$ copies of $C$. The ordinary and signed inverses
are `D.g` and `D.G`. At a regular point `Model.Domain.deriv_g` identifies
`D.Pval W y` with $g_W'(y)$.

[LastPair.lean](EntropyRealPowers/LastPair.lean) records the input from
the chain in `LastPair`. [LastFirst.lean](EntropyRealPowers/LastFirst.lean)
adds a common interval in `LastWindow`. If the increasing word meets at its
endpoint, `LastWindow.increasing_case` gives `LastCase`, the hypotheses used
in Sections 19–21. The final step in
[LastExtend.lean](EntropyRealPowers/LastExtend.lean) proves that a pair with
these initial estimates must allow one more splitting. The induction uses
this conclusion at a longest chain.

## The positive landing of Section 17

**Lemma 17.1.** `Last.LandingAt.estimates` in
[LastWindowEstimates.lean](EntropyRealPowers/LastWindowEstimates.lean)
gives the closed interval of signed arguments and the three estimates for
$H_B(y)$, $yP_B(y)$ and $H_{\overline B}(t)$. The proofs in
[LastLandingBase.lean](EntropyRealPowers/LastLandingBase.lean) take the
periodic minimum as unit. The estimate at the opposite endpoint uses a
one-sided limit because an intermediate point there can equal the minimum.
[LastLandingScale.lean](EntropyRealPowers/LastLandingScale.lean) restores
the factor $t$ in the derivative with respect to logarithmic length.

## Section 18. Which inverse meets first?

| Result | Lean statements |
| --- | --- |
| Lemma 18.1, common interval | `LastPair.first`, `LastWindow.common_length`, `LastWindow.common_derivatives` and `LastPair.beta` |
| Lemma 18.2, distance to the partner | `LastPair.hc_estimate` and `LastPair.log_beta` |
| Lemma 18.3, sign on the decreasing word | `LastWindow.decreasing_tail` in [LastPositiveTail.lean](EntropyRealPowers/LastPositiveTail.lean) |
| Lemma 18.4, negative suffix on the increasing word | `LastWindow.negative_alternative` in [LastNegativeTail.lean](EntropyRealPowers/LastNegativeTail.lean) and `LastWindow.negative_description` |
| Lemma 18.5, exclusion of a double turn | `LastWindow.no_double` and `LastWindow.increasing_tail` in [LastDouble.lean](EntropyRealPowers/LastDouble.lean) |
| Lemma 18.6, identification of the prefix | `LastWindow.identify` and `LastWindow.identification_of_prefix` |
| Proposition 18.7, order of the meetings | `LastWindow.one_copy`, `LastWindow.extension_at` and `LastPair.order` |

To include words of length one, `LastPair.first` initially stops both
branches at $e^2$ if necessary. The length estimate excludes this endpoint.
Thus a first meeting exists on at least one branch. The assertion that it
precedes any meeting of the other branch remains meaningful when that
branch has no meeting. In `LastPair.order`, maximality enters only through
the absence of a further splitting.

The proof of [the common interval bound](EntropyRealPowers/LastCommon.lean)
uses $s=1-g_W(1)$ and $\lambda=P_W(1)$. The function $I$ and
polynomial $D$ of Lemma 18.1 are `Last.integral` with
coefficient $\alpha^2$ and `Last.scale` in
[LastIntegral.lean](EntropyRealPowers/LastIntegral.lean). Both common
interval formulas are in
[LastWindowEstimates.lean](EntropyRealPowers/LastWindowEstimates.lean).
[LastBeta.lean](EntropyRealPowers/LastBeta.lean) gives the two partner
bounds in a single expression by using $\min(p,1/2)$.

The proof of Lemma 18.6 in [LastNextVisit.lean](EntropyRealPowers/LastNextVisit.lean)
stops the increasing inverse at the **first** opposite preimage
$Z_N=g_{\overline N}(t)$. A second landing cannot start strictly between
$g_W(t)$ and $g_W(Z_N)$. Otherwise, at the end of the first word its
orbit would visit $(t,Z_N)$. The visit theorem forces all remaining signs
to be complete opposite turns, whose starting point is at least $Z_N$.
The comparison in [LastNextRoom.lean](EntropyRealPowers/LastNextRoom.lean)
and the signed chord of the other landing now give incompatible bounds on
the distance between the two starts. Thus the number of intervening
opposite turns is already zero in `LastWindow.identification_of_prefix`.

For the exclusion of three or more negative turns,
[LastConvex.lean](EntropyRealPowers/LastConvex.lean) applies the sign
theorem at each interior point, where the initial value remains positive.
Continuity includes the endpoint. [ScalarExtend.lean](EntropyRealPowers/ScalarExtend.lean)
squares the length inequality and uses a polynomial bound for the
hyperbolic cosine.

## Section 19. The partner

| Result | Lean statements |
| --- | --- |
| Lemma 19.1, derivative at a positive landing | `Last.LandingAt.derivative_lt` and `Last.Landing.Positive.meeting` |
| Lemma 19.2, large derivative and diagonal estimate | `Last.LandingAt.coeff_strong` and `Last.LandingAt.diagonal` |
| Lemma 19.3, separation of minima | `Last.separation` in [LastSeparation.lean](EntropyRealPowers/LastSeparation.lean) and `Last.separation_scaled` |
| Proposition 19.4, meeting at the partner | `LastCase.at_partner` and `LastCase.cycle_later` in [LastAtPartner.lean](EntropyRealPowers/LastAtPartner.lean), combined in `LastCase.partner_meeting` |

The meeting estimate $qg'(q)\le e(q-g(q))/2$ is proved by induction on
the length of the word in
[LastLandingMeet.lean](EntropyRealPowers/LastLandingMeet.lean).
[LastLandingLarge.lean](EntropyRealPowers/LastLandingLarge.lean) proves
the stronger coefficient estimate. The diagonal estimate allows any
$b_0<1$ below the endpoint coefficient when the derivative is at least
$1.85$, and always allows $b_0=\alpha^2$.

The proof of separation needs only that the smaller point is a minimum of
its forward orbit. `Last.rescale_zero` justifies the change of scale at
$\beta=0$ by a right limit. Proposition 19.4 includes both the strict order
of the meetings and at least one copy of the opposite word.

## Section 20. Lengths and derivatives

| Result | Lean statements |
| --- | --- |
| Lemma 20.1, derivative of the prefix | `LastCase.prefix_estimates`, from `LastCase.prefix_on` and `LastCase.prefix_derivative` in [LastTurnPrefix.lean](EntropyRealPowers/LastTurnPrefix.lean) |
| Lemma 20.2, three lengths | `LastCase.three_lengths`, including $0<h<1$, `Last.Data.Widths`, `Last.Bounds.tangent_eq` and `Last.width_product` |
| Lemma 20.3, lower bound for the length | `Last.Short.length_lower` in [LastShort.lean](EntropyRealPowers/LastShort.lean) and `LastCase.length_lower` |

[LastRealization.lean](EntropyRealPowers/LastRealization.lean) defines
`Last.measured` and `Last.measuredPrefix` from the original words.
If $A=B\overline C^j$, the variable `n` counts the $j-1$ copies left
in the prefix after the last one is removed. Evaluating the scaled
derivative at $Z=G_C(-1)$ gives $L$.
[LastLengths.lean](EntropyRealPowers/LastLengths.lean) adds the three
bounds by concavity of the hyperbolic tangent. The conclusion
$0.48<\log t$ precedes the weighted estimates of the next section.

## Section 21. Exclusion of the last meeting

| Result | Lean statements |
| --- | --- |
| Lemma 21.1, elimination of the inverse derivatives | `Last.eliminate_log` and `Last.eliminate` in [LastElimination.lean](EntropyRealPowers/LastElimination.lean) |
| Lemma 21.2, displacement and change of the derivative | `Last.gain_estimate` in [LastGain.lean](EntropyRealPowers/LastGain.lean) |
| Lemma 21.3, final inequality in two variables | `Last.scalar_pos` in [ScalarConcavity.lean](EntropyRealPowers/ScalarConcavity.lean) |
| Proposition 21.4, exclusion of the last meeting | `Last.exclude_partner` in [LastMeeting.lean](EntropyRealPowers/LastMeeting.lean) and `LastCase.impossible` in [LastCase.lean](EntropyRealPowers/LastCase.lean) |

`Last.eliminate` gives the product of real powers, the exponential
correction and $0<X<1$ for all `Last.Admissible` weights.
[ScalarDefinitions.lean](EntropyRealPowers/ScalarDefinitions.lean)
defines the two rows and both formulas for $G_0$. For $w\le 9/16$ both rows
include $U=0.93$. [ScalarEndpoints.lean](EntropyRealPowers/ScalarEndpoints.lean)
checks the fourteen endpoint quadratics by completing the square.
[NumericsLog.lean](EntropyRealPowers/NumericsLog.lean) bounds logarithms
and exponentials using rational arithmetic and a remainder estimate.

Finally `Last.scalar_comparison` bounds the difference of the logarithms
from below by the strictly positive scalar expression. This contradicts
`Last.eliminate_log`. The estimates used in this comparison are verified
for the actual inverses by `LastCase.measured_bounds`,
`LastCase.measured_chain`, `LastCase.measured_cycle` and
`LastCase.measured_prefix`.
