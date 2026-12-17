# Tangents, visits and comparisons of inverse branches

This guide matches the conclusions of Lemma 9.1, Sections 11–13, Lemma
16.3 and Lemmas 17.2–17.3 of
[the article](docs/entropy-and-hyperbolicity-real-powers.tex)
with their Lean statements. The deduction of Theorem 1.1 is in the
[entropy index](EntropyIndex.md).

```lean
import EntropyRealPowers.ComparisonBounds
import EntropyRealPowers.ChainComparison
import EntropyRealPowers.OrderBounds
import EntropyRealPowers.Induction

open RealPowers

#check tangent_bounds
#check Model.Comparison.bounds
#check Displacement.order_bounds
#check Model.adjacent_distortion
#check Model.Chain.comparison
```

## How to read the statements

We use the namespace `RealPowers`. The dynamical statements below are in
`RealPowers.Model`. The scalar estimates for Sections 11–13 are in
`RealPowers.Comparison`. The structure `Model.Comparison` describes the two
realizations in Proposition 10.2.

In [Model.lean](EntropyRealPowers/Model.lean), `D : Model` fixes the
parameter, order and positive unit of length. It includes the standing
hypothesis that cycles of positive minimum repel. In these units `D.f`
is the translated map. We write `D.g W` for the ordinary inverse of a
word and `D.G W` for its signed inverse. Their domains are `D.Domain W`
and `D.SignedDomain W`. The notation `flipLast C` means $\overline C$,
and `turns W j` means $W^j$. The predicate `D.High x n t` tests only
the times $0<i<n$.

For a negative cycle $C$ of minimum one, write $G=G_C$,
$p=|P_C(1)|$ and $H_C=H_C(1)$. The adjacent periodic minimum $\beta$
is `D.partner C 1`. Its signed argument is $b=\beta^\alpha$. Thus
$S=G(b)$ and $Z=G(-1)$. In comparisons `D.Pval C 1` and `D.Hval C 1`
are the derivative of the ordinary inverse and $H_C$, respectively.

The induction hypothesis (i) is `D.SignThrough m`. For example,
`Cycle.H_pos` in [Cycles.lean](EntropyRealPowers/Cycles.lean) gives
$H_C>0$ when the length is at most $m$. The induction closes in
[Induction.lean](EntropyRealPowers/Induction.lean), where `sign_through`
and `cycle_bound` recover both estimates at arbitrary lengths.

## Lemma 9.1. Estimates from a tangent and a chord

[Tangent.lean](EntropyRealPowers/Tangent.lean) proves `tangent_bounds`
for a function $G$ which is $C^3$, has nonzero derivative and has
nonnegative Schwarzian derivative at every point of the closed segment
between $u$ and $v$. The segment `uIcc u v` allows either order of its
endpoints. The quantity `halfN G u` is $G''(u)/(2G'(u))$, and
`tangentFactor G u v` is $D=1-(v-u)k_G(u)$.

| Conclusion | Field or theorem |
| --- | --- |
| $D>0$ | `TangentBounds.pos` |
| Derivative bound (9.5) | `TangentBounds.deriv_le` |
| Both chord bounds (9.6), for $v\ne u$ | `TangentBounds.chord` |
| The same bounds multiplied by $\lvert v-u\rvert$, including $v=u$ | `TangentBounds.chord_lower` and `TangentBounds.chord_upper` |
| Comparison of $k_G(u)$ and $k_G(v)$ for $u<v$ in (9.7) | `TangentBounds.halfN_le` |

Concavity of $1/\sqrt{|G'|}$ gives the two tangent inequalities at
opposite endpoints. Their product in `tangentFactor_pair` gives (9.7)
after cancellation. For the chords, the proof applies the mean value
theorem to $G(u+t(v-u))$ and $t/(A+t(B-A))$. The two choices of the
positive endpoint values $A,B$ correspond to the chord and tangent of
$1/\sqrt{|G'|}$. In [InverseCalculus.lean](EntropyRealPowers/InverseCalculus.lean),
`Domain.tangent` and `SignedDomain.tangent` apply the lemma to the two
kinds of inverse.

## Section 11. The partner of a negative cycle

### Lemma 11.1. The adjacent periodic minimum

The results in this subsection are methods of `NegativeCycle`. They
are proved for a general positive minimum $y$. Taking $y=1$ gives the
normalization of the article. The theorem `NegativeCycle.adjacent_minimum`
in [ComparisonResults.lean](EntropyRealPowers/ComparisonResults.lean)
combines the recursion, convergence, return interval and intermediate
heights in the original notation.

* [PartnerRecursion.lean](EntropyRealPowers/PartnerRecursion.lean)
  iterates the ordinary inverse of $\overline C$. The point
  `D.turnPoint C 1 i` is $t_i^\ell$. At each stage `stage_flip` and
  `stage_signed` give the required domains. The recursion follows from
  `turnPoint_succ` and `G_neg_root`. Theorems `stages_increase`,
  `stages_bounded` and `stages_tendsto` give strict increase and convergence
  to $\beta$.
* [Partner.lean](EntropyRealPowers/Partner.lean) gives the corresponding
  assertions for the arguments $t_i$ in `arguments_increase`,
  `arguments_tendsto` and `root_lt`. In particular $b>1$.
  For (11.1), `partner_left` gives $G(-b)=\beta$, `partner_periodic`
  gives $F(\beta)=\beta$ and `return_image` gives the entire equality
  $F([G(b),\beta])=[0,\beta]$.
* The endpoint cases are included in `intermediate_ge`. The strict
  conclusion when $F(x)<\beta$ is `intermediate_high`. The theorem
  `partner_minimum` controls every iterate of $\beta$.

### Lemma 11.2. The two possible periods

[PartnerPeriod.lean](EntropyRealPowers/PartnerPeriod.lean) proves
`NegativeCycle.partner_period`. It supplies a cycle $N$ at $\beta$ and
the two alternatives $\overline C=N$ with positive inverse derivative
or $\overline C=N^2$ with negative inverse derivative.
`Cycle.least` in [Cycles.lean](EntropyRealPowers/Cycles.lean) identifies
the length with the least period. The supplementary strict inequality
at the argument $b$ on the original decreasing branch is
`NegativeCycle.left_high`. It remains strict even though $F(G(b))=\beta$.

### The word of visits and Lemma 11.3

[PartnerBranches.lean](EntropyRealPowers/PartnerBranches.lean) identifies
the branch following each visit in `NegativeCycle.right_branch` and
`NegativeCycle.visits`. In [PartnerVisits.lean](EntropyRealPowers/PartnerVisits.lean),
`exists_entry_word` removes copies of $\overline C$ from the end of $A$
while keeping the prefix nonempty. The remaining word $B$ has no such
shorter prefix. Theorems `NegativeCycle.entry_prefix` and
`NegativeCycle.turns_between` show why the same decomposition works
for both terminal values.

[ComparisonVisits.lean](EntropyRealPowers/ComparisonVisits.lean) gives
`Comparison.decompose` with $A=B\overline C^j$. The structure `VisitList`
retains the two original realizations. Theorems `VisitList.first` and
`VisitList.other_first` give the two prefixes with intermediate points
above $\beta$. The second endpoint lies strictly between $t_j^\ell$
and $t_{j+1}^\ell$ by `VisitList.other_point`. The quantities `visitArg`
and `visitH` are $t_i$ and $H_i$. In particular `VisitList.visitH_zero`
identifies $H_0$ with $H_A(1)$.

Equation (11.2) is `VisitList.entry_bound`, including $j=0$. It follows
from `NegativeCycle.entry_bound` in [Entry.lean](EntropyRealPowers/Entry.lean).
Here `entry_limit` and `entry_sign` give the endpoint and sign needed
on the opposite branch. The companion estimate (11.3) is
`NegativeCycle.k_min`.

For one more visit, `StepData.L_pos`, `StepData.factors`,
`StepData.derivative_le`, `StepData.point_le` and `StepData.ratio_le`
in [EntryStep.lean](EntropyRealPowers/EntryStep.lean) give (11.4) and
the estimate of the logarithmic derivative. Equation (11.5) uses
`VisitList.step_eq` for the equality and `StepData.step_le` for the
upper bound, with a nonnegative upper bound on $H_{i+1}$.

## Section 12. Space for a landing

### Lemma 12.1. Displacement in two turns

[ComparisonPower.lean](EntropyRealPowers/ComparisonPower.lean) proves
(12.1) as `power_lower`. In [SpaceGap.lean](EntropyRealPowers/SpaceGap.lean),
`nextArgument` is $f_k$. The structure `Comparison.Displacement` keeps
the positivity of both denominators together with `grow` and `shrink`.
Its field `grow` and theorem `Displacement.grow_linear` give both
inequalities in (12.2). The field `shrink` gives (12.3).

In [SpaceModel.lean](EntropyRealPowers/SpaceModel.lean),
`NegativeCycle.displacement_at` applies to every $1\le t\le b$ and
every upper bound $k_0\ge \sigma(1-H_C)$. This includes the replacement
of $k$ by $k_0$ in both $f_k$ and the denominator of (12.3). For the
linear lower bound in (12.2) use equality $k_0=k$.

At $t=1$, `NegativeCycle.first_displacement` and `Displacement.gap`
give the two rightmost inequalities in (12.4). The proof of
`NegativeCycle.gap` uses `next_argument_mem` and the decrease of $G$
to obtain the remaining comparison $1-G(t_1)\le 1-S$.
`NegativeCycle.gap_pos` records positivity of the denominator.
[MeetingEstimates.lean](EntropyRealPowers/MeetingEstimates.lean)
gives the complete inequalities in `NegativeCycle.two_displacements`
and `NegativeCycle.partner_gap`.

### Lemma 12.2. Space for a landing

[SpaceLanding.lean](EntropyRealPowers/SpaceLanding.lean) takes $H_C>0$
from `Cycle.H_pos`. The conclusions are separate for the two signs.

| Cycle | Lean theorem | Conclusions |
| --- | --- | --- |
| Negative | `NegativeCycle.negative_landing` | $G(t_1)\ge0$ and $p^2\le1/2$ |
| Positive | `Cycle.positive_landing` | $G_C(-1)\ge0$ and $P_C\le1/2$ |

For a positive segment from $x\in[0,1)$ to $v\in[1,\beta)$ with
intermediate points above one,
`NegativeCycle.high_terminal` in [PartnerBranches.lean](EntropyRealPowers/PartnerBranches.lean)
gives the strict lower bound $v$ at all intermediate times.
[SpacePositive.lean](EntropyRealPowers/SpacePositive.lean) proves
$x<S$ in `NegativeCycle.positive_lt`. The theorem
`NegativeCycle.positive_space` proves the endpoint belongs to the
signed domain and $G_A(b)\le S$. These are both clauses of (12.5).
[Space.lean](EntropyRealPowers/Space.lean) specializes them to
`Model.Comparison` and records further consequences, including `p_small`,
`p_lt`, `p_le_H` and the estimates `gap` and `grow`.

## Section 13. Comparison with a negative cycle

[Cut.lean](EntropyRealPowers/Cut.lean) defines `M₀`, `h₀`, `A₀` and
`P₀` from (13.1). The fixed cut $P=13/23$ is `P₀`. The functions
`firstTest α p` and `Q α p` have the arguments in this order.
[ComparisonResults.lean](EntropyRealPowers/ComparisonResults.lean)
uses the two realizations of the prefix directly in
`Comparison.small_multiplier`, `Comparison.intermediate_multiplier`
and `Comparison.large_multiplier`. The construction of the list of visits
is part of each proof.

### Lemma 13.1. Small inverse multiplier

The full range $p\le 1/(1+\alpha)$ and $H_C\ge(1+\alpha)p$
appears in `VisitList.small_visit` in
[ComparisonBounds.lean](EntropyRealPowers/ComparisonBounds.lean).
The first inequality is written $(1+\alpha)p\le1$.
The result is $H_i\le J(t_i)$ for every $i\le j$. At $i=0$, use
`VisitList.visitH_zero` and `visitArg_zero` from
[ComparisonVisits.lean](EntropyRealPowers/ComparisonVisits.lean).
Then `J_one` in
[ComparisonStep.lean](EntropyRealPowers/ComparisonStep.lean) gives
$H_A(1)\le1+\alpha$. The theorem `small_result` in
[ComparisonCases.lean](EntropyRealPowers/ComparisonCases.lean)
then gives both conclusions, including $pH_A(1)\le H_C$.
The application `VisitList.small` uses the smaller range $p\le1/M_0$,
where the required bound on $H_C$ follows from `CycleBound`.
The induction inequality is `small_step` in
[ComparisonSmall.lean](EntropyRealPowers/ComparisonSmall.lean).

### Checking the numerical constants

In [LogRemainder.lean](EntropyRealPowers/LogRemainder.lean), the theorem
`Numerics.odd_remainder` works with any number of terms. If $0\le x\le s<1$,
the derivative of the remainder for half the logarithm is
$x^{2n}/(1-x^2)$. Replacing the denominator by $1-s^2$ and integrating
the power gives $s^{2n+1}/((2n+1)(1-s^2))$. For $n=6$,
`Numerics.six_terms` gives (13.4) and `Numerics.exponential_example`
checks $e^{1.696}<5.48$ using the two lower sums. The later numerical
estimates use a seven-term sum and a geometric remainder in
[NumericsLog.lean](EntropyRealPowers/NumericsLog.lean).

### Lemma 13.2. Inequalities at the cut

The four assertions are separate theorems in
[CutInequalities.lean](EntropyRealPowers/CutInequalities.lean).

| Equation | Lean declaration |
| --- | --- |
| (13.5) | `cut_entry` |
| (13.6) | `cut_medium` |
| (13.7), including strict positivity | `cut_large` |
| (13.8) | `cut_later` |

After clearing positive denominators, the proofs in
[CutNumerators.lean](EntropyRealPowers/CutNumerators.lean) write the
numerators as sums of nonnegative products of distances to endpoints.
Lean verifies the identities with exact rational coefficients on both
sides of $\alpha=3/4$.

### Lemma 13.3. Intermediate inverse multiplier

`VisitList.medium_visit` gives the induction bound $1+4\alpha/3$.
`VisitList.medium_upper` gives $H_A(1)\le h_0/P$ both for zero visits
and for a nonempty list, using `medium_entry` and `medium_last_step` in
[ComparisonMedium.lean](EntropyRealPowers/ComparisonMedium.lean).

The scalar theorem `medium_result` in
[ComparisonCases.lean](EntropyRealPowers/ComparisonCases.lean)
applies to every $H\le h_0/P$. Its first conclusion with $H=h_0/P$
gives the strict inequality $h_0/P<1+\alpha$ in (13.9). Its second
conclusion with $H=H_A(1)$ gives $pH_A(1)\le H_C$.
`VisitList.medium` retains the two bounds needed in Proposition 10.2.

### Lemma 13.4. A power estimate

[ComparisonCoth.lean](EntropyRealPowers/ComparisonCoth.lean) gives
`coth_bound` with $\operatorname{arctanh}(\alpha/W)$ written as
$\frac12\log((1+\alpha/W)/(1-\alpha/W))$. For $0<\alpha<1$
the proof works for every $W\ge3/2$, including the range $W\ge2\alpha$
in the article. Comparing logarithms and differentiating gives a
polynomial inequality in $1/W$. The equivalent estimate `power_bound`
is convenient for the next application.

### Lemma 13.5. Large inverse multiplier

[ComparisonForce.lean](EntropyRealPowers/ComparisonForce.lean) gives the
necessary inequality `Displacement.necessary` for a general argument.
The two choices of argument lead to the following conclusions.

* In [SpaceModel.lean](EntropyRealPowers/SpaceModel.lean),
  `NegativeCycle.first_test` gives (13.10) if $G(t_1)\ge0$.
  For the next argument (13.11) would contradict `Q_pos`.
  The strict conclusions $G(t_2)<0$ and $S<0$ are
  `NegativeCycle.second_negative` and `NegativeCycle.forced_negative`.
* Under the two realization hypotheses, `VisitList.forced` in
  [ComparisonBounds.lean](EntropyRealPowers/ComparisonBounds.lean)
  gives all four facts $B=C$, $j=1$, $A=C\overline C$ and $G(t_1)>0$.
  Here the last inequality is strict.

### Lemma 13.6 and Proposition 10.2

[ComparisonOneVisit.lean](EntropyRealPowers/ComparisonOneVisit.lean)
defines `R`, `e` and the left side `target` of (13.12). The theorem
`one_visit` proves its nonnegativity whenever $p>0$,
`firstTest α p ≤ 0` and $h_0\le h\le1$. The proof also works without
the supplementary upper bound $p<1$.

[ComparisonFinal.lean](EntropyRealPowers/ComparisonFinal.lean) treats the
two signs of the nonlinearity. In
[ComparisonCases.lean](EntropyRealPowers/ComparisonCases.lean),
`StepData.one_visit_result` combines the two estimates, and
`VisitList.large` applies them to the forced word. Finally,
[ComparisonBounds.lean](EntropyRealPowers/ComparisonBounds.lean)
proves `Model.Comparison.bounds`, both inequalities in (10.3),

$$
H_A(1)\le 1+\alpha,\qquad pH_A(1)\le H_C.
$$

The first realization only needs $g_A(1)<1$. The nonnegativity
hypothesis is on the second realization $g_A(v)$.

## Lemma 16.3. Dependence on the critical order

[DisplacementDefs.lean](EntropyRealPowers/DisplacementDefs.lean)
defines `Displacement.κ₀` and `Displacement.Ω` using the exact expressions
of Section 16. Set $w=\alpha^2$. In
[LastDisplacements.lean](EntropyRealPowers/LastDisplacements.lean),
`Last.ceiling w` is $\mathcal T$ of (16.8) and `Last.κ w` is an upper
bound on the exact coefficient $\kappa$.

[OrderBounds.lean](EntropyRealPowers/OrderBounds.lean) proves
`Displacement.order_bounds`. The bounds are grouped here by range.

| Range | Bounds | Declarations |
| --- | --- | --- |
| $0<\alpha<1$ | $\kappa\le7/6$, $3<\mathcal T<5.48$, $\Omega\le\mathcal T$ | `κ₀_upper`, `Last.ceiling_lower`, `Last.ceiling_upper`, `Ω_le` |
| $w\le9/16$ | The logarithmic bound (16.9) with the exact $\kappa$ | `κ₀_log` |
| $w>9/16$ | $\kappa=1$ and $\mathcal T<3.74$ | `κ₀_high` and `Last.ceiling_high` |

[OrderKappa.lean](EntropyRealPowers/OrderKappa.lean) proves the
comparison `κ₀_le` and the supplementary estimate `ceiling_four`
for $w\le1/6$. For $w\le9/16$,
[OrderLength.lean](EntropyRealPowers/OrderLength.lean) bounds the
difference of logarithms by controlling its derivative. This gives
`L₀_improvement`, `L₀_le` and `exp_floor`, including
$1-e^{-L_0}\le0.931$. The two polynomial inequalities `gain_bound`
and `gain_cubic` in [OrderLow.lean](EntropyRealPowers/OrderLow.lean)
lead to `Ω_low`.

For the upper range, [OrderRate.lean](EntropyRealPowers/OrderRate.lean)
proves $2x^2\le\sinh^2 x+x\tanh x$ for $x\ge0$ in `hyperbolic_rate`.
This determines the sign of the derivative in `highProduct_mono` in
[OrderHigh.lean](EntropyRealPowers/OrderHigh.lean). The resulting
endpoint comparison gives `Ω_high`. The transition $w=9/16$ belongs
to the lower range in the definition of $\mathcal T$.

## Lemmas 17.2 and 17.3. Repeated copies of the prefix

[ChainDefs.lean](EntropyRealPowers/ChainDefs.lean) describes (17.1)
by `Model.Chain`. The initial case represents zero meetings. Each
subsequent meeting keeps the same prefix $A$ and passes beyond the
preceding partner. The functions `chainTau` and `chainCoeff` are
$\tau_k$ in (17.2) and $c_*$, in units of the original minimum.

**Lemma 17.2.** In [ChainDistortion.lean](EntropyRealPowers/ChainDistortion.lean)
`Model.distortion_ge_one` proves the lower bound $1\le\mathcal D(a,b)$.
`Model.adjacent_distortion` proves the product inequality of (17.3).
Applying the two lower chord estimates at the common endpoint $b$
cancels the nonlinearity there. This gives `Model.adjacent_chords`,
the same comparison after canceling the square roots.

**Lemma 17.3.** In [ChainComparison.lean](EntropyRealPowers/ChainComparison.lean),
`Model.Chain.comparison` takes $Y=e^{2u}$ with $u>0$, so the last
minimum is strictly above one. It proves both the positivity
$A_u-c_*B_u>0$ and the quotient bound (17.4),

$$
\frac{\tau_k}{\tau_0}\le
\frac{e^u\sinh u}{B_u(A_u+\alpha^2 B_u)}
\frac{A_u-c_*B_u}{A_u}.
$$

Here $A_u=\cosh(\alpha u)$ and $B_u=\sinh(\alpha u)/\alpha$.
The hypotheses include the increasing prefix at one with $g_A(1)<1$
from Section 16. Its initial point may be negative.

The proof keeps the terminal value fixed at one in
[ChainFixed.lean](EntropyRealPowers/ChainFixed.lean).
Write $s=f_i(1)$, $n=|f_i'(1)|$ and $g=g_A$. The theorem
`Model.Chain.fixed` propagates the lower bound $c_*$ on
$1-\delta H_{C_i}(1)+2n/(s-g(s))$ and an upper bound by the initial
value on

$$
\frac{(Y-s)(s-g(s))}{n(g(Y)-g(s))}.
$$

Using `adjacent_quotients` for this last expression incorporates the
distortion of all adjacent intervals in one induction.
[ChainTransfer.lean](EntropyRealPowers/ChainTransfer.lean) then uses
the two tangents and the opposite branch to move the terminal point to
$Y$. The theorems `Model.Chain.last_quotient` and
`Model.Chain.first_quotient` combine the last displacement and the bound
on the whole interval. This also covers the case of one meeting.
