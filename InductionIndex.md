# The sign on an inverse branch and the induction on periods

Theorems 1.3 and 1.4 both follow from a lower bound for a finite sum
of inverse derivatives. Why does the sign of the second derivative
of a branch enter this problem? Differentiating the sum gives a new
sum over shorter segments. Each coefficient has the sign of a second
derivative on one of those segments. We explain how to find the segments
and how to prove the sign without assuming the first return bound.

All names below are in `RealPowers`. The
[proof index](ProofIndex.md) links the numbered results to the
statements in the source.

## The two coordinates

In [Basic.lean](EntropyRealPowers/Basic.lean), `family ℓ c` is
$f_c(x)=|x|^\ell+c$. We use `K ℓ c` for the set of points with
bounded forward orbit. In Sections 5–21 we translate the critical
value to zero. Writing $z=x-c$, we get

$$
T(z)=f_c(z+c)-c=|z+c|^\ell,\qquad
a=-c,\qquad M=T(0)=a^\ell.
$$

The critical point is now $a$. In the main part of the analytic
argument we work with $-a_*<c<-1$ and suppose the cycles of $T$ with
**positive minimum** are repelling. This is `RepelsPositive` in
[Orbit.lean](EntropyRealPowers/Orbit.lean). A cycle through zero is
allowed. This distinction matters when we apply the estimate at a
periodic critical point.

Write $z_j=T^j(s)$, $\alpha=1/\ell$, $\delta=1-\alpha$ and
$\eta=\min(\alpha,\delta)/2$. A segment is specified by the starting
point and the number of steps. For instance, $P_{ij}$ is
`P (T ℓ c) ((T ℓ c)^[i] s) (j-i)`. In
[Sums.lean](EntropyRealPowers/Sums.lean) we use

$$
P_{ij}=\frac{1}{(T^{j-i})'(z_i)},\qquad
C_{ij}(t)=\sum_{k=i}^{j-1}t^{k-i}P_{ik}.
$$

In particular $C_{0d}$ only needs derivatives up to time $d-1$.

### What happens at a critical landing?

For $y=z_d>0$ on a regular segment we have

$$
K_{0d}=\sum_{i=1}^d\frac{P_{id}}{z_i},\qquad H_{0d}=yK_{0d}.
$$

The name `curv` distinguishes this sum from the bounded set `K`.
If $y=0$, the last inverse derivative is singular. The expression
we need at the endpoint is the product `Py`. For $d\ge1$ we use

$$
P_{0d}z_d=\alpha P_{0,d-1}(z_{d-1}+c),\qquad
H_{0d}=1+K_{0,d-1}\alpha(z_{d-1}+c).
$$

At $z_{d-1}=-c$ these formulas give zero and one, respectively.
[Products.lean](EntropyRealPowers/Products.lean) proves the first identity.
[Curvature.lean](EntropyRealPowers/Curvature.lean) uses the second one
in the definition of `H`. In particular `Py_hasDerivAt` requires
regularity only up to time $d-1$. It proves that the derivative of the
extended product in $s$ is $1-\delta H_{0d}$.

## Which shorter segments occur?

Keep $n$ fixed and suppose $s>0$ and $z_i>s$ for $0<i<n$.
By `P_hasDerivAt` and `C_hasDerivAt`,

$$
-\frac{1}{\delta}\frac{d}{ds} C_{0n}(t)
 =\sum_{j=1}^{n-1}\sum_{h=1}^{j}t^j\frac{P_{hj}}{z_h}.
$$

For each pair $(h,j)$ choose the **last** minimum of $z_h,\ldots,z_j$.
If it occurs at $i$, ties on the left are allowed and ties on the
right are excluded. Equivalently,

$$
l(i)<h\le i\le j<p(i),
$$

where $l(i)$ is the last earlier index strictly below $z_i$ and
$p(i)$ is the first later index at or below $z_i$, stopping at $n$.
[Minimum.lean](EntropyRealPowers/Minimum.lean) proves that these
rectangles partition the triangle. On a rectangle, split
$P_{hj}=P_{hi}P_{ij}$ and $t^j=t^i t^{j-i}$. This gives

$$
-\frac{1}{\delta}\frac{d}{ds} C_{0n}(t)
  =\sum_{i=1}^{n-1}t^i K_{l(i),i} C_{i,p(i)}(t).
$$

See `decomposition_at_minimum` in [Rising.lean](EntropyRealPowers/Rising.lean)
and `derivative_by_minima` in
[OrbitEstimates.lean](EntropyRealPowers/OrbitEstimates.lean).
If $n$ is the first return to $[0,s]$, the intermediate points are
distinct. The index $p(i)$ then ends the first return from $z_i$.
This is where a sign on the ascending segment and an estimate on the
following return can be used together.

## From an inverse branch to a word

In [Model.lean](EntropyRealPowers/Model.lean), `D : Model` records
$\ell,c$, the standing hypotheses and a positive unit $r$.
Thus `D.f x` is $T(rx)/r$. The operation `D.rescale q hq` replaces
$r$ by $rq$. This lets us use the minimum of a cycle as the unit
when we compare branches. The equalities for changing the unit are
in [Units.lean](EntropyRealPowers/Units.lean) and
[Rescale.lean](EntropyRealPowers/Rescale.lean).

A word $W$ records the signs along the orbit in forward order.
The value `true` means that the input lies to the left of the
critical point. The last letter is undone first.

| Expression | Meaning |
| --- | --- |
| `D.g W y` | Ordinary inverse at the terminal value $y$ |
| `D.Domain W y` | Every root in the inverse is taken at a positive input |
| `D.G W u` | Signed inverse with the last root replaced by $u$ |
| `D.SignedDomain W u` | The prefix can be inverted after that affine step |
| `D.Pval W y` | Derivative of the ordinary inverse |
| `D.Hval W y` | $H$ on the segment ending at $y$ with these signs |

For $y>0$ the signed arguments $y^\alpha$ and $-y^\alpha$ correspond
to $W$ and `flipLast W`. We also use $u=0$. This explains why a
`Witness` specifies only the signs before the last step. The first
realization may start at a negative point. The second one starts in
$[0,y]$, ends at or below $y$, and has intermediate points above $y$.

[Witness.lean](EntropyRealPowers/Witness.lean) constructs an analytic
inverse on a regular segment and proves that any continuous local
inverse through the same point agrees with it nearby. If $g(y)=s$
and $T^m(s)=y$, the two identities

$$
(\log|g'|)'(y)=-\delta K_{0m}
             =-\frac{(T^m)''(s)}{((T^m)'(s))^2}
$$

relate the three conclusions of Theorem 5.2. The segment in
Theorem 5.2 supplies its own witness in Proposition 5.3.

## The first meeting and the smallest intermediate point

In [Meeting.lean](EntropyRealPowers/Meeting.lean), continue the inverse
by increasing the terminal value $v$ from $y$. All intermediate values
$z_i(v)$ remain greater than $v$ until the first equality. For a word
of length at least two, `first_meeting` proves existence of such a
first time $t$. No inverse root vanishes there. The word splits as
$W=AC^j$ with $A$ nonempty, $j\ge1$ and $C$ a cycle at $t$.
For a single letter `one_letter_below` proves the conclusion for
every finite $v>y$.

There is a useful way to see the role of the geometric mean in
Proposition 6.2. Suppose $y>0$ and $b$ is the smallest intermediate
point at the initial endpoint. By logarithmic expansion on a suffix
([LogExpansion.lean](EntropyRealPowers/LogExpansion.lean)), before the
first meeting we have

$$
\frac{d}{dv}\big(v z_i(v)\big)=z_i(v)+vP_{im}(v)>0.
$$

For an index meeting at $t$ this gives $t^2>y z_i(y)\ge yb$.
Consequently $\sqrt{yb}$ is strictly inside the interval of continuation.
In [IntermediateScale.lean](EntropyRealPowers/IntermediateScale.lean),
`geometric_mean_before` proves this statement and checks the intermediate
heights through that value. The sign there and the comparison of
nonlinearities give $H_{0m}\ge 1-(y/b)^{\alpha/2}$ at $y$.
[ScaleBound.lean](EntropyRealPowers/ScaleBound.lean) includes the endpoint
$y=0$ by the extension of $H$.

## Why there is no circular dependence

The proof uses two statements of different strengths. For the sign at
all lengths up to $m$ we use `D.SignThrough m`. For the inequality

$$
H_C\ge \min\{h_0,(1+\alpha)|P_C|\}
$$

at all negative cycles of period at most $m$ we use `D.CyclesThrough m`.
Here a negative cycle has negative inverse derivative, and its minimum
is positive. The constant `D.threshold` is $h_0$.

In [Period.lean](EntropyRealPowers/Period.lean), `joint_induction`
starts with the sign at length one and the empty assertion about
periods at most zero. The step from $m$ to $m+1$ has two parts.

1. Assume the sign through length $m+1$ and the cycle estimate through
   period $m$. Apply `period_step` to include period $m+1$.
2. Use the cycle estimate just obtained and the sign through length
   $m+1$. Apply `sign_step` to include length $m+2$.

[Induction.lean](EntropyRealPowers/Induction.lean) gives the resulting
theorem `Model.sign_and_cycles`. The two inputs to each step are explicit
in `Model.cycle_step` and `Model.next_sign`. The latter is stated
in [OrbitEstimates.lean](EntropyRealPowers/OrbitEstimates.lean).

### The sign step

In [SignStep.lean](EntropyRealPowers/SignStep.lean) write the word as
$AC^j$ at its first meeting and use the meeting as unit. It suffices
to prove $H_W(1)\ge0$. Indeed, on a nonempty regular inverse word the
quantity $K$ is strictly decreasing in the terminal value, as proved
in [InverseCalculus.lean](EntropyRealPowers/InverseCalculus.lean).
Thus $K$ at the original, smaller terminal value is strictly positive.

If the suffix preserves orientation, the witness produces a witness
for the shorter prefix. If it reverses orientation, the same witness
gives a second realization of $A$ with terminal value strictly between
$1$ and $G_C(-1)$. Both $A$ and $C$ are shorter than $W$.
The [comparison of inverse branches](ComparisonIndex.md) gives
$|P_C|H_A(1)\le H_C$. The identity for repeated turns in
`Pieces.nonnegative` then gives the desired weak inequality.

### The period step

Apply the first meeting argument to a negative cycle $R$ of period
$m$. In units of the meeting its original minimum is $0<x<1$.
The structure `PeriodData` contains the witness sign through $m$,
the cycle, its sign and the splitting $R=AC^j$. If the suffix
preserves orientation, `positiveLastPart` in
[Positive.lean](EntropyRealPowers/Positive.lean) proves the estimate
from these data. The [density and return guide](DensityIndex.md)
explains this case.

For a suffix which reverses orientation, suppose the estimate fails.
The structure `BadCycle` adds the estimate through $m-1$ and both
strict inequalities expressing the failure. The rest of the argument
proves that these data are inconsistent.

## The first displacement

Write $p=|P_C|$, $\lambda=P_A(1)$ and $L=-\log x$. Proposition 15.1
first gives $\lambda>x$. We mention two useful details of its proof.

* [PrefixQuadratic.lean](EntropyRealPowers/PrefixQuadratic.lean)
  proves the scalar estimate
  $1-(1+L)e^{-L}\le 2L^2/(4+2L+L^2)$ for $L\ge0$ by differentiating
  the single quotient
  $e^L(4+2L-L^2)/((1+L)(4+2L+L^2))$.
  The numerator of its derivative is $-e^L L^2(4+L^3)$, and the
  quotient equals one at zero.
* If $\lambda\le x$, the estimate on the gap at the partner and
  the tangent estimate at the original minimum give incompatible
  inequalities. The lemmas `separated` and `multiplier_lower`
  write them as $p(2+\delta L)<L$ and $L<p(2+\delta L)$.

[PrefixPosition.lean](EntropyRealPowers/PrefixPosition.lean)
also gives $G_A(0)<0$ and $1-g_A(1)\ge2p\lambda$.
[LogEstimates.lean](EntropyRealPowers/LogEstimates.lean) states
Lemma 16.1 in terms of ordinary derivatives. In the calculation
we use the same estimates with denominators cleared.
[FirstFactor.lean](EntropyRealPowers/FirstFactor.lean) and
[FirstChoice.lean](EntropyRealPowers/FirstChoice.lean) retain the
dependence on $v_0$ in the upper bound $\Omega E(v_0)^2$.
[FirstDisplacement.lean](EntropyRealPowers/FirstDisplacement.lean)
proves the scalar implication, and
[FirstCycle.lean](EntropyRealPowers/FirstCycle.lean) applies it
to the original cycle.

At the meeting the absolute derivative of the whole inverse is
$p^j\lambda$. Since the suffix reverses orientation, $j$ is odd.
The lower bound $2p\lambda$ for the gap, together with the upper
bound for the displacement divided by $p^j\lambda$, excludes $j\ge3$.
Thus $R=AC$ by [SingleTurn.lean](EntropyRealPowers/SingleTurn.lean).
In [MeetingEstimates.lean](EntropyRealPowers/MeetingEstimates.lean),
`Cycle.single_turn_of_failure` gives the whole implication, starting from
the induction hypotheses at the original minimum.

## Why the splitting must stop

[ChainDefs.lean](EntropyRealPowers/ChainDefs.lean) represents a finite
chain by `D.Chain A C N t`. The first cycle is $C$ at one. The last
cycle is $N$ at $t$. Every further meeting removes the same nonempty
prefix $A$, leaves one negative turn and lies beyond the previous
partner. The initial chain has $N=C$ and $t=1$.

The displacement at the last minimum is

$$
\tau_k=\frac{t-g_A(t)}{t\,|P_N(t)|\,P_A(t)}.
$$

The comparison of adjacent intervals bounds the change in this quotient.
The factor $E(v_0)^2$ saved at the first displacement compensates for
the change, by Lemma 17.4. In
[ChainEnd.lean](EntropyRealPowers/ChainEnd.lean),
`BadCycle.uniform_tau` gives $\tau_k\le\mathcal T$ for **every** chain.
Consequently `BadCycle.pair` supplies the hypotheses of the
[last meeting argument](LastIndex.md) in units of $t$.

Choose a chain with the least possible period of its last cycle.
This uses the well-ordering of the natural numbers in
`NegativeCycle.exists_terminal_chain` in
[ChainScale.lean](EntropyRealPowers/ChainScale.lean).
By `LastPair.extend` the last cycle has another splitting with prefix
$A$. Restoring the unit gives a longer chain with a strictly shorter
last cycle. This contradicts the choice of the period.
`Model.excludeBadCycles` in [Induction.lean](EntropyRealPowers/Induction.lean)
uses exactly this contradiction.

## Returning to the parameter

[AnalyticResults.lean](EntropyRealPowers/AnalyticResults.lean) applies
the sign and the estimate at the smallest intermediate point to the
[first return argument](DensityIndex.md). The resulting `first_return_bound`
is uniform in the return time. Two different uses of this result explain
the two main theorems.

* At a periodic critical point, nearby small positive starting points
  have the same return time. The formula with the minima shows that
  the return sum is nonincreasing in the starting point there. Its
  value at zero is at least its value at a fixed small positive point,
  which is strictly positive. [Critical.lean](EntropyRealPowers/Critical.lean)
  makes this comparison before taking the derivative ratio at $t=1$.
  [CriticalPeriod.lean](EntropyRealPowers/CriticalPeriod.lean)
  gives the full polynomial at the least period. The
  [entropy argument](EntropyIndex.md) uses the ratio to continue
  finite lists of signs to smaller parameters.
* When all cycles repel, take a pair $(s_0,d)$ as in (1.5).
  [MovingPreimage.lean](EntropyRealPowers/MovingPreimage.lean)
  keeps its signs fixed. For the resulting $s(c)=x(c)-c$ one has
  $-s'(c_0)=C_{0d}(1)$. The endpoint is zero, so the first return
  inequality gives $s_0\le 2a_*^\ell s_0^\eta C_{0d}(1)$.
  Multiplying by $\eta s_0^{-\eta}/(2a_*^\ell)$ gives precisely
  the speed estimate. The availability of arbitrarily small $s_0$
  lets us force a collision in an arbitrarily short parameter interval.

[Main.lean](EntropyRealPowers/Main.lean) concludes the two arguments
on the real parameter line.
