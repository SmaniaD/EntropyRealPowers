# Calculations in the historical introduction

Why do we need the sign of the derivative quotient at a critical return?
A nonzero derivative tells us the zero is simple. Its sign relative to
the spatial derivative tells us on which side of the parameter we will
find two preimages. The [manuscript](docs/entropy-and-hyperbolicity-real-powers.tex)
also compares the finite quotient with a sum along the infinite critical
orbit. We give the Lean declarations for these arguments below.

All names are relative to `RealPowers`. The results of other authors
cited for historical context are not hypotheses of the
[four proofs](EntropyRealPowers/StatementProofs.lean). Here we use
Theorem 1.3 where we need the sign for real orders. The
[index of numbered results](ProofIndex.md) follows its proof.

## On which side do we find the two preimages?

Suppose $0$ has least period $n$ at $c$. Put $D=(f_c^{n-1})'(c)$. The
quotient in Theorem 1.3 is positive and $D\ne0$. Multiplying by $D^2$
gives

$$
D\,\left.\frac{d}{du}f_u^n(0)\right|_{u=c}>0.
$$

In [HistoricalCrossing.lean](EntropyRealPowers/HistoricalCrossing.lean),
`direction_of_crossing` also gives $D f_u^n(0)<D f_u^n(z)$ for every
sufficiently small nonzero $z$ and every nearby $u$. Thus $D>0$ gives a
minimum crossing upwards and $D<0$ gives a maximum crossing downwards.

Take the solution $x(u)$ of $f_u^{n-1}(x(u))=0$ through $x(c)=c$, and put
$s(u)=x(u)-u$. Choose an interval around $c$ on which
$y\mapsto D f_u^{n-1}(y)$ is strictly increasing for every nearby $u$.
Then choose $r>0$ so that $f_u((-r,r))$ and $x(u)$ lie in this interval.
Consequently, for $|z|<r$,

$$
f_u^n(z)=0
\quad\Longleftrightarrow\quad f_u(z)=x(u)
\quad\Longleftrightarrow\quad |z|^\ell=s(u).
$$

This is `local_zero_equation`. Since $s(c)=0$ and $s'(c)<0$,
`disappearance_of_two_zeros` gives the whole set of solutions in $(-r,r)$.

| Parameter near $c$ | Solutions in $(-r,r)$ |
| --- | --- |
| $u<c$ | $s(u)^{1/\ell}$ and $-s(u)^{1/\ell}$ |
| $u=c$ | $0$ |
| $u>c$ | None |

At the collision the distance vanishes. In Theorem 1.4 we differentiate
a power of a **positive** distance. Pages 9–11 of the
[reading guide](docs/pdf/reading-the-lean-statements.pdf) explain
which preimage is continued in that situation.

## Why does the polynomial have a determinant formula?

Take $n=m+1$ with $m\ge1$. In `Pullback` the coordinate indexed by
$i\in\mathrm{Fin}\,m$ represents $x_{i+1}=f_c^{i+1}(0)$. The first
coordinate is the critical value and the terminal coordinate $x_n=0$
is fixed. Thus $h_n=0$ for a variation of these coordinates.

* [HistoricalPullbackDerivative.lean](EntropyRealPowers/HistoricalPullbackDerivative.lean)
  defines the signed inverse branches and proves that the orbit is a fixed
  point of $\Phi$. Differentiating the inverse gives
  $(D\Phi\,h)_i=(h_{i+1}-h_1)/f_c'(x_i)$ in the indexing of the paper.
  See `fixed`, `hasFDerivAt` and `fderiv_apply`.
* [HistoricalPullbackMatrix.lean](EntropyRealPowers/HistoricalPullbackMatrix.lean)
  writes the elimination as a product of two triangular matrices. The
  first has diagonal entries one. The second differs from the identity
  only in the first column. Its first diagonal entry is the sum of the
  weighted inverse derivatives.
* [HistoricalPullback.lean](EntropyRealPowers/HistoricalPullback.lean)
  proves $\det(I-tD\Phi)=Q(t)$. A zero in $(0,1]$ would give a real
  eigenvalue $1/t\ge1$ of $D\Phi$. Conversely, each such eigenvalue would
  give a zero. Since $Q(0)=1$, continuity gives the equivalence in
  `positive_iff_no_eigenvalue`.

## What does the arithmetic argument prove?

[HistoricalPolynomial.lean](EntropyRealPowers/HistoricalPolynomial.lean)
works with the integer power $z^d+c$, $d\ge2$. The polynomials $P_j$
are monic over $\mathbb Z$ for $j\ge1$. At a root of $P_n$, the parameter
and the number $b=P_{n-1}^{d-1}P_{n-1}'$ evaluated there are integral over
$\mathbb Z$. Since $P_n'=1+d b$ and $-1/d$ is not integral, `gleason`
gives $P_n'\ne0$. This applies even when $n$ is a multiple of the least
period.

The separate calculation `FirstRepetition.quotient` concerns a first
repetition $P_N=P_m$ with $N>m\ge1$. The two predecessors are distinct
and nonzero. In particular $m\ge2$, since $P_0=0$. Dividing their
equal $d$-th powers gives a nontrivial $d$-th root of unity. Over
$\mathbb C$ the polynomial identity `relation_factorization` reads

$$
P_N-P_m=\prod_{\omega^d=1}(P_{N-1}-\omega P_{m-1}).
$$

At the given parameter only the factor indexed by
$\omega=P_{N-1}(c)/P_{m-1}(c)$ vanishes. This is
`FirstRepetition.unique_vanishing_factor`. For the correspondence
$(w-c)^2=z^4$, `correspondence_four_two` gives the choices $c\pm z^2$.

## Finite quotients and the infinite series

Let $f=F_0$, $c=f(0)$ and $v(x)=\left.\partial_\tau F_\tau(x)\right|_0$.
The numerator of each summand follows the orbit of $0$ and the denominator
follows the orbit of $c$. In particular the first term is $v(0)$.
Whenever the last denominator is nonzero we have

$$
\frac{\left.\partial_\tau F_\tau^{m+1}(0)\right|_0}{(f^m)'(c)}
=\sum_{j=0}^m \frac{v(f^j(0))}{(f^j)'(c)}.
$$

[HistoricalSeriesFamily.lean](EntropyRealPowers/HistoricalSeriesFamily.lean)
proves this identity by the chain rule in `DifferentiableFamily.normalized_eq`.
For $F_\tau=f_{c+\tau}$ we have $v=1$. The equality `family_normalized_eq`
holds for every regular initial segment, including the segment ending at a
first return.

In [HistoricalSeries.lean](EntropyRealPowers/HistoricalSeries.lean),
`CriticalSummable` requires nonvanishing of every denominator as well as
summability of its absolute reciprocal. This matters because division by
zero has a value in Lean. If $v$ is bounded on the critical orbit, the
series converges absolutely to $J(f,v)$. If $J(f,v)\ne0$, the absolute
value of the finite quotient lies between $|J(f,v)|/2$ and $2|J(f,v)|$
for all sufficiently large $m$. The Collet–Eckmann lower bound implies
the required summability by comparison with a geometric series.

### Why can the limit be zero?

In [HistoricalSeriesConjugacy.lean](EntropyRealPowers/HistoricalSeriesConjugacy.lean)
we differentiate $F_\tau\circ h_\tau=h_\tau\circ f$ on the critical orbit.
Writing $\xi(x)=\left.\partial_\tau h_\tau(x)\right|_0$, we obtain
$v(x)=\xi(f(x))-f'(x)\xi(x)$ with $\xi(0)=0$.
Each negative term cancels the positive term of the preceding index.
The sum through $m$ is therefore $\xi(f^{m+1}(0))/(f^m)'(c)$.
At a first return the numerator is zero. Under critical summability
the denominator tends to infinity in absolute value. Thus boundedness
of $\xi$ along the critical orbit gives $J(f,v)=0$.

### Why do we get $2/3$ at the quadratic endpoint?

The orbit is $0\mapsto -2\mapsto 2\mapsto 2$. Only the first derivative
along the orbit of $-2$ is negative. In
[HistoricalQuadratic.lean](EntropyRealPowers/HistoricalQuadratic.lean)
we compute the quotient at every time,

$$
1-\sum_{j=1}^m 4^{-j}=\frac23+\frac{1}{3\cdot4^m}.
$$

This proves $J(f_{-2},1)=2/3$. The same number has a geometric meaning.
For $b(c)=(1+\sqrt{1-4c})/2$ the preimage $-b(c)$ coincides with $c$
at $-2$. Since $b'(-2)=-1/3$, the derivative of $c-(-b(c))$ is $2/3$
there. This is `quadratic_collision`.

The convention $g_a(x)=a-x^2$ gives the same two derivatives. Indeed,

$$
g_a^j(x)=-f_{-a}^j(-x).
$$

For the spatial derivative, the two minus signs come from the outer
reflection and the input $-x$. For the parameter derivative of the
critical orbit they come from the outer reflection and $c=-a$.
Consequently the change of convention preserves the summability
condition and every term of $J(f,1)$. See `reflected_parameter`,
`reflected_spatial`, `reflected_summability` and `reflected_J`.

## The length of a parameter interval

Two applications in [HistoricalCrossing.lean](EntropyRealPowers/HistoricalCrossing.lean)
explain the density argument. First, `kneading_constant` shows that every
critical image of positive index has constant nonzero sign on a connected
parameter set without attraction. Second, `parameter_length` gives

$$
c_1-c_0\le \frac{2a_*^\ell}{\eta}s(c_0)^\eta .
$$

Here the distance is continuous and nonnegative on the closed interval,
positive and analytic in its interior, and satisfies the speed estimate
except possibly on a countable set. The bound is independent of the time
needed to reach zero. This is why the argument can use successively
smaller initial distances.

```lean
import EntropyRealPowers

open RealPowers

#check Historical.disappearance_of_two_zeros
#check Pullback.det_DΦ
#check Pullback.no_real_eigenvalue_ge_one
#check HistoricalPolynomial.gleason
#check HistoricalPolynomial.relation_factorization
#check HistoricalPolynomial.FirstRepetition.unique_vanishing_factor
#check Historical.DifferentiableFamily.normalized_eq
#check Historical.InfinitesimalConjugacy.J_eq_zero
#check Historical.quadratic_collision
#check Historical.reflected_J
#check Historical.parameter_length
```
