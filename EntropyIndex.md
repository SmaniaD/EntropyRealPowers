# Entropy and the number of laps

This is a guide to Section 2 of
[the article](docs/entropy-and-hyperbolicity-real-powers.tex).
The declarations below belong to the namespace `RealPowers` unless qualified
by `Dynamics` or `ExpGrowth`. To inspect the statements in Lean, use

```lean
import EntropyRealPowers.Main
import EntropyRealPowers.EntropyCore
import EntropyRealPowers.LapSubdivision

open RealPowers

#check monotonicity_of_entropy
#check monotonicity_of_entropy_of_transversality
#check persist_signs
#check PiecewiseStrictMonotone.entropy_and_laps
#check entropy_eq_critical_interval
```

## Theorem 1.1 and its input

[Main.lean](EntropyRealPowers/Main.lean) gives the full statement as
`monotonicity_of_entropy`, with the sole hypothesis $1<\ell$.
For the entropy comparison alone, use `entropy_antitone`.

In [Entropy.lean](EntropyRealPowers/Entropy.lean),
`monotonicity_of_entropy_of_transversality` deduces all four conclusions of
Theorem 1.1 from $1<\ell$ and the derivative inequality (1.3) at every first
return. The hypothesis `Transversality ℓ` is defined in
[Orbit.lean](EntropyRealPowers/Orbit.lean).
[AnalyticResults.lean](EntropyRealPowers/AnalyticResults.lean) proves
`transversality` from the full positivity statement of Theorem 1.3 using
`PositiveTransversality.ratio` in [Parameter.lean](EntropyRealPowers/Parameter.lean)
at $t=1$.

| Conclusion | Lean declaration |
| --- | --- |
| Entropy is nonincreasing on the real line | `entropy_antitone_of_transversality` |
| Entropy equals $\log 2$ for $c\le -a_*$ | `entropy_eq_log_two` |
| Entropy equals zero for $c\ge -1$ | `entropy_eq_zero` |
| Each lap count is nonincreasing on $[-a_*,c_+]$ | `lapCount_antitone_of_transversality` in [LapVisits.lean](EntropyRealPowers/LapVisits.lean) |

Only persistence of first visits uses the derivative inequality. The two
constant ranges, the entropy formula in terms of laps and the closing
remark of Section 2 all hold independently of this hypothesis.

## Conventions for entropy

[Basic.lean](EntropyRealPowers/Basic.lean) defines `family ℓ c` by
$f_c(x)=|x|^\ell+c$ and `K ℓ c` by boundedness of the forward orbit.
The notation `f^[n]` denotes iteration, including the identity at $n=0$.
The quantity `entropy ℓ c` is `topEntropy (family ℓ c) (K ℓ c)`.

[EntropySeparated.lean](EntropyRealPowers/EntropySeparated.lean) defines
`topEntropy f s` as `max 0 (Dynamics.coverEntropy f s)` with values in
`EReal`. The map is defined on the whole line, and the starting points
belong to $s$. For a nonempty set, `topEntropy_eq` identifies the result
with Mathlib's cover entropy. If $s$ is invariant, Mathlib's
`Dynamics.coverEntropy_restrict` in
`Mathlib.Dynamics.TopologicalEntropy.Semiconj` identifies this quantity
with the entropy of the self-map of $s$. For the empty set,
`topEntropy_empty` gives the value zero used in the article.

For $n\ge 1$, `Separated f s n ε t` requires a finite subset $t$ of $s$.
For every two distinct points of $t$, at some time $j<n$ their images
must be at distance at least $\varepsilon$. This is the condition
$d_n(x,y)\ge\varepsilon$. The number `separatedCount f s n ε` is
$N_n(f,\varepsilon)$. On a compact invariant set, `bddAbove_separated`
and `exists_max_separated` justify the maximum at positive scales.
By `exists_separated_cover` the open dynamical balls around a maximizing
set cover $s$. By `separated_sandwich` its cardinality lies between the
minimum cover sizes at radii $\varepsilon$ and $\varepsilon/2$.

Thus `topEntropy_eq_separated` proves the definition used in the article
for nonempty compact invariant sets,

$$
h_{\mathrm{top}}(f|_s)=\sup_{\varepsilon>0}
\limsup_{n\to\infty}\frac{\log N_n(f,\varepsilon)}{n}.
$$

Both `separatedGrowth` and `countGrowth` use `ExpGrowth.expGrowthSup`,
the upper limit of the normalized natural logarithms.

## The interval of bounded orbits

[Interval.lean](EntropyRealPowers/Interval.lean) proves `K_invariant`,
`K_compact` and `escape_of_not_mem_K`. The last statement gives convergence
to $+\infty$ for each unbounded orbit.

* The function `fixedHeight ℓ` is $x-x^\ell$. Its strict monotonicity
  on either side of `cusp ℓ`, together with `fixedHeight_cusp` and
  `fixedHeight_le_cPlus`, gives the maximum $c_+$ on $[0,\infty)$.
  Above this parameter, `K_empty_of_gt_cPlus` applies.
* For $c\le c_+$, `exists_large_fixed` gives a root $b$ on the decreasing
  side. By `fixedHeight_strictAntiOn` it is the largest nonnegative root.
  Theorems `large_fixed_eq`, `escape_of_gt_large_fixed` and
  `mem_K_iff_stays_in_interval` show that $b$ is fixed and $K_c$ consists
  of the points which stay in $[-b,b]$.
* The value `fixedHeight_aStar` gives the comparison
  `neg_large_fixed_le_iff`, namely $-b\le c$ precisely when $-a_*\le c$.
  The image formula `closed_interval_image` yields `K_eq_interval`
  in this range. The resulting criterion is `zero_mem_K_iff`.

## Proposition 2.1 and the first visits

`FirstHit f x m` means $f^m(x)=0$ and $f^i(x)\ne 0$ for all $i<m$.
In [Inverse.lean](EntropyRealPowers/Inverse.lean), `itinerary` records
the signs in forward order, with `true` for a negative point. The recursion
`invF` evaluates the tail of the list first. This recovers the backward
order of (2.1). The inequalities in that equation form the predicate
`Admissible`. The two directions of the correspondence are `FirstHit.inverse`
and `Admissible.firstHit` together with `Admissible.read`.

[Words.lean](EntropyRealPowers/Words.lean) proves `persist_signs` for every
$c_1\le c_2$. The proof of `Admissible.persist` proceeds by induction on the
word. The shorter inverse branch $y(u)$ exists throughout $[c_1,c_2]$ by
induction. At a zero of $u-y(u)$, `Admissible.crossing` gives a positive
derivative by the collision identity. If this function were nonnegative
at $c_1$ and negative at $c_2$, its last zero on this interval would have
positive values immediately to its right. Continuity would give a later
zero. This is the argument in `negative_of_upcrossings`.

## From turning points to equation (2.2)

[Lap.lean](EntropyRealPowers/Lap.lean) defines `laps` by maximality under
inclusion among all intervals of strict monotonicity, with either
orientation. The number `lapCount f s n` counts the laps of $f^n$ on $s$.
For a continuous map, `LapCuts.criterion` says that a closed subinterval
is an interval of injectivity exactly when it contains no cut in its
interior. Theorems `LapCuts.laps_eq` and `LapCuts.ncard_laps` identify the
laps as the intervals between consecutive endpoints and give their number.

| Step | Lean declarations |
| --- | --- |
| Remove redundant cuts from a finite subdivision | `IsSubdivision.erase` and `PiecewiseStrictMonotone.exists_lapCuts` in [LapSubdivision.lean](EntropyRealPowers/LapSubdivision.lean) |
| Propagate the criterion to iterates | `LapCuts.comp`, `LapCuts.iterate` and `LapCuts.mem_iterate_cuts` in [LapIterate.lean](EntropyRealPowers/LapIterate.lean) |
| Identify new cuts with first visits to zero | `familyCuts`, `mem_family_iterate_cuts`, `family_cuts_succ` and `lapCount_interval_eq` in [LapFamily.lean](EntropyRealPowers/LapFamily.lean) |
| Count visits on $K_c$ and compare parameters | `firstVisits_eq_interior`, `firstVisitCount_zero`, `lapCount_K_eq` and `firstVisitCount_antitone` in [LapVisits.lean](EntropyRealPowers/LapVisits.lean) |

Loss of injectivity persists under composition. This gives the turning
point argument even when an orbit visits zero several times. For
$0\in K_c$, neither endpoint can reach zero since both map to $b>0$.
The quantity `firstVisitCount ℓ c j` is $N_j(c)$ in (2.2), so

$$
L_n(f_c|_{K_c})=1+\sum_{j=0}^{n-1}N_j(c),\qquad N_0(c)=1.
$$

The empty sum gives $L_0=1$. A first visit is uniquely specified by its
forward signs, as proved in `eq_of_signWord`. Consequently persistence
gives an injection of the sets being counted.

## Proposition 2.2 and the passage to entropy

`PiecewiseStrictMonotone.entropy_and_laps` in
[LapSubdivision.lean](EntropyRealPowers/LapSubdivision.lean) starts with
a continuous self-map of a nondegenerate compact interval having a finite
subdivision into strictly monotone pieces. It proves finiteness of the
laps of every iterate, both finite inequalities and the entropy formula.

* **Equation (2.3).** In [EntropyUpper.lean](EntropyRealPowers/EntropyUpper.lean),
  `orbitDistanceSum_add` expresses the additivity of the sum of the
  distances between iterates for ordered points in one lap.
  `Separated.card_le_one_piece` and `Separated.card_le_cover` give
  `LapCuts.separatedCount_le`.
* **Equation (2.4).** In [EntropyLower.lean](EntropyRealPowers/EntropyLower.lean),
  `LapCuts.two_choices` selects a scale at which an open ball contains
  at most one cut of $f^q$. One bit specifies the side of this cut,
  with equality assigned to the left. The midpoint `LapCuts.witness`
  represents each lap of $f^n$. By `injOn_of_blocks`, two midpoints with
  the same covering center and the same record belong to the same lap.
  Theorems `LapCuts.card_le_records` and `LapCuts.lapCount_le` give the
  factor $2^{\lceil n/q\rceil}$.
* **Exponential growth.** In [EntropyGrowth.lean](EntropyRealPowers/EntropyGrowth.lean),
  `countGrowth_le_of_linear` removes the linear factor in (2.3).
  Both counts increase weakly with time, so `countGrowth_blocks` allows
  the use of (2.4) at multiples of $q$. The error in the growth rate
  is then at most $(\log 2)/q$. Theorem `le_of_all_blocks` removes this
  error. In [EntropyLap.lean](EntropyRealPowers/EntropyLap.lean),
  `LapCuts.coverEntropy_eq_lapGrowth` concludes the comparison.

For the family, `entropy_eq_lapGrowth` applies whenever $0\in K_c$.
Equation (2.2) and persistence now give
`entropy_antitoneOn_of_transversality` on $[-a_*,c_+]$.

## The constant ranges

At $c=-a_*$, `boundary_full_branches` and `lapCount_boundary` in
[LapFull.lean](EntropyRealPowers/LapFull.lean) give $L_n=2^n$.
For $c<-a_*$, `signWord_onto_of_gap` realizes every word by taking
preimages of $b$, and `escape_gap_separates` distinguishes opposite signs.
In [EntropyEscape.lean](EntropyRealPowers/EntropyEscape.lean),
`two_pow_le_separatedCount_of_gap` uses the full gap
$2(-b-c)^\alpha$ as separation scale. In the other direction
`separatedCount_K_le` counts points within each word. These bounds
give `topEntropy_K_of_lt_boundary`. The upper estimate also yields
`topEntropy_K_le_log_two` for every parameter.

On the right, [LapConstants.lean](EntropyRealPowers/LapConstants.lean)
proves `lapCount_eq_two_mul` for $-1\le c<0$ and
`lapCount_eq_two_of_nonneg` for $0\le c\le c_+$. For $n\ge1$ the counts
are $2n$ and $2$, respectively. Above $c_+$ the empty-set convention
applies. The global comparison combines the constant ranges with
`entropy_nonneg` and `entropy_le_log_two`.

## Closing remark of Section 2

Write $d=f_c(c)$ and $I=[c,d]$. On $-a_*\le c\le0$,
[LapCore.lean](EntropyRealPowers/LapCore.lean) proves
`critical_interval_invariant` and `critical_interval_subset_K`.
For $c<-1$ in this range, `lapCount_compare_critical_interval` gives

$$
L_n(I)\le L_n(K_c)\le 2\left(1+\sum_{j=0}^{n-1} L_j(I)\right).
$$

We can count first visits directly. The first image and the first sign
determine the point, giving the factor two in `firstVisitCount_le_twice`.
Split $(c,\infty)$ into $(c,d)$ and $[d,\infty)$. The interior contributes
new cuts of $I$. On the outer interval the map is injective, so taking
one image reduces the visiting time by one, as in `firstVisits_outer_le`.
Induction gives `firstVisits_above_le` and hence the displayed estimate.

In [EntropyCore.lean](EntropyRealPowers/EntropyCore.lean),
`countGrowth_le_of_partial_sum` uses $L_j(I)\le L_n(I)$ for $j\le n$.
Thus the sum costs at most a linear factor. For $-1\le c\le0$, inclusion
in $K_c$ and nonnegativity already give zero entropy on $I$, including
the singleton at $c=0$. This proves `entropy_eq_critical_interval` on
the whole range $[-a_*,0]$.
