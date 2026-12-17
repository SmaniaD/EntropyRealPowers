import EntropyRealPowers.LastShort
import EntropyRealPowers.LastComparison

/-!
# The last meeting at the partner

This is the analytic part of Proposition 21.4. To apply it to the
dynamical alternative, supply the following earlier estimates.

* `Bounds v` records the common interval, the two tangent denominators,
  the orientations and the estimates for `p`, `c` and `a₁`.
* `Chain v` records the quotient bound and the alternative at the start
  of the chain.
* `Cycle v` follows from the bound at the minimum and the distance to
  the partner by `cycle_of_minimum`.
* `PrefixBounds v p` records the three signed tangents, the endpoint
  displacements, the derivative identities and the two landing estimates.

The three lengths, the estimates in the short interval case, elimination
of the inverse derivatives, the gain and the final scalar inequality are
consequences of these hypotheses.
-/

noncomputable section

namespace RealPowers.Last

/-- **Exclusion of the last meeting**, from the estimates on the two
inverse branches. The first proof excludes short intervals. The second
compares the logarithms of the two sides of the weighted inequality. -/
theorem exclude_partner {v : Data} {p : Prefix} (h : Bounds v) (c : Chain v)
    (hc : Cycle v) (k : PrefixBounds v p) : False :=
  exclude_long h c hc k (Short.length_lower h c hc k).le

end RealPowers.Last
