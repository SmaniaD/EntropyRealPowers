import EntropyRealPowers.Induction
import EntropyRealPowers.Witness
import EntropyRealPowers.Critical
import EntropyRealPowers.Attraction
import EntropyRealPowers.LowerBound
import EntropyRealPowers.Accumulation

/-!
# The analytic estimates in the original coordinates

We now use the simultaneous induction without any induction hypotheses.
The proof has two applications of the first return bound. A periodic
critical point gives strict positive transversality. When every periodic
point repels, small preimages exist and move at the required speed.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

variable {ℓ c x w : ℝ} {m : ℕ}

/-- Proposition 5.3. The first segment may begin to the left of zero.
The second one only has to follow the same sides of the critical point
until the last step. -/
theorem witness_sign (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c))
    (hm : 0 < m) (hy : 0 < (T ℓ c)^[m] x) (hx : x ≤ (T ℓ c)^[m] x)
    (hi : ∀ i, 0 < i → i < m → (T ℓ c)^[m] x < (T ℓ c)^[i] x)
    (hw : 0 ≤ w) (hwx : w ≤ (T ℓ c)^[m] x) (hw' : (T ℓ c)^[m] w ≤ (T ℓ c)^[m] x)
    (hi' : ∀ i, 0 < i → i < m → (T ℓ c)^[m] x < (T ℓ c)^[i] w)
    (he : ∀ i, i+1 < m → ((T ℓ c)^[i] w < -c ↔ (T ℓ c)^[i] x < -c)) :
    0 < H (T ℓ c) x m :=
  witness_sign_of_signThrough hℓ hc hr (Model.sign_through _ m)
    hm hy hx hi hw hwx hw' hi' he

/-- Positivity of K for a segment which is its own witness. -/
theorem sign_on_rising (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) : SignOn (T ℓ c) :=
  signOn_of_signThrough hℓ hc hr (Model.sign_through _)

/-- Theorem 5.2 for every local representative of the inverse. -/
theorem sign_on_inverse (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (h : Rising (T ℓ c) x m)
    {g : ℝ → ℝ} (hg : LocalBranch ((T ℓ c)^[m]) g x) :
    0 < curv (T ℓ c) x m ∧
    deriv (fun v ↦ Real.log |deriv g v|) ((T ℓ c)^[m] x) < 0 ∧
    0 < deriv (deriv ((T ℓ c)^[m])) x :=
  sign_on_inverse_of_signOn hℓ hc hr (sign_on_rising hℓ hc hr) h hg

/-- Proposition 6.2, also valid for a lower bound on the intermediate
points which is smaller than their minimum. -/
theorem minimum_scale (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) : MinimumScale ℓ c :=
  fun {_ _ n} ↦ smallest_intermediate hℓ hc hr (Model.sign_through _ n)

/-- Theorem 5.1. The constant in this estimate is independent of
the return time, the starting point and the weight. -/
theorem first_return_bound (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) : ReturnBound ℓ c :=
  returnBound_of_estimates hℓ hc hr (sign_on_rising hℓ hc hr) (minimum_scale hℓ hc hr)

/-- Theorem 1.3, including every weight in the closed unit interval. -/
theorem positive_transversality (hℓ : 1 < ℓ) : PositiveTransversality ℓ :=
  positiveTransversality_of_bounds hℓ (fun _ ↦ repelsPositive_of_periodic hℓ)
    (fun _ ↦ sign_on_rising hℓ) (fun _ ↦ first_return_bound hℓ)

/-- The derivative ratio at a periodic critical point. -/
theorem transversality (hℓ : 1 < ℓ) : Transversality ℓ :=
  (positive_transversality hℓ).ratio hℓ

/-- Theorem 1.4. The point in the translated coordinate is y(u)−u,
where y is any continuous continuation of the given preimage. -/
theorem speed_of_preimages (hℓ : 1 < ℓ) : SpeedOfPreimages ℓ :=
  speed_of_returnBound hℓ (fun _ ↦ smallPreimages hℓ) (fun _ ↦ first_return_bound hℓ)

end RealPowers
