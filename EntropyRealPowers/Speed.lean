import EntropyRealPowers.Continuation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# From the estimate on return sums to a periodic critical point

The lower bound in Theorem 5.1 has two roles. At a preimage of zero
the term involving the endpoint disappears. This gives the speed of every
branch, independently of its depth. In Section 3 we use this estimate only
on a dense subset of the interval. The analytic continuation from the
preceding file lets us apply the mean value theorem to the whole interval.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The assertion of Theorem 5.1, for fixed order and parameter. The factor
`P f s d * f^[d] s` is interpreted by continuity at a critical last step. -/
def ReturnBound (ℓ c : ℝ) : Prop :=
  ∀ (s : ℝ) (d : ℕ), 0 < s → s ≤ M ℓ c → FirstReturn (T ℓ c) s d →
  ∀ t ∈ Icc (0 : ℝ) 1,
    0 < s - t^d * (P (T ℓ c) s d * (T ℓ c)^[d] s) ∧
    s - t^d * (P (T ℓ c) s d * (T ℓ c)^[d] s) ≤
      2 * aStar ℓ ^ ℓ * s ^ eta ℓ * C (T ℓ c) s d t

/-- The conclusion of the accumulation lemma. The depth is allowed to vary. -/
def SmallPreimages (ℓ c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (s : ℝ) (d : ℕ), Preimage ℓ c s d ∧ s < ε

/-- Theorem 1.4 includes both the existence of arbitrarily small preimages
and the estimate for every admissible pair and every local representative. -/
def SpeedOfPreimages (ℓ : ℝ) : Prop :=
  ∀ c, InteriorParam ℓ c → Repelling (family ℓ c) →
    SmallPreimages ℓ c ∧
    ∀ (s : ℝ) (d : ℕ), Preimage ℓ c s d → ∀ y, Continues ℓ c s d y →
      eta ℓ / (2 * aStar ℓ ^ ℓ) ≤ -deriv (fun u ↦ (y u - u) ^ eta ℓ) c

variable {ℓ c s : ℝ} {d : ℕ} {w : Word}

theorem speed_constant_pos (hℓ : 1 < ℓ) : 0 < eta ℓ / (2 * aStar ℓ ^ ℓ) :=
  div_pos (eta_pos hℓ) (mul_pos two_pos (Real.rpow_pos_of_pos (aStar_pos hℓ) _))

theorem ReturnBound.sum_pos (h : ReturnBound ℓ c) (hℓ : 1 < ℓ)
    (hs : 0 < s) (hm : s ≤ M ℓ c) (hr : FirstReturn (T ℓ c) s d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < C (T ℓ c) s d t := by
  obtain ⟨hp, hb⟩ := h s d hs hm hr t ht
  have ha := aStar_pos hℓ
  exact pos_of_mul_pos_right (hp.trans_le hb) (by positivity)

/-- At a preimage, multiply the estimate by the positive quantity
`η / (2 a*^ℓ s)` to obtain the derivative of the power of the distance. -/
theorem ReturnBound.speed (h : ReturnBound ℓ c) (hℓ : 1 < ℓ)
    (hp : Preimage ℓ c s d) {y : ℝ → ℝ} (hy : Continues ℓ c s d y) :
    eta ℓ / (2 * aStar ℓ ^ ℓ) ≤ -deriv (fun u ↦ (y u - u) ^ eta ℓ) c := by
  have hs := hp.pos
  have hv := hy.velocity hp hℓ
  have he : y c - c = s := by rw [hy.value, add_sub_cancel_right]
  have hpow := hv.rpow_const (p := eta ℓ) (Or.inl (he.symm ▸ hs.ne'))
  rw [hpow.deriv, he, Real.rpow_sub_one hs.ne']
  have hb := (h s d hs hp.lt.le hp.firstReturn 1 (right_mem_Icc.mpr zero_le_one)).2
  rw [hp.hit, mul_zero, mul_zero, sub_zero] at hb
  have hη := eta_pos hℓ
  have hj := Real.rpow_pos_of_pos (aStar_pos hℓ) ℓ
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hb hη.le]

theorem speed_of_returnBound (hℓ : 1 < ℓ)
    (hsmall : ∀ c, InteriorParam ℓ c → Repelling (family ℓ c) → SmallPreimages ℓ c)
    (hlower : ∀ c, InteriorParam ℓ c → RepelsPositive (T ℓ c) → ReturnBound ℓ c) :
    SpeedOfPreimages ℓ := by
  intro c hc hr
  exact ⟨hsmall c hc hr, fun _ _ hp _ hy ↦
    (hlower c hc (hr.translate hℓ).positive).speed hℓ hp hy⟩

/-- We can apply the speed estimate to the formula with fixed signs. -/
theorem SpeedOfPreimages.branch (h : SpeedOfPreimages ℓ) (hc : InteriorParam ℓ c)
    (hr : Repelling (family ℓ c)) (hℓ : 1 < ℓ)
    (ha : Admissible ℓ c w 0) (hp : Preimage ℓ c (branchDist ℓ w c) (w.length+1)) :
    eta ℓ / (2 * aStar ℓ ^ ℓ) ≤ -deriv (fun u ↦ branchDist ℓ w u ^ eta ℓ) c := by
  have hy : Continues ℓ c (branchDist ℓ w c) (w.length+1) (fun u ↦ invF ℓ u w 0) :=
    ⟨by rw [branchDist, sub_add_cancel], ha.branch_analytic.continuousAt, ha.local_hit hℓ⟩
  exact (h c hc hr).2 _ _ hp _ hy

/-- The exceptional set may contain the point supplied by the mean value
theorem. A strict failure of the bound at that point would persist on an
open interval. This is where continuity of the derivative is needed. -/
theorem decrease_off_countable {a b k : ℝ} {f : ℝ → ℝ} {E : Set ℝ}
    (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hf : ∀ u ∈ Ioo a b, AnalyticAt ℝ f u)
    (hE : E.Countable) (hder : ∀ u ∈ Ioo a b, u ∉ E → k ≤ -deriv f u) :
    f b ≤ f a - k * (b-a) := by
  obtain ⟨u, hu, hd⟩ := exists_deriv_eq_slope f hab hc
    (fun u hu ↦ (hf u hu).differentiableAt.differentiableWithinAt)
  have hle : k ≤ -deriv f u := by
    by_contra! hlt
    have hs : ∀ᶠ v in 𝓝 u, v ∈ Ioo a b ∧ -deriv f v < k :=
      (eventually_mem_set.mpr (Ioo_mem_nhds hu.1 hu.2)).and
        ((hf u hu).deriv.continuousAt.neg.eventually (gt_mem_nhds hlt))
    obtain ⟨v, hv, hv', hk⟩ := (hE.dense_compl ℝ).inter_nhds_nonempty hs
    exact hk.not_ge (hder v hv' hv)
  rw [hd, ← neg_div] at hle
  have := (le_div_iff₀ (sub_pos.mpr hab)).mp hle
  linarith

/-- The interval argument in Section 3. The first point is chosen outside
the exceptional set. The right endpoint can be any later parameter in the
interval. A sufficiently small initial distance would be forced below zero. -/
theorem SpeedOfPreimages.periodicInIntervals (h : SpeedOfPreimages ℓ) (hℓ : 1 < ℓ) :
    PeriodicInIntervals ℓ := by
  intro a b ha hab hb hE
  by_contra! hper
  obtain ⟨c₀, hc₀, hac, hcb⟩ := (hE.dense_compl ℝ).exists_between hab
  have hr : Repelling (family ℓ c₀) := by
    by_contra hn
    exact hc₀ ⟨⟨hac, hcb⟩, hn⟩
  obtain ⟨c₁, h01, h1⟩ := exists_between hcb
  have hparam : ∀ z ∈ Ioo a b, InteriorParam ℓ z :=
    fun z hz ↦ ⟨ha.trans hz.1, hz.2.trans hb⟩
  let k := eta ℓ / (2 * aStar ℓ ^ ℓ)
  have hk : 0 < k * (c₁ - c₀) := mul_pos (speed_constant_pos hℓ) (sub_pos.mpr h01)
  obtain ⟨s, d, hp, hs⟩ := (h c₀ (hparam _ ⟨hac, hcb⟩) hr).1
    ((k * (c₁ - c₀)) ^ (eta ℓ)⁻¹) (Real.rpow_pos_of_pos hk _)
  have hsmall := Real.rpow_lt_rpow hp.pos.le hs (eta_pos hℓ)
  rw [Real.rpow_inv_rpow hk.le (eta_pos hℓ).ne'] at hsmall
  -- Continue this particular pair throughout the parameter interval.
  obtain ⟨w, rfl, ha₀, he⟩ := hp.word hℓ
  rw [← he] at hp hsmall
  have sub : Icc c₀ c₁ ⊆ Ioo a b :=
    fun _ hz ↦ ⟨hac.trans_le hz.1, hz.2.trans_lt h1⟩
  have sub' : Ioo c₀ c₁ ⊆ Ioo a b := Ioo_subset_Icc_self.trans sub
  have hw : ∀ z ∈ Ioo a b, Admissible ℓ z w 0 :=
    fun _ hz ↦ ha₀.on_connected hℓ isPreconnected_Ioo ⟨hac,hcb⟩ hper hz
  have hpair : ∀ z ∈ Ioo a b, Preimage ℓ z (branchDist ℓ w z) (w.length+1) :=
    fun _ hz ↦ ha₀.pair_on_connected hp hℓ isPreconnected_Ioo ⟨hac,hcb⟩
      (fun z h ↦ by linarith [h.2]) hper hz
  let f := fun u ↦ branchDist ℓ w u ^ eta ℓ
  have hf : ∀ z ∈ Ioo a b, AnalyticAt ℝ f z := fun z hz ↦
    analytic_rpow_pos (hw z hz).dist_analytic (hpair z hz).pos _
  have hdec : f c₁ ≤ f c₀ - k * (c₁ - c₀) := by
    apply decrease_off_countable h01
      (fun u hu ↦ (hf u (sub hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ hf u (sub' hu)) hE
    intro z hz hn
    have hz' := sub' hz
    have hrep : Repelling (family ℓ z) := by
      by_contra hr'
      exact hn ⟨hz', hr'⟩
    exact h.branch (hparam z hz') hrep hℓ (hw z hz') (hpair z hz')
  have hp₁ : 0 < f c₁ := Real.rpow_pos_of_pos (hpair c₁ ⟨hac.trans h01,h1⟩).pos _
  exact hp₁.not_ge (hdec.trans (sub_nonpos.mpr hsmall.le))

end RealPowers
