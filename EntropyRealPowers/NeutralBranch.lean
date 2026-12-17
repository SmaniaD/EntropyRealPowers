import EntropyRealPowers.NeutralChart

/-!
# Analytic branches of a square root

The equation for the critical points is now `s² = A(c)`. We are interested
only in the solutions for which a second analytic equation `G(c,s) = 0`
holds. If such solutions accumulate, one of the two branches persists.

The only obstruction could be a zero of odd order in `A`. In that case
a quadratic change of parameter produces analytic branches exchanged by
reflection. Analytic continuation would make both of them solutions, which
is excluded by the three applications of Rolle's theorem in the last file.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Neutral

variable {a b : ℝ} {A D r p : ℝ → ℝ} {G : ℝ × ℝ → ℝ}

/-- Near an accumulation point of zeros on a parameterized graph, the
equation is identically zero on that graph. -/
theorem analytic_graph_zeros {u : ℝ × ℝ → ℝ}
    (hu : Tendsto u (𝓝 (a, (0 : ℝ))) (𝓝 b))
    (hg : AnalyticAt ℝ G (a,0))
    (hp : AnalyticAt ℝ p b) (hp₀ : p b = a)
    (hr : AnalyticAt ℝ r b) (hr₀ : r b = 0)
    (h : ∃ᶠ z in 𝓝 (a, (0 : ℝ)), u z ≠ b ∧ z.1 = p (u z) ∧ z.2 = r (u z) ∧ G z = 0) :
    ∀ᶠ t in 𝓝 b, G (p t, r t) = 0 := by
  have ha : AnalyticAt ℝ (fun t ↦ G (p t, r t)) b :=
    hg.comp_of_eq (hp.prod hr) (by simp [hp₀, hr₀])
  apply ha.frequently_zero_iff_eventually_zero.mp
  apply frequently_nhdsWithin_iff.mpr
  apply hu.frequently
  refine h.mono ?_
  rintro z ⟨hne, hc, hs, he⟩
  exact ⟨by rw [← hc, ← hs]; exact he, hne⟩

/-- Choosing a sign along an accumulating sequence. We use `Frequently`
so that no reindexing of subsequences is needed. -/
theorem analytic_either_sign {u : ℝ × ℝ → ℝ}
    (hu : Tendsto u (𝓝 (a, (0 : ℝ))) (𝓝 b))
    (hg : AnalyticAt ℝ G (a,0))
    (hp : AnalyticAt ℝ p b) (hp₀ : p b = a)
    (hr : AnalyticAt ℝ r b) (hr₀ : r b = 0)
    (h : ∃ᶠ z in 𝓝 (a, (0 : ℝ)),
      u z ≠ b ∧ z.1 = p (u z) ∧ z.2 ^ 2 = r (u z) ^ 2 ∧ G z = 0) :
    (∀ᶠ t in 𝓝 b, G (p t, r t) = 0) ∨ (∀ᶠ t in 𝓝 b, G (p t, -r t) = 0) := by
  have h' : ∃ᶠ z in 𝓝 (a, (0 : ℝ)),
      (u z ≠ b ∧ z.1 = p (u z) ∧ z.2 = r (u z) ∧ G z = 0) ∨
      (u z ≠ b ∧ z.1 = p (u z) ∧ z.2 = -r (u z) ∧ G z = 0) := by
    refine h.mono ?_
    rintro z ⟨hne, hc, hs, he⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hh | hh
    · exact Or.inl ⟨hne, hc, hh, he⟩
    · exact Or.inr ⟨hne, hc, hh, he⟩
  rcases frequently_or_distrib.mp h' with h₁ | h₂
  · exact Or.inl (analytic_graph_zeros hu hg hp hp₀ hr hr₀ h₁)
  · exact Or.inr (analytic_graph_zeros hu hg hp hp₀ hr.neg (by simp [hr₀]) h₂)

/-- A parametrization which is even in the parameter and odd in its
nonzero spatial coordinate cannot solve the equation identically. -/
theorem forbidden_branch
    (hu : ∀ᶠ w in 𝓝 (a, (0 : ℝ)), A w.1 = w.2 ^ 2 → G w = 0 →
      G (reflect w) = 0 → w.2 = 0)
    (hp : Tendsto p (𝓝 0) (𝓝 a)) (hr : Tendsto r (𝓝 0) (𝓝 0))
    (he : ∀ t, p (-t) = p t) (ho : ∀ t, r (-t) = -r t)
    (ha : ∀ᶠ t in 𝓝 0, A (p t) = r t ^ 2)
    (hne : ∀ᶠ t in 𝓝[≠] 0, r t ≠ 0)
    (h : (∀ᶠ t in 𝓝 0, G (p t, r t) = 0) ∨ (∀ᶠ t in 𝓝 0, G (p t, -r t) = 0)) :
    False := by
  have hn : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hboth : ∀ᶠ t in 𝓝 0, G (p t, r t) = 0 ∧ G (p t, -r t) = 0 := by
    rcases h with h | h
    · filter_upwards [h, hn.eventually h] with t ht ht'
      exact ⟨ht, by simpa only [he t, ho t] using ht'⟩
    · filter_upwards [h, hn.eventually h] with t ht ht'
      exact ⟨by simpa only [he t, ho t, neg_neg] using ht', ht⟩
  have hzero : ∀ᶠ t in 𝓝 0, r t = 0 := by
    filter_upwards [ha, hboth, (hp.prodMk_nhds hr).eventually hu] with t ht ht' ht''
    exact ht'' ht ht'.1 ht'.2
  obtain ⟨t, h₁, h₂⟩ := (hne.and (hzero.filter_mono nhdsWithin_le_nhds)).exists
  exact h₁ h₂

/-- Choose the orientation in which the leading analytic coefficient is
positive. Only an odd exponent needs this change of orientation. -/
theorem positive_orientation {k : ℕ} (hk : Odd k) (hd : D a ≠ 0)
    (ha : ∀ᶠ c in 𝓝 a, A c = (c-a) ^ k * D c) :
    ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 < ε * D a ∧
      ∀ᶠ c in 𝓝 a, A c = (ε * (c-a)) ^ k * (ε * D c) := by
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · refine ⟨-1, by norm_num, by simpa, ?_⟩
    filter_upwards [ha] with c hc
    simp only [hc, neg_one_mul, hk.neg_pow, neg_mul_neg]
  · exact ⟨1, by norm_num, by simpa, by simpa using ha⟩

/-- An odd order is impossible. With the chosen sign `ε`, put
`c = a + ε t²` and `r(t) = t^k √(ε D(c))`. A point of the accumulating
set determines a nonzero `t` by taking the positive square root. -/
theorem not_odd_order {k : ℕ} (hk : Odd k) (hg : AnalyticAt ℝ G (a,0))
    (hu : ∀ᶠ w in 𝓝 (a, (0 : ℝ)), A w.1 = w.2 ^ 2 → G w = 0 →
      G (reflect w) = 0 → w.2 = 0)
    (hf : ∃ᶠ z in 𝓝 (a, (0 : ℝ)), z.1 ≠ a ∧ A z.1 = z.2 ^ 2 ∧ G z = 0)
    (hD : AnalyticAt ℝ D a) (hd : D a ≠ 0)
    (ha : ∀ᶠ c in 𝓝 a, A c = (c-a) ^ k * D c) : False := by
  obtain ⟨ε, hε, hpos, he⟩ := positive_orientation hk hd ha
  let E : ℝ → ℝ := fun c ↦ ε * D c
  let p : ℝ → ℝ := fun t ↦ a + ε * t ^ 2
  let r : ℝ → ℝ := fun t ↦ t ^ k * Real.sqrt (E (p t))
  let u : ℝ × ℝ → ℝ := fun z ↦ Real.sqrt (ε * (z.1 - a))
  have hE : AnalyticAt ℝ E a := analyticAt_const.mul hD
  have hE₀ : 0 < E a := hpos
  have hE' : ∀ᶠ c in 𝓝 a, 0 < E c := continuousAt_const.eventually_lt hE.continuousAt hE₀
  have hp : AnalyticAt ℝ p 0 := analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
  have hp₀ : p 0 = a := by simp [p]
  have hp' : Tendsto p (𝓝 0) (𝓝 a) := hp₀ ▸ hp.continuousAt.tendsto
  have hr : AnalyticAt ℝ r 0 :=
    (analyticAt_id.pow k).mul (((sqrt_analytic hE₀).comp hE).comp_of_eq hp hp₀)
  have hr₀ : r 0 = 0 := by simp [r, zero_pow hk.pos.ne']
  have hr' : Tendsto r (𝓝 0) (𝓝 0) := by simpa only [hr₀] using hr.continuousAt.tendsto
  have he' : ∀ᶠ t in 𝓝 0, A (p t) = r t ^ 2 := by
    filter_upwards [hp'.eventually he, hp'.eventually hE'] with t ht ht'
    have hs : ε * (p t - a) = t ^ 2 := by
      dsimp [p]
      rw [add_sub_cancel_left, ← mul_assoc, ← sq, hε, one_mul]
    rw [ht, hs]
    unfold r
    rw [mul_pow, Real.sq_sqrt ht'.le, ← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
  have hne : ∀ᶠ t in 𝓝[≠] 0, r t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, (hp'.eventually hE').filter_mono nhdsWithin_le_nhds]
      with t ht ht'
    exact mul_ne_zero (pow_ne_zero k ht) (Real.sqrt_pos_of_pos ht').ne'
  apply forbidden_branch hu hp' hr' (by intro t; simp [p])
    (by intro t; simp [r, p, hk.neg_pow]) he' hne
  have hu' : Tendsto u (𝓝 (a,0)) (𝓝 0) := by
    have hc : Continuous u := (continuous_const.mul (continuous_fst.sub continuous_const)).sqrt
    simpa [u] using hc.tendsto (a,0)
  apply analytic_either_sign hu' hg hp hp₀ hr hr₀
  have hfst : Tendsto Prod.fst (𝓝 (a,(0 : ℝ))) (𝓝 a) := continuousAt_fst.tendsto
  refine hf.mp ?_
  filter_upwards [hfst.eventually he, hfst.eventually hE', hu'.eventually he']
    with z hz hz' hz'' hf'
  obtain ⟨hne', hsq, hg'⟩ := hf'
  have hε' : ε ≠ 0 := by intro h; simp [h] at hε
  have hnonzero := mul_ne_zero hε' (sub_ne_zero.mpr hne')
  have ht : 0 < ε * (z.1 - a) := by
    apply hk.pow_pos_iff.mp
    apply lt_of_le_of_ne _ (pow_ne_zero k hnonzero).symm
    exact nonneg_of_mul_nonneg_left (by rw [← hz, hsq]; exact sq_nonneg _) hz'
  have hback : p (u z) = z.1 := by
    dsimp [p, u]
    rw [Real.sq_sqrt ht.le, ← mul_assoc, ← sq, hε, one_mul, add_sub_cancel]
  exact ⟨(Real.sqrt_pos_of_pos ht).ne', hback.symm, by rw [← hz'', hback, hsq], hg'⟩

/-- In even order the leading coefficient is positive, since there are
nearby solutions away from the center. The square root can therefore be
chosen analytically on both sides of the center. -/
theorem even_order_root {k : ℕ} (hk : Even k) (h₀ : A a = 0)
    (hf : ∃ᶠ z in 𝓝 (a, (0 : ℝ)), z.1 ≠ a ∧ A z.1 = z.2 ^ 2 ∧ G z = 0)
    (hD : AnalyticAt ℝ D a) (hd : D a ≠ 0)
    (ha : ∀ᶠ c in 𝓝 a, A c = (c-a) ^ k * D c) :
    ∃ r : ℝ → ℝ, AnalyticAt ℝ r a ∧ r a = 0 ∧ ∀ᶠ c in 𝓝 a, A c = r c ^ 2 := by
  have hp : 0 < D a := by
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · have hfst : Tendsto Prod.fst (𝓝 (a,(0 : ℝ))) (𝓝 a) := continuousAt_fst.tendsto
      obtain ⟨z, ⟨hne, hz, _⟩, he, hn⟩ := (hf.and_eventually
        (hfst.eventually (ha.and (hD.continuousAt.eventually_lt continuousAt_const hneg)))).exists
      have hpow := lt_of_le_of_ne (hk.pow_nonneg (z.1-a))
        (pow_ne_zero k (sub_ne_zero.mpr hne)).symm
      have hlt := mul_neg_of_pos_of_neg hpow hn
      rw [← he, hz] at hlt
      exact (sq_nonneg _).not_gt hlt |>.elim
    · exact hpos
  obtain ⟨j, hj⟩ := even_iff_two_dvd.mp hk
  let r : ℝ → ℝ := fun c ↦ (c-a)^j * Real.sqrt (D c)
  have hr : AnalyticAt ℝ r a :=
    ((analyticAt_id.sub analyticAt_const).pow j).mul ((sqrt_analytic hp).comp hD)
  have he : ∀ᶠ c in 𝓝 a, A c = r c ^ 2 := by
    filter_upwards [ha, continuousAt_const.eventually_lt hD.continuousAt hp] with c hc hc'
    unfold r
    rw [hc, mul_pow, Real.sq_sqrt hc'.le, hj, pow_mul']
  exact ⟨r, hr, sq_eq_zero_iff.mp (he.self_of_nhds.symm.trans h₀), he⟩

/-- The one-variable branch lemma. The identity theorem first supplies
a factorization of `A` at its first nonzero coefficient. It is used a
second time for the equation restricted to the two candidate graphs. -/
theorem analytic_branch (hA : AnalyticAt ℝ A a) (h₀ : A a = 0)
    (hg : AnalyticAt ℝ G (a,0))
    (hu : ∀ᶠ w in 𝓝 (a, (0 : ℝ)), A w.1 = w.2 ^ 2 → G w = 0 →
      G (reflect w) = 0 → w.2 = 0)
    (hf : ∃ᶠ z in 𝓝 (a, (0 : ℝ)), z.1 ≠ a ∧ A z.1 = z.2 ^ 2 ∧ G z = 0) :
    ∃ r : ℝ → ℝ, AnalyticAt ℝ r a ∧ r a = 0 ∧
      ∀ᶠ c in 𝓝 a, A c = r c ^ 2 ∧ G (c, r c) = 0 := by
  obtain ⟨r, hr, hr₀, he⟩ :
      ∃ r : ℝ → ℝ, AnalyticAt ℝ r a ∧ r a = 0 ∧ ∀ᶠ c in 𝓝 a, A c = r c ^ 2 := by
    by_cases h : ∀ᶠ c in 𝓝 a, A c = 0
    · exact ⟨fun _ ↦ 0, analyticAt_const, rfl, by simpa using h⟩
    obtain ⟨k, D, hD, hd, he⟩ := hA.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h
    rcases Nat.even_or_odd k with hke | hko
    · exact even_order_root hke h₀ hf hD hd he
    · exact (not_odd_order hko hg hu hf hD hd he).elim
  have hfst : Tendsto Prod.fst (𝓝 (a,(0 : ℝ))) (𝓝 a) := continuousAt_fst.tendsto
  have hor := analytic_either_sign hfst hg (analyticAt_id (z := a)) rfl hr hr₀ (by
    refine (hf.and_eventually (hfst.eventually he)).mono ?_
    rintro z ⟨⟨hne, hz, hz'⟩, he'⟩
    exact ⟨hne, rfl, hz.symm.trans he', hz'⟩)
  rcases hor with h | h
  · exact ⟨r, hr, hr₀, he.and h⟩
  · refine ⟨-r, hr.neg, by simp [hr₀], ?_⟩
    simpa only [Pi.neg_apply, neg_sq, id_eq] using he.and h

end Neutral

end RealPowers
