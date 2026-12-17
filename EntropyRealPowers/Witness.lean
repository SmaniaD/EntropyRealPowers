import EntropyRealPowers.ScaleBound
import EntropyRealPowers.Rising
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The sign at a specified orbit segment

We return from the inverse word to the forward orbit in Section 5. A
witness need only follow the signs *before* the last step. In particular
its last transition may be critical. The sign theorem follows by taking
the segment itself as a witness. We also prove the two differential
conclusions for every continuous local inverse through the base point.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Model

variable {D : Model} {W A B : Word} {b : Bool} {x y z u v t : ℝ} {n m i : ℕ}

theorem read_congr (h : ∀ i < n, D.f^[i] x < D.a ↔ D.f^[i] y < D.a) :
    D.read x n = D.read y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have he : x < D.a ↔ y < D.a := h 0 (Nat.succ_pos _)
    have hi := ih (x := D.f x) (y := D.f y) (fun i hi ↦ h (i+1) (by omega))
    simp only [read,he,hi]

theorem SignThrough.witness (hs : D.SignThrough n)
    (hn : 0 < n) (hy : 0 < D.f^[n] x) (hx : x ≤ D.f^[n] x)
    (hh : D.High x n (D.f^[n] x))
    (hz : 0 ≤ z) (hzx : z ≤ D.f^[n] x) (hz' : D.f^[n] z ≤ D.f^[n] x)
    (hh' : D.High z n (D.f^[n] x))
    (he : ∀ i, i+1 < n → (D.f^[i] z < D.a ↔ D.f^[i] x < D.a)) :
    0 < H D.f x n := by
  have hr : Regular D.f x n := by
    apply regular_of_positive
    intro i hi hin
    rcases hin.eq_or_lt with rfl | hlt
    · exact hy
    · exact hy.trans (hh _ hi hlt)
  have seg := segment_read hr
  have hw : D.Witness (D.read x n) z (D.f^[n] x) := by
    constructor
    · exact hz
    · exact hzx
    · rwa [read_length]
    · rwa [read_length]
    · rw [← seg.signs, read_length]
      exact read_congr fun i hi ↦ he i (by omega)
  have hne : D.read x n ≠ [] := by rw [word_ne_iff, read_length]; exact hn
  have hpos := hs _ _ hne (by rw [read_length]) seg.domain hy
    (seg.start.le.trans hx) (by rwa [seg.start,read_length]) ⟨_,hw⟩
  rwa [seg.H_eq,read_length] at hpos

theorem SignThrough.curv_pos (hs : D.SignThrough n) (h : Rising D.f x n) :
    0 < curv D.f x n := by
  have hp := hs.witness h.time_pos h.end_pos h.le_end h.above
    h.start_nonneg h.le_end le_rfl h.above (fun _ _ ↦ Iff.rfl)
  rw [RealPowers.H_eq D.diff h.end_pos.ne'] at hp
  exact pos_of_mul_pos_right hp h.end_pos.le

end Model

variable {ℓ c x w : ℝ} {m : ℕ}

/-- Proposition 5.3 in the coordinates of the statement. Before the
last step all the inputs avoid the critical point, so equality of signs
is expressed by equivalence of the strict inequalities with `-c`. -/
theorem witness_sign_of_signThrough (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hs : (originalModel hℓ hc hr).SignThrough m)
    (hm : 0 < m) (hy : 0 < (T ℓ c)^[m] x) (hx : x ≤ (T ℓ c)^[m] x)
    (hi : ∀ i, 0 < i → i < m → (T ℓ c)^[m] x < (T ℓ c)^[i] x)
    (hw : 0 ≤ w) (hwx : w ≤ (T ℓ c)^[m] x) (hw' : (T ℓ c)^[m] w ≤ (T ℓ c)^[m] x)
    (hi' : ∀ i, 0 < i → i < m → (T ℓ c)^[m] x < (T ℓ c)^[i] w)
    (he : ∀ i, i+1 < m → ((T ℓ c)^[i] w < -c ↔ (T ℓ c)^[i] x < -c)) :
    0 < H (T ℓ c) x m := by
  have h := hs.witness (x := x) (z := w) hm
  simp only [Model.High, originalModel_f, originalModel_a] at h
  exact h hy hx hi hw hwx hw' hi' he

theorem signOn_of_signThrough (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c))
    (hs : ∀ m, (originalModel hℓ hc hr).SignThrough m) : SignOn (T ℓ c) := by
  intro x n h
  have he := (hs n).curv_pos (x := x)
  rw [originalModel_f] at he
  exact he h

/-- The derivative of the inverse product also computes the second
derivative of the forward iterate, including its sign. -/
theorem iterate_second (hℓ : 1 < ℓ) (hm : 0 < m) (h : Regular (T ℓ c) x m) :
    deriv (deriv ((T ℓ c)^[m])) x = delta ℓ * curv (T ℓ c) x m *
      deriv ((T ℓ c)^[m]) x ^ 2 := by
  obtain ⟨hf,hne,_⟩ := h.T_schwarzian hℓ hm
  have hd : ContDiffAt ℝ 2 (deriv ((T ℓ c)^[m])) x := hf.derivWithin (by norm_num)
  have he := ((hd.differentiableAt (by norm_num)).hasDerivAt.fun_inv hne).unique
    (P_hasDerivAt hℓ h)
  have hh := (div_eq_iff (pow_ne_zero 2 hne)).mp he
  linarith

/-- A local inverse through x is specified by its value, continuity at
the endpoint and the inverse identity on a neighborhood. No regularity
of its derivatives is required in the hypotheses. -/
structure LocalBranch (F g : ℝ → ℝ) (x : ℝ) : Prop where
  through : g (F x) = x
  continuous : ContinuousAt g (F x)
  inverse : F ∘ g =ᶠ[𝓝 (F x)] id

/-- Both branches agree near the endpoint. Indeed, for points there,
both preimages are in the interval of local injectivity at x. -/
theorem LocalBranch.unique {F g a : ℝ → ℝ} (hg : LocalBranch F g x)
    (ha : LocalBranch F a x) (hf : ContDiffAt ℝ 3 F x) (hd : deriv F x ≠ 0) :
    g =ᶠ[𝓝 (F x)] a := by
  have hi := (hf.hasStrictDerivAt_deriv (by norm_num)).eventually_left_inverse hd
  have ht : Tendsto g (𝓝 (F x)) (𝓝 x) := by
    simpa only [hg.through] using hg.continuous.tendsto
  have ht' : Tendsto a (𝓝 (F x)) (𝓝 x) := by
    simpa only [ha.through] using ha.continuous.tendsto
  filter_upwards [ht.eventually hi,ht'.eventually hi,hg.inverse,ha.inverse]
    with u h₁ h₂ h₃ h₄
  change F (g u) = u at h₃
  change F (a u) = u at h₄
  rw [h₃] at h₁
  rw [h₄] at h₂
  exact h₁.symm.trans h₂

/-- The signs of the segment give an explicit analytic inverse. -/
theorem analytic_inverse (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (h : Regular (T ℓ c) x m) :
    ∃ g, LocalBranch ((T ℓ c)^[m]) g x ∧ AnalyticAt ℝ g ((T ℓ c)^[m] x) ∧
      deriv (fun v ↦ Real.log |deriv g v|) ((T ℓ c)^[m] x) =
        -delta ℓ * curv (T ℓ c) x m := by
  let D := originalModel hℓ hc hr
  have hf : D.f = T ℓ c := originalModel_f _ _ _
  rw [← hf] at h ⊢
  have seg := Model.segment_read h
  have hloc := seg.domain.local_inverse
  rw [Model.read_length] at hloc
  have ha := seg.domain.analytic
  refine ⟨_,⟨seg.start, ha.continuousAt, hloc⟩, ha, ?_⟩
  simp only [Real.log_abs, seg.domain.log_deriv,seg.K_eq,Model.read_length]
  rfl

/-- Theorem 5.2, once we know the sign of K. The formula for the
logarithmic derivative is independent of the chosen representative. -/
theorem sign_on_inverse_of_signOn (hℓ : 1 < ℓ) (hc : InteriorParam ℓ c)
    (hr : RepelsPositive (T ℓ c)) (hs : SignOn (T ℓ c)) (h : Rising (T ℓ c) x m)
    {g : ℝ → ℝ} (hg : LocalBranch ((T ℓ c)^[m]) g x) :
    0 < curv (T ℓ c) x m ∧
    deriv (fun v ↦ Real.log |deriv g v|) ((T ℓ c)^[m] x) < 0 ∧
    0 < deriv (deriv ((T ℓ c)^[m])) x := by
  have hreg := h.regular hℓ
  obtain ⟨hf,hn,_⟩ := hreg.T_schwarzian hℓ h.time_pos
  have hk := hs _ _ h
  refine ⟨hk, ?_, ?_⟩
  · obtain ⟨a,ha,_,hd⟩ := analytic_inverse hℓ hc hr hreg
    have he : (fun v ↦ Real.log |deriv g v|) =ᶠ[𝓝 ((T ℓ c)^[m] x)]
        (fun v ↦ Real.log |deriv a v|) :=
      (hg.unique ha hf hn).deriv.mono fun v hv ↦ congrArg (fun t : ℝ ↦ Real.log |t|) hv
    rw [he.deriv_eq, hd]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (delta_pos hℓ)) hk
  · rw [iterate_second hℓ h.time_pos hreg]
    exact mul_pos (mul_pos (delta_pos hℓ) hk) (sq_pos_of_ne_zero hn)

end RealPowers
