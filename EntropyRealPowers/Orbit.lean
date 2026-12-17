import EntropyRealPowers.Basic

/-!
# Orbit segments and stopping times

A first hit of zero may have length zero. The critical point has least
period `n + 1` if and only if the critical value first hits zero at time
`n`. This convention avoids subtraction in the transversality formula.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

/-- The orbit of `x` first hits zero at time `n`. -/
structure FirstHit (f : ℝ → ℝ) (x : ℝ) (n : ℕ) : Prop where
  hit : f^[n] x = 0
  avoids : ∀ i < n, f^[i] x ≠ 0

/-- Nonvanishing is needed precisely at the inputs of the iterate. -/
def Regular (f : ℝ → ℝ) (x : ℝ) (n : ℕ) : Prop :=
  ∀ i < n, deriv f (f^[i] x) ≠ 0

/-- Periodic points are tested at every return, including repeated turns. -/
def Repelling (f : ℝ → ℝ) : Prop :=
  ∀ (x : ℝ) (n : ℕ), 0 < n → f^[n] x = x → 1 < |deriv (f^[n]) x|

/-- Assumption (5.1). A cycle through zero is permitted. -/
def RepelsPositive (f : ℝ → ℝ) : Prop :=
  ∀ (x : ℝ) (n : ℕ), 0 < n → f^[n] x = x →
    (∀ i < n, 0 < f^[i] x) → 1 < |deriv (f^[n]) x|

/-- The parameter inequality used for persistence of a list of signs. -/
def Transversality (ℓ : ℝ) : Prop :=
  ∀ (c : ℝ) (n : ℕ), FirstHit (family ℓ c) c n →
    0 < deriv (fun u ↦ (family ℓ u)^[n+1] 0) c / deriv ((family ℓ c)^[n]) c

/-- Only the final value may be below the initial point. -/
structure FirstReturn (f : ℝ → ℝ) (s : ℝ) (d : ℕ) : Prop where
  time_pos : 0 < d
  last : f^[d] s ≤ s
  above : ∀ i, 0 < i → i < d → s < f^[i] s

/-- The pairs of (1.5). The depth determines the branch to continue. -/
structure Preimage (ℓ c s : ℝ) (d : ℕ) : Prop where
  pos : 0 < s
  lt : s < M ℓ c
  time_pos : 0 < d
  hit : (T ℓ c)^[d] s = 0
  above : ∀ i, 0 < i → i < d → s < (T ℓ c)^[i] s

/-- The critical point returns to itself after a positive number of steps. -/
def CriticalPeriodic (ℓ c : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (family ℓ c)^[n] 0 = 0

/-- The part of Section 3 that follows from the speed estimate. -/
def PeriodicInIntervals (ℓ : ℝ) : Prop :=
  ∀ a b : ℝ, -aStar ℓ < a → a < b → b < -1 →
    {c ∈ Ioo a b | ¬ Repelling (family ℓ c)}.Countable →
    ∃ c ∈ Ioo a b, CriticalPeriodic ℓ c

variable {ℓ c s x : ℝ} {f : ℝ → ℝ} {n d m : ℕ}

theorem Repelling.positive (h : Repelling f) : RepelsPositive f :=
  fun x n hn he _ ↦ h x n hn he

theorem Preimage.firstReturn (h : Preimage ℓ c s d) :
    FirstReturn (T ℓ c) s d :=
  ⟨h.time_pos, h.hit.le.trans h.pos.le, h.above⟩

theorem FirstHit.unique (h : FirstHit f x n) (g : FirstHit f x m) : n = m := by
  rcases lt_trichotomy n m with a | a | a
  · exact (g.avoids _ a h.hit).elim
  · exact a
  · exact (h.avoids _ a g.hit).elim

theorem FirstReturn.unique (h : FirstReturn f s d) (g : FirstReturn f s n) : d = n := by
  rcases lt_trichotomy d n with a | a | a
  · exact ((g.above d h.time_pos a).not_ge h.last).elim
  · exact a
  · exact ((h.above n g.time_pos a).not_ge g.last).elim

/-- A repeated intermediate point would produce an earlier return. -/
theorem FirstReturn.ne_of_lt (h : FirstReturn f s d) {i j : ℕ}
    (hij : i < j) (hj : j < d) : f^[i] s ≠ f^[j] s := by
  intro e
  have key : f^[d-j+i] s = f^[d] s := by
    rw [iterate_add_apply, e, ← iterate_add_apply, Nat.sub_add_cancel hj.le]
  have a := h.above (d-j+i) (by omega) (by omega)
  exact a.not_ge (key.le.trans h.last)

/-- Change of coordinates at a first hit, including the shift of time. -/
theorem Preimage.firstHit (h : Preimage ℓ c s (n+1)) (hℓ : 1 < ℓ) :
    FirstHit (family ℓ c) (s+c) n := by
  constructor
  · rw [family_iterate_translate, ← T_eq_zero_iff hℓ, ← iterate_succ_apply' (T ℓ c)]
    exact h.hit
  · intro i hi eq
    rw [family_iterate_translate, ← T_eq_zero_iff hℓ, ← iterate_succ_apply' (T ℓ c)] at eq
    exact (h.pos.trans (h.above (i+1) (by omega) (by omega))).ne' eq

theorem T_periodic_zero_iff (hℓ : 1 < ℓ) (c : ℝ) (n : ℕ) :
    (T ℓ c)^[n] 0 = 0 ↔ (family ℓ c)^[n] 0 = 0 := by
  cases n with
  | zero => simp
  | succ n => rw [iterate_succ_apply', T_eq_zero_iff hℓ, T_critical_orbit hℓ]

theorem FirstHit.periodic (h : FirstHit (family ℓ c) c n) (hℓ : 1 < ℓ) :
    (family ℓ c)^[n+1] 0 = 0 := by
  rw [iterate_succ_apply, family_zero hℓ, h.hit]

theorem FirstHit.regular (h : FirstHit (family ℓ c) x n) (hℓ : 1 < ℓ) :
    Regular (family ℓ c) x n :=
  fun i hi ↦ family_deriv_ne hℓ c (h.avoids i hi)

/-- The spatial chain rule, with the factors in orbit order. -/
theorem deriv_iterate_add (hf : Differentiable ℝ f) (x : ℝ) (n m : ℕ) :
    deriv (f^[n+m]) x = deriv (f^[n]) x * deriv (f^[m]) (f^[n] x) := by
  rw [Nat.add_comm, iterate_add, mul_comm]
  exact (((hf.iterate m _).hasDerivAt).comp x (hf.iterate n x).hasDerivAt).deriv

theorem deriv_iterate_succ (hf : Differentiable ℝ f) (x : ℝ) (n : ℕ) :
    deriv (f^[n+1]) x = deriv (f^[n]) x * deriv f (f^[n] x) := by
  rw [deriv_iterate_add hf, iterate_one]

theorem Regular.mono (h : Regular f x n) (hm : m ≤ n) : Regular f x m :=
  fun i hi ↦ h i (hi.trans_le hm)

theorem Regular.deriv_ne (h : Regular f x n) (hf : Differentiable ℝ f) :
    deriv (f^[n]) x ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [deriv_iterate_succ hf]
    exact mul_ne_zero (ih (h.mono (Nat.le_succ n))) (h n (Nat.lt_succ_self _))

theorem T_deriv_iterate (hℓ : 1 < ℓ) (c z : ℝ) (n : ℕ) :
    deriv ((T ℓ c)^[n]) z = deriv ((family ℓ c)^[n]) (z + c) := by
  have hd := ((family_differentiable hℓ c).iterate n (z+c)).hasDerivAt
  have h := (hd.comp_of_eq z ((hasDerivAt_id' z).add_const c) rfl).sub_const c
  have eq : (T ℓ c)^[n] = fun v ↦ (family ℓ c)^[n] (v+c) - c := by
    funext v
    exact T_iterate ℓ c v n
  rw [eq]
  simpa only [comp_def, mul_one] using h.deriv

theorem Repelling.translate (h : Repelling (family ℓ c)) (hℓ : 1 < ℓ) :
    Repelling (T ℓ c) := by
  intro x n hn he
  rw [T_deriv_iterate hℓ]
  apply h _ _ hn
  rw [family_iterate_translate, he]

theorem T_deriv_ne (hℓ : 1 < ℓ) {x : ℝ} (h : 0 < T ℓ c x) :
    deriv (T ℓ c) x ≠ 0 := by
  have h' := T_deriv_iterate hℓ c x 1
  rw [iterate_one, iterate_one] at h'
  rw [h']
  exact family_deriv_ne hℓ c (mt (T_eq_zero_iff hℓ).mpr h.ne')

theorem T_regular (hℓ : 1 < ℓ)
    (h : ∀ i, 0 < i → i ≤ n → 0 < (T ℓ c)^[i] x) :
    Regular (T ℓ c) x n := by
  intro i hi
  apply T_deriv_ne hℓ
  rw [← iterate_succ_apply' (T ℓ c)]
  exact h _ (by omega) hi

end RealPowers
