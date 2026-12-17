import EntropyRealPowers.Orbit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Finite inverse branches

A word is a list of signs in **forward** orbit order. The value `true`
selects the negative preimage. The empty word represents the identity.
To invert a nonempty word we first undo its tail. This order gives the
composition rule for concatenation by induction on the first word.

The formulas are total functions of the parameter and the terminal point.
We keep the strict inequalities required for a regular inverse in a
separate predicate. Continuity of the total functions will also let us
reason about the first equality at a boundary of the domain.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

abbrev Word := List Bool

/-- Choose a sign for a nonnegative real number. -/
def signed (b : Bool) (r : ℝ) := if b then -r else r

/-- Invert the indicated branches of the original family at `y`. -/
def invF (ℓ c : ℝ) : Word → ℝ → ℝ
  | [], y => y
  | b :: w, y => signed b ((invF ℓ c w y - c) ^ alpha ℓ)

/-- Every input to the root in the inverse recursion is positive. -/
def Admissible (ℓ c : ℝ) : Word → ℝ → Prop
  | [], _ => True
  | _ :: w, y => Admissible ℓ c w y ∧ c < invF ℓ c w y

/-- The list associated to an actual segment of length `n`. -/
def itinerary (f : ℝ → ℝ) (x : ℝ) : ℕ → Word
  | 0 => []
  | n+1 => decide (x < 0) :: itinerary f (f x) n

variable {ℓ c x y : ℝ} {b : Bool} {w : Word} {f : ℝ → ℝ} {n : ℕ}

@[simp] theorem itinerary_length (f : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    (itinerary f x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [itinerary, ih]

theorem signed_abs (b : Bool) (hx : 0 ≤ x) : |signed b x| = x := by
  cases b <;> simp [signed, abs_of_nonneg hx]

theorem signed_lt (b : Bool) (hx : 0 < x) : signed b x < 0 ↔ b = true := by
  cases b <;> simp [signed, hx, hx.not_gt]

theorem signed_ne (b : Bool) (hx : 0 < x) : signed b x ≠ 0 := by
  apply abs_pos.mp
  rwa [signed_abs b hx.le]

theorem signed_recover (x : ℝ) : signed (decide (x < 0)) |x| = x := by
  by_cases h : x < 0
  · simp [signed, h, abs_of_neg h]
  · simp [signed, h, abs_of_nonneg (not_lt.mp h)]

theorem invF_append (ℓ c : ℝ) (u v : Word) (y : ℝ) :
    invF ℓ c (u ++ v) y = invF ℓ c u (invF ℓ c v y) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, invF, ih]

theorem admissible_append (ℓ c : ℝ) (u v : Word) (y : ℝ) :
    Admissible ℓ c (u ++ v) y ↔ Admissible ℓ c v y ∧ Admissible ℓ c u (invF ℓ c v y) := by
  induction u with
  | nil => simp [Admissible]
  | cons b u ih => simp only [List.cons_append, Admissible, ih, invF_append, and_assoc]

theorem Admissible.step (h : Admissible ℓ c (b :: w) y) (hℓ : 1 < ℓ) :
    family ℓ c (invF ℓ c (b :: w) y) = invF ℓ c w y := by
  have hp := (sub_pos.mpr h.2).le
  rw [family, invF, signed_abs _ (Real.rpow_nonneg hp _), root_pow hℓ hp, sub_add_cancel]

theorem Admissible.ne_zero (h : Admissible ℓ c (b :: w) y) :
    invF ℓ c (b :: w) y ≠ 0 :=
  signed_ne b (Real.rpow_pos_of_pos (sub_pos.mpr h.2) _)

theorem Admissible.sign (h : Admissible ℓ c (b :: w) y) :
    invF ℓ c (b :: w) y < 0 ↔ b = true :=
  signed_lt b (Real.rpow_pos_of_pos (sub_pos.mpr h.2) _)

theorem Admissible.iterate (h : Admissible ℓ c w y) (hℓ : 1 < ℓ) :
    (family ℓ c)^[w.length] (invF ℓ c w y) = y := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons, iterate_succ_apply, h.step hℓ, ih h.1]

theorem Admissible.avoids (h : Admissible ℓ c w y) (hℓ : 1 < ℓ) :
    ∀ i < w.length, (family ℓ c)^[i] (invF ℓ c w y) ≠ 0 := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rintro (_ | i) hi
    · exact h.ne_zero
    · rw [iterate_succ_apply, h.step hℓ]
      exact ih h.1 _ (Nat.lt_of_succ_lt_succ hi)

theorem Admissible.firstHit (h : Admissible ℓ c w 0) (hℓ : 1 < ℓ) :
    FirstHit (family ℓ c) (invF ℓ c w 0) w.length :=
  ⟨h.iterate hℓ, h.avoids hℓ⟩

theorem Admissible.read (h : Admissible ℓ c w y) (hℓ : 1 < ℓ) :
    itinerary (family ℓ c) (invF ℓ c w y) w.length = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons, itinerary, h.step hℓ, ih h.1]
    congr 1
    cases b <;> simp [h.sign]

/-- Read the signs before the last point and undo one step at a time.
No choice remains once the signs and the endpoint are fixed. -/
theorem itinerary_inverse (hℓ : 1 < ℓ)
    (h : ∀ i < n, (family ℓ c)^[i] x ≠ 0) :
    Admissible ℓ c (itinerary (family ℓ c) x n) ((family ℓ c)^[n] x) ∧
      invF ℓ c (itinerary (family ℓ c) x n) ((family ℓ c)^[n] x) = x := by
  induction n generalizing x with
  | zero => exact ⟨trivial, rfl⟩
  | succ n ih =>
    have hx : x ≠ 0 := h 0 (by omega)
    obtain ⟨hw, he⟩ := ih (x := family ℓ c x)
      (fun i hi ↦ by rw [← iterate_succ_apply]; exact h (i+1) (by omega))
    rw [iterate_succ_apply, itinerary, Admissible, invF, he]
    refine ⟨⟨hw, ?_⟩, ?_⟩
    · exact lt_add_of_pos_left _ (Real.rpow_pos_of_pos (abs_pos.mpr hx) _)
    · rw [family, add_sub_cancel_right, pow_root hℓ (abs_nonneg x), signed_recover]

theorem FirstHit.inverse (h : FirstHit (family ℓ c) x n) (hℓ : 1 < ℓ) :
    Admissible ℓ c (itinerary (family ℓ c) x n) 0 ∧
      invF ℓ c (itinerary (family ℓ c) x n) 0 = x := by
  simpa only [h.hit] using itinerary_inverse hℓ h.avoids

theorem itinerary_signs {g : ℝ → ℝ} (h : itinerary f x n = itinerary g y n) :
    ∀ i < n, (f^[i] x < 0 ↔ g^[i] y < 0) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    simp only [itinerary, List.cons.injEq] at h
    rintro (_ | i) hi
    · simpa using congrArg (fun b : Bool ↦ b = true) h.1
    · rw [iterate_succ_apply, iterate_succ_apply]
      exact ih h.2 _ (Nat.lt_of_succ_lt_succ hi)

/-- Analyticity of a real power on the positive half-line, composed with
a scalar analytic function. We will use this also for normalized inverses. -/
theorem analytic_rpow_pos {v : ℝ → ℝ} (hv : AnalyticAt ℝ v c) (h : 0 < v c) (p : ℝ) :
    AnalyticAt ℝ (fun u ↦ v u ^ p) c := by
  apply (((hv.log h).fun_mul (analyticAt_const (v := p))).rexp).congr
  filter_upwards [hv.continuousAt.eventually (lt_mem_nhds h)] with u hu
  exact (Real.rpow_def_of_pos hu p).symm

theorem continuous_invF {X : Type*} [TopologicalSpace X] {u v : X → ℝ} (hℓ : 1 < ℓ)
    (hu : Continuous u) (hv : Continuous v) (w : Word) :
    Continuous fun t ↦ invF ℓ (u t) w (v t) := by
  induction w with
  | nil => exact hv
  | cons b w ih =>
    have hp := (ih.sub hu).rpow_const (fun _ ↦ Or.inr (alpha_pos hℓ).le)
    cases b
    · exact hp
    · exact hp.neg

/-- Openness of the domain in both the parameter and terminal point. -/
theorem Admissible.eventually {X : Type*} [TopologicalSpace X] {u v : X → ℝ} {t : X}
    (h : Admissible ℓ (u t) w (v t)) (hℓ : 1 < ℓ)
    (hu : Continuous u) (hv : Continuous v) :
    ∀ᶠ r in 𝓝 t, Admissible ℓ (u r) w (v r) := by
  induction w with
  | nil => exact Eventually.of_forall fun _ ↦ trivial
  | cons b w ih =>
    exact (ih h.1).and (hu.continuousAt.eventually_lt
      (continuous_invF hℓ hu hv w).continuousAt h.2)

theorem Admissible.analytic {u v : ℝ → ℝ} {t : ℝ}
    (h : Admissible ℓ (u t) w (v t)) (hu : AnalyticAt ℝ u t) (hv : AnalyticAt ℝ v t) :
    AnalyticAt ℝ (fun r ↦ invF ℓ (u r) w (v r)) t := by
  induction w with
  | nil => exact hv
  | cons b w ih =>
    have hp := analytic_rpow_pos ((ih h.1).sub hu) (sub_pos.mpr h.2) (alpha ℓ)
    cases b
    · exact hp
    · exact hp.neg

end RealPowers
