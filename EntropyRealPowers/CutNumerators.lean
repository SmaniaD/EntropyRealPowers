import EntropyRealPowers.Cut

/-!
# Positive polynomials at the cut

We clear the denominators of the inequalities in Lemmas 13.2, 13.3
and 13.6. For the two ranges of the formula for `M₀`, we write each
polynomial as a sum of terms with nonnegative coefficients in the
distances to the two endpoints. The variables used for this purpose
are `α` and `α²`, as indicated in each definition.

For example, on the first interval the distances, up to a positive
factor, are `x` and `3-4*x`. On the second they are `4*x-3` and
`1-x`. The two intervals share their endpoint. We use the left formula
there. Each equality is a polynomial identity with integer or rational
coefficients checked by ring normalization.
-/

open Function Set Filter Topology
noncomputable section

namespace RealPowers

namespace Comparison

/-- The numerator for the comparison at entry. -/
def entryNumerator (x M : ℝ) :=
  (1+x)*(M+x*(1+x)) - P₀*M*(M+x*(1+x)+x*M)

/-- At the common endpoint 3/4 the powers of 3−4x with positive
exponent vanish. The last term is still strictly positive because x > 0.
This is why the left interval can include its right endpoint. -/
private theorem entry_positiveLeft {x : ℝ} (hx : 0 < x) (hy : x ≤ 3/4) :
    0 < entryNumerator x (7/4 + 4*x^2/9) := by
  have hhi : 0 ≤ (3-4*x) := by linarith
  have he : 89424 * entryNumerator x (7/4 + 4*x^2/9) =
        7*(3-4*x)^5 +
        173*x*(3-4*x)^4 +
        3556*x^2*(3-4*x)^3 +
        33664*x^3*(3-4*x)^2 +
        123136*x^4*(3-4*x) +
        134400*x^5 := by
    unfold entryNumerator P₀
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 89424)).mp
  rw [he]
  positivity

private theorem entry_positiveRight {x : ℝ} (hx : 3/4 < x) (hy : x < 1) :
    0 < entryNumerator x 2 := by
  have hlo : 0 < (4*x-3) := by linarith
  have hhi : 0 < (1-x) := by linarith
  have he : 23 * entryNumerator x 2 =
        525*(1-x)^3 +
        633*(4*x-3)*(1-x)^2 +
        236*(4*x-3)^2*(1-x) +
        28*(4*x-3)^3 := by
    unfold entryNumerator P₀
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 23)).mp
  rw [he]
  positivity

theorem entry_positive {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    0 < entryNumerator α (M₀ α) := by
  rcases le_or_gt α (3/4) with h | h
  · rw [M₀_left hα.le h]
    exact entry_positiveLeft hα h
  · rw [M₀_right h.le]
    exact entry_positiveRight h hα'

/-- The intermediate multiplier inequality after clearing the denominators. -/
def mediumNumerator (x M : ℝ) :=
  (M-1+x^2+2*P₀*M) * (M-1+x^2-P₀*M*(M-1)) * (1+x) -
    x^2 * P₀^2 * M^3 * (1+4*x/3)

private theorem medium_positiveLeft {x : ℝ} (hx : 0 < x) (hy : x ≤ 3/4) :
    0 < mediumNumerator x (7/4 + 4*x^2/9) := by
  have hhi : 0 ≤ (3-4*x) := by linarith
  have he : 666387648 * mediumNumerator x (7/4 + 4*x^2/9) =
        753*(3-4*x)^9 +
        29367*x*(3-4*x)^8 +
        667853*x^2*(3-4*x)^7 +
        9555404*x^3*(3-4*x)^6 +
        85839776*x^4*(3-4*x)^5 +
        486648704*x^5*(3-4*x)^4 +
        1710368768*x^6*(3-4*x)^3 +
        3439659008*x^7*(3-4*x)^2 +
        3085271040*x^8*(3-4*x) +
        139051008*x^9 := by
    unfold mediumNumerator P₀
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 666387648)).mp
  rw [he]
  positivity

private theorem medium_positiveRight {x : ℝ} (hx : 3/4 < x) (hy : x < 1) :
    0 < mediumNumerator x 2 := by
  have hlo : 0 < (4*x-3) := by linarith
  have hhi : 0 < (1-x) := by linarith
  have he : 1587 * mediumNumerator x 2 =
        25461*(1-x)^5 +
        360738*(4*x-3)*(1-x)^4 +
        392718*(4*x-3)^2*(1-x)^3 +
        166552*(4*x-3)^3*(1-x)^2 +
        31808*(4*x-3)^4*(1-x) +
        2296*(4*x-3)^5 := by
    unfold mediumNumerator P₀
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 1587)).mp
  rw [he]
  positivity

theorem medium_positive {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    0 < mediumNumerator α (M₀ α) := by
  rcases le_or_gt α (3/4) with h | h
  · rw [M₀_left hα.le h]
    exact medium_positiveLeft hα h
  · rw [M₀_right h.le]
    exact medium_positiveRight h hα'

/-- The numerator of the second visit test at the cut, with x = α². -/
def largeNumerator (x M : ℝ) :=
  let L := M-1+x+P₀*M
  let N := L+P₀*M
  ((2*P₀^2-1)*M+(1-x)*(1-P₀))*N*L + 5/16*(1-x)*M^2*P₀*L + x*M^2*P₀*N

private theorem large_positiveLeft {x : ℝ} (hx : 0 < x) (hy : x ≤ 9/16) :
    0 < largeNumerator x (7/4 + 4*x/9) := by
  have hhi : 0 ≤ (9-16*x) := by linarith
  have he : 470025421056 * largeNumerator x (7/4 + 4*x/9) =
        407720*(9-16*x)^4 +
        524872451*x*(9-16*x)^3 +
        21552989577*x^2*(9-16*x)^2 +
        271541656832*x^3*(9-16*x) +
        1024617144320*x^4 := by
    unfold largeNumerator P₀
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 470025421056)).mp
  rw [he]
  positivity

private theorem large_positiveRight {x : ℝ} (hx : 9/16 < x) (hy : x < 1) :
    0 < largeNumerator x 2 := by
  have hlo : 0 < (16*x-9) := by linarith
  have hhi : 0 < (1-x) := by linarith
  have he : 54848836 * largeNumerator x 2 =
        142943240*(1-x)^3 +
        33603751*(16*x-9)*(1-x)^2 +
        1638600*(16*x-9)^2*(1-x) +
        224*(16*x-9)^3 := by
    unfold largeNumerator P₀
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 54848836)).mp
  rw [he]
  positivity

/-- This numerator depends on α². After the substitution x = α² the
change of formula for the bound M₀ takes place at x = 9/16. -/
theorem large_positive {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    0 < largeNumerator (α^2) (M₀ α) := by
  rcases le_or_gt α (3/4) with h | h
  · rw [M₀_left hα.le h]
    exact large_positiveLeft (sq_pos_of_pos hα) (by nlinarith)
  · rw [M₀_right h.le]
    exact large_positiveRight (by nlinarith) (by nlinarith)

/-- The last inequality at the cut, with x = α². -/
def laterNumerator (x M : ℝ) :=
  P₀*M - 18*(1-x)*(P₀*M-1)

private theorem later_positiveLeft {x : ℝ} (hx : 0 < x) (hy : x ≤ 9/16) :
    0 < laterNumerator x (7/4 + 4*x/9) := by
  have hhi : 0 ≤ (9-16*x) := by linarith
  have he : 603612 * laterNumerator x (7/4 + 4*x/9) =
        109*(9-16*x)^4 +
        3278*x*(9-16*x)^3 +
        23616*x^2*(9-16*x)^2 +
        24064*x^3*(9-16*x) +
        622592*x^4 := by
    unfold laterNumerator P₀
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 603612)).mp
  rw [he]
  positivity

private theorem later_positiveRight {x : ℝ} (hx : 9/16 < x) (hy : x < 1) :
    0 < laterNumerator x 2 := by
  have hlo : 0 < (16*x-9) := by linarith
  have hhi : 0 < (1-x) := by linarith
  have he : 161 * laterNumerator x 2 =
        38*(1-x) +
        26*(16*x-9) := by
    unfold laterNumerator P₀
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 161)).mp
  rw [he]
  positivity

theorem later_positive {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    0 < laterNumerator (α^2) (M₀ α) := by
  rcases le_or_gt α (3/4) with h | h
  · rw [M₀_left hα.le h]
    exact later_positiveLeft (sq_pos_of_pos hα) (by nlinarith)
  · rw [M₀_right h.le]
    exact later_positiveRight (by nlinarith) (by nlinarith)

/-- The numerator of the first visit test at ρ, with x = α². -/
def rho1Numerator (x M : ℝ) :=
  let K := M-1+x
  let B := 8+9*x
  let E := 14+10*x
  (2*M*B^2 - (1-x)*B*E - K*E^2)*(K*E+2*M*B) + 5/16*(1-x)*M^2*B*E^2

private theorem rho1_positiveLeft {x : ℝ} (hx : 0 < x) (hy : x ≤ 9/16) :
    0 < rho1Numerator x (7/4 + 4*x/9) := by
  have hhi : 0 ≤ (9-16*x) := by linarith
  have he : 34012224 * rho1Numerator x (7/4 + 4*x/9) =
        9800*(9-16*x)^6 +
        803901*x*(9-16*x)^5 +
        26428777*x^2*(9-16*x)^4 +
        472517543*x^3*(9-16*x)^3 +
        5448744891*x^4*(9-16*x)^2 +
        41980598272*x^5*(9-16*x) +
        156851417088*x^6 := by
    unfold rho1Numerator
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 34012224)).mp
  rw [he]
  positivity

private theorem rho1_positiveRight {x : ℝ} (hx : 9/16 < x) (hy : x < 1) :
    0 < rho1Numerator x 2 := by
  have hlo : 0 < (16*x-9) := by linarith
  have hhi : 0 < (1-x) := by linarith
  have he : 16807 * rho1Numerator x 2 =
        153175212*(1-x)^5 +
        90281127*(16*x-9)*(1-x)^4 +
        16372523*(16*x-9)^2*(1-x)^3 +
        1270552*(16*x-9)^3*(1-x)^2 +
        42608*(16*x-9)^4*(1-x) +
        464*(16*x-9)^5 := by
    unfold rho1Numerator
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 16807)).mp
  rw [he]
  positivity

theorem rho1_positive {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    0 < rho1Numerator (α^2) (M₀ α) := by
  rcases le_or_gt α (3/4) with h | h
  · rw [M₀_left hα.le h]
    exact rho1_positiveLeft (sq_pos_of_pos hα) (by nlinarith)
  · rw [M₀_right h.le]
    exact rho1_positiveRight (by nlinarith) (by nlinarith)

/-- The numerator of the second bound at ρ, with x = α². -/
def rho2Numerator (x M : ℝ) :=
  let K := M-1+x
  let B := 8+9*x
  let E := 14+10*x
  (K*E - M*(M-1)*B)*(K*E+2*M*B) - x*(1-x*(1-x)/4)*M^2*B^2

private theorem rho2_positiveLeft {x : ℝ} (hx : 0 < x) (hy : x ≤ 9/16) :
    0 < rho2Numerator x (7/4 + 4*x/9) := by
  have hhi : 0 ≤ (9-16*x) := by linarith
  have he : 306110016 * rho2Numerator x (7/4 + 4*x/9) =
        42798*x*(9-16*x)^6 +
        4546300*x^2*(9-16*x)^5 +
        193787108*x^3*(9-16*x)^4 +
        4176620305*x^4*(9-16*x)^3 +
        46441796071*x^5*(9-16*x)^2 +
        231854006528*x^6*(9-16*x) +
        275854508032*x^7 := by
    unfold rho2Numerator
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 306110016)).mp
  rw [he]
  positivity

private theorem rho2_positiveRight {x : ℝ} (hx : 9/16 < x) (hy : x < 1) :
    0 < rho2Numerator x 2 := by
  have hlo : 0 < (16*x-9) := by linarith
  have hhi : 0 < (1-x) := by linarith
  have he : 16807 * rho2Numerator x 2 =
        16836823*(1-x)^5 +
        22598608*(16*x-9)*(1-x)^4 +
        5710170*(16*x-9)^2*(1-x)^3 +
        587316*(16*x-9)^3*(1-x)^2 +
        27171*(16*x-9)^4*(1-x) +
        468*(16*x-9)^5 := by
    unfold rho2Numerator
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 16807)).mp
  rw [he]
  positivity

theorem rho2_positive {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    0 < rho2Numerator (α^2) (M₀ α) := by
  rcases le_or_gt α (3/4) with h | h
  · rw [M₀_left hα.le h]
    exact rho2_positiveLeft (sq_pos_of_pos hα) (by nlinarith)
  · rw [M₀_right h.le]
    exact rho2_positiveRight (by nlinarith) (by nlinarith)

/-- The estimate for α times the ratio (1-h₀)/h₀. -/
def epolyNumerator (x M : ℝ) :=
  x*(M-1-x) - x^2*(1-x^2)*(1+x)/4

private theorem epoly_positiveLeft {x : ℝ} (hx : 0 < x) (hy : x ≤ 3/4) :
    0 < epolyNumerator x (7/4 + 4*x^2/9) := by
  have hhi : 0 ≤ (3-4*x) := by linarith
  have he : 324 * epolyNumerator x (7/4 + 4*x^2/9) =
        3*x*(3-4*x)^4 +
        33*x^2*(3-4*x)^3 +
        115*x^3*(3-4*x)^2 +
        131*x^4*(3-4*x) +
        109*x^5 := by
    unfold epolyNumerator
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 324)).mp
  rw [he]
  positivity

private theorem epoly_positiveRight {x : ℝ} (hx : 3/4 < x) (hy : x < 1) :
    0 < epolyNumerator x 2 := by
  have hlo : 0 < (4*x-3) := by linarith
  have hhi : 0 < (1-x) := by linarith
  have he : 4 * epolyNumerator x 2 =
        327*(1-x)^5 +
        286*(4*x-3)*(1-x)^4 +
        83*(4*x-3)^2*(1-x)^3 +
        8*(4*x-3)^3*(1-x)^2 := by
    unfold epolyNumerator
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 4)).mp
  rw [he]
  positivity

theorem epoly_positive {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    0 < epolyNumerator α (M₀ α) := by
  rcases le_or_gt α (3/4) with h | h
  · rw [M₀_left hα.le h]
    exact epoly_positiveLeft hα h
  · rw [M₀_right h.le]
    exact epoly_positiveRight h hα'

/-- The intermediate induction bound, after multiplication by the positive denominator of V. -/
def VpolyNumerator (x : ℝ) :=
  let J := 1+4*x/3
  (J-1-x*J/2)*(1+x-x^2+x^3) - (1-(1-x)*J/2)*x*(1-x)*(1+2*x)

/-- Here the same polynomial works on the whole open interval.
The distances to its endpoints are x and 1−x, so all the displayed
monomials have strictly positive values. -/
theorem Vpoly_positive {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    0 < VpolyNumerator x := by
  have hhi : 0 < (1-x) := by linarith
  have he : 6 * VpolyNumerator x =
        2*x*(1-x)^9 +
        17*x^2*(1-x)^8 +
        58*x^3*(1-x)^7 +
        101*x^4*(1-x)^6 +
        92*x^5*(1-x)^5 +
        37*x^6*(1-x)^4 +
        2*x^7*(1-x)^3 +
        3*x^8*(1-x)^2 +
        6*x^9*(1-x) +
        2*x^10 := by
    unfold VpolyNumerator
    ring
  apply (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 6)).mp
  rw [he]
  positivity

end Comparison

end RealPowers
