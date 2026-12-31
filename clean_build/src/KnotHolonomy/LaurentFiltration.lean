import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Completed coefficients and fixed-grade action filtration

The coefficient domain is explicitly Q. The T variable is completed towards positive
exponents; U has finite Laurent support. This is the coefficient convention of DISST
(arXiv:2209.05400, section 7.1, equations 142--145). There is no geometric realization
claim in this file. Zero is included in every filtration level; its action is not
represented by `order 0`, which Mathlib conventionally sets to zero.
-/

noncomputable section
namespace KnotHolonomy.RankOne

abbrev Series := LaurentSeries ℚ
abbrev Lambda := LaurentPolynomial Series

/-- A T monomial, including negative integral powers. -/
def tPower (n : ℤ) : Series := HahnSeries.single n 1

@[simp] theorem tPower_ne_zero (n : ℤ) : tPower n ≠ 0 :=
  HahnSeries.single_ne_zero one_ne_zero

@[simp] theorem order_tPower (n : ℤ) : (tPower n).order = n :=
  HahnSeries.order_single one_ne_zero

/-- The product rule is a Mathlib theorem, not an assumption on the model. -/
theorem order_product {a b : Series} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).order = a.order + b.order := HahnSeries.order_mul ha hb

/-- The constant coefficient is nonzero and all negative T coefficients vanish.
This permits every nonzero rational constant, rather than requiring the value one. -/
def Normalized (a : Series) : Prop :=
  a.coeff 0 ≠ 0 ∧ ∀ n : ℤ, n < 0 → a.coeff n = 0

theorem normalized_iff (a : Series) :
    Normalized a ↔ a ≠ 0 ∧ a.order = 0 := by
  constructor
  · rintro ⟨hc, hn⟩
    have ha : a ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc
    exact ⟨ha, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
      ((HahnSeries.le_order_iff_forall ha).mpr hn)⟩
  · rintro ⟨ha, ho⟩
    constructor
    · simpa [← ho] using (HahnSeries.coeff_order_eq_zero.not.mpr ha)
    · intro n hn
      exact HahnSeries.coeff_eq_zero_of_lt_order (ho ▸ hn)

/-- Shifting the lowest T power to zero always gives a normalized series.
No inverse of the leading coefficient is used. -/
theorem normalized_shift {a : Series} (ha : a ≠ 0) :
    Normalized (tPower (-a.order) * a) := by
  apply (normalized_iff _).mpr
  exact ⟨mul_ne_zero (tPower_ne_zero _) ha, by
    rw [order_product (tPower_ne_zero _) ha, order_tPower]
    exact neg_add_cancel _⟩

/-- The action of a nonzero U-homogeneous coefficient on a generator of action e. -/
def fixedEnergy (e η : ℝ) (i : ℤ) (b : Series) : ℝ :=
  e + (i : ℝ) + (b.order : ℝ) * η

/-- Coefficientwise definition of the action filtration; it also handles zero. -/
def Below (e η : ℝ) (i : ℤ) (r : ℝ) (b : Series) : Prop :=
  ∀ n : ℤ, b.coeff n ≠ 0 → e + (i : ℝ) + (n : ℝ) * η ≤ r

/-- For negative T weight, the lowest supported exponent attains the maximum action. -/
theorem below_iff {e η r : ℝ} {i : ℤ} {b : Series}
    (hη : η < 0) (hb : b ≠ 0) :
    Below e η i r b ↔ fixedEnergy e η i b ≤ r := by
  constructor
  · intro h
    exact h b.order (HahnSeries.coeff_order_eq_zero.not.mpr hb)
  · intro h n hn
    have hord : b.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hn
    have hordR : (b.order : ℝ) ≤ (n : ℝ) := by exact_mod_cast hord
    have hm := mul_le_mul_of_nonpos_right hordR hη.le
    exact (show e + (i : ℝ) + (n : ℝ) * η ≤ fixedEnergy e η i b by
      dsimp [fixedEnergy]; linarith).trans h

@[simp] theorem below_zero (e η : ℝ) (i : ℤ) (r : ℝ) : Below e η i r 0 := by
  simp [Below]

theorem below_mono {e η r s : ℝ} {i : ℤ} {b : Series}
    (hrs : r ≤ s) (h : Below e η i r b) : Below e η i s b :=
  fun n hn => (h n hn).trans hrs

theorem below_add {e η r : ℝ} {i : ℤ} {b c : Series}
    (hb : Below e η i r b) (hc : Below e η i r c) : Below e η i r (b + c) := by
  intro n hn
  by_cases hbn : b.coeff n = 0
  · apply hc n
    simpa [HahnSeries.coeff_add, hbn] using hn
  · exact hb n hbn

/-- The U-homogeneous monomial b(T)U^i. -/
def uMonomial (i : ℤ) (b : Series) : Lambda := AddMonoidAlgebra.single i b

@[simp] theorem uMonomial_coeff (i j : ℤ) (b : Series) :
    (uMonomial i b).coeff j = if i = j then b else 0 := by
  change (Finsupp.single i b) j = _
  exact Finsupp.single_apply

@[simp] theorem uMonomial_mul (i j : ℤ) (b c : Series) :
    uMonomial i b * uMonomial j c = uMonomial (i + j) (b * c) := by
  exact AddMonoidAlgebra.single_mul_single i j b c

/-- Integer grade of the generator is g, U has grade 4 and T has grade 0. -/
def Homogeneous (g k : ℤ) (p : Lambda) : Prop :=
  ∀ i : ℤ, p.coeff i ≠ 0 → g + 4 * i = k

@[simp] theorem homogeneous_zero (g k : ℤ) : Homogeneous g k 0 := by
  simp [Homogeneous]

theorem homogeneous_monomial (g i : ℤ) (b : Series) :
    Homogeneous g (g + 4 * i) (uMonomial i b) := by
  intro j hj
  by_cases hij : i = j
  · subst j; rfl
  · simp [uMonomial_coeff, hij] at hj

/-- Fixing grade one fixes the U exponent; this rules out ungraded dense spectra. -/
theorem homogeneous_one_iff (ell : ℤ) (p : Lambda) :
    Homogeneous (1 + 4 * ell) 1 p ↔ ∃ b : Series, p = uMonomial (-ell) b := by
  constructor
  · intro h
    refine ⟨p.coeff (-ell), ?_⟩
    apply LaurentPolynomial.ext
    intro i
    by_cases hi : -ell = i
    · simp [uMonomial_coeff, hi]
    · have hp : p.coeff i = 0 := by
        by_contra hp
        have := h i hp
        omega
      simp [uMonomial_coeff, hi, hp]
  · rintro ⟨b, rfl⟩
    convert homogeneous_monomial (1 + 4 * ell) (-ell) b using 1 <;> omega

end KnotHolonomy.RankOne

