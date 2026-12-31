import KnotHolonomy.LaurentFiltration

/-!
# An actual rank-one S-complex

The three free Lambda summands are C, C[-1], and the reducible summand.
The displayed maps obey the S-complex identities over the completed coefficient ring.
This is an algebraic model, not an assertion that a particular knot realizes it.
-/

noncomputable section
namespace KnotHolonomy.RankOne

structure Model where
  ell : ℤ
  e : ℝ
  eta : ℝ
  eta_neg : eta < 0
  a : Series
  a_ne : a ≠ 0

abbrev Chain := Lambda × Lambda × Lambda

namespace Model

/-- The scalar in the map delta_1(xi) = U^ell a(T). -/
def deltaCoefficient (M : Model) : Lambda := uMonomial M.ell M.a

def deltaOne (M : Model) : Lambda →ₗ[Lambda] Lambda where
  toFun p := p * M.deltaCoefficient
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := by simp [smul_eq_mul, mul_assoc]

/-- The internal differential on C is zero in this model. -/
def internalD (_M : Model) : Lambda →ₗ[Lambda] Lambda := 0

/-- Full S-complex differential, in the ordered coordinates xi, chi(xi), theta. -/
def differential (M : Model) : Chain →ₗ[Lambda] Chain where
  toFun c := (0, 0, M.deltaOne c.1)
  map_add' c c' := by simp
  map_smul' r c := by simp [deltaOne, smul_eq_mul, mul_assoc]

/-- The degree-one S operator identifies the first and second summands. -/
def chi : Chain →ₗ[Lambda] Chain where
  toFun c := (0, c.1, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp] theorem differential_apply (M : Model) (c : Chain) :
    M.differential c = (0, 0, M.deltaOne c.1) := rfl

@[simp] theorem chi_apply (c : Chain) : chi c = (0, c.1, 0) := rfl

@[simp] theorem differential_sq (M : Model) (c : Chain) :
    M.differential (M.differential c) = 0 := by simp

@[simp] theorem chi_sq (c : Chain) : chi (chi c) = 0 := rfl

/-- The anticommutation identity is verified, rather than added as model data. -/
theorem differential_chi (M : Model) (c : Chain) :
    M.differential (chi c) + chi (M.differential c) = 0 := by simp

/-- Every chi-cycle is a chi-boundary plus a unique reducible coordinate. -/
theorem chi_cycle_decomposition (c : Chain) (hc : chi c = 0) :
    c = chi (c.2.1, 0, 0) + (0, 0, c.2.2) := by
  have hx : c.1 = 0 := congrArg (fun z : Chain => z.2.1) hc
  rcases c with ⟨x, y, z⟩
  simp_all

/-- A reducible element cannot be a nonzero chi-boundary. -/
theorem reducible_not_boundary (q : Lambda) (c : Chain)
    (h : (0, 0, q) = chi c) : q = 0 :=
  congrArg (fun z : Chain => z.2.2) h

/-- Full integer grading, with chi of degree +1. -/
def Graded (M : Model) (k : ℤ) (c : Chain) : Prop :=
  Homogeneous (1 + 4 * M.ell) k c.1 ∧
  Homogeneous (2 + 4 * M.ell) k c.2.1 ∧ Homogeneous 0 k c.2.2

/-- Coefficientwise action filtration of a Lambda multiple of a single generator. -/
def LambdaBelow (e η r : ℝ) (p : Lambda) : Prop :=
  ∀ i : ℤ, Below e η i r (p.coeff i)

/-- The shifted generator has the same action as xi, and theta has action zero. -/
def Filtered (M : Model) (r : ℝ) (c : Chain) : Prop :=
  LambdaBelow M.e M.eta r c.1 ∧ LambdaBelow M.e M.eta r c.2.1 ∧
    LambdaBelow 0 M.eta r c.2.2

@[simp] theorem lambdaBelow_zero (e η r : ℝ) : LambdaBelow e η r 0 := by
  intro i
  simp

@[simp] theorem lambdaBelow_monomial (e η r : ℝ) (i : ℤ) (b : Series) :
    LambdaBelow e η r (uMonomial i b) ↔ Below e η i r b := by
  constructor
  · intro h
    simpa using h i
  · intro h j
    by_cases hij : i = j
    · subst j; simpa using h
    · simp [uMonomial_coeff, hij]

/-- Structural filtration preservation; it is not assumed in the raw Gamma calculation. -/
def DifferentialFiltered (M : Model) : Prop :=
  ∀ r : ℝ, ∀ c : Chain, M.Filtered r c → M.Filtered r (M.differential c)

@[simp] theorem deltaOne_monomial (M : Model) (i : ℤ) (b : Series) :
    M.deltaOne (uMonomial i b) = uMonomial (i + M.ell) (b * M.a) := by
  exact uMonomial_mul i M.ell b M.a

@[simp] theorem deltaOne_degree_one (M : Model) (b : Series) :
    M.deltaOne (uMonomial (-M.ell) b) = uMonomial 0 (b * M.a) := by
  simp

/-- On every grade-one internal cycle the reducible output has only U degree zero. -/
theorem grade_one_output (M : Model) (p : Lambda)
    (hp : Homogeneous (1 + 4 * M.ell) 1 p) :
    ∃ b : Series, p = uMonomial (-M.ell) b ∧
      M.internalD p = 0 ∧ M.deltaOne p = uMonomial 0 (b * M.a) := by
  obtain ⟨b, rfl⟩ := (homogeneous_one_iff M.ell p).mp hp
  exact ⟨b, rfl, rfl, M.deltaOne_degree_one b⟩

/-- delta_1 has integer degree minus one. -/
theorem deltaOne_graded (M : Model) {k : ℤ} {p : Lambda}
    (hp : Homogeneous (1 + 4 * M.ell) k p) :
    Homogeneous 0 (k - 1) (M.deltaOne p) := by
  intro i hi
  have hpi : p.coeff (i - M.ell) ≠ 0 := by
    intro h
    have hi' : (p * AddMonoidAlgebra.single M.ell M.a).coeff i ≠ 0 := hi
    simp only [sub_eq_add_neg] at h
    rw [AddMonoidAlgebra.coeff_mul_single_apply, h, zero_mul] at hi'
    exact hi' rfl
  have := hp (i - M.ell) hpi
  omega

theorem differential_graded (M : Model) {k : ℤ} {c : Chain} (hc : M.Graded k c) :
    M.Graded (k - 1) (M.differential c) := by
  exact ⟨homogeneous_zero _ _, homogeneous_zero _ _, M.deltaOne_graded hc.1⟩

theorem chi_graded (M : Model) {k : ℤ} {c : Chain} (hc : M.Graded k c) :
    M.Graded (k + 1) (chi c) := by
  refine ⟨homogeneous_zero _ _, ?_, homogeneous_zero _ _⟩
  intro i hi
  have := hc.1 i hi
  omega

/-- A structural strict-decrease property, stated using the whole-chain filtration.
It is deliberately independent of the later valuation formula. -/
def DifferentialStrictlyFiltered (M : Model) : Prop :=
  ∀ r : ℝ, ∀ c : Chain, M.Filtered r c →
    ∃ s : ℝ, s < r ∧ M.Filtered s (M.differential c)
end Model
end KnotHolonomy.RankOne



