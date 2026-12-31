import KnotHolonomy.ConcretePeripheral
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.Opposite

/-!
# The algebraic C-family presentation and its Riley representation

This is the quotient of the free group on `a,b` by the literal relation
`a * w^m = w^m * b`, where `w = (a*b⁻¹)^m * (a⁻¹*b)^m`.
Its named meridian and inverse reversal-longitude evaluate to the matrix words
already proved in `MatrixRiley` and `MatrixLongitude`.

This file does NOT identify this presented group with the fundamental group of
any knot exterior, nor does it identify its named elements with topological
peripheral curves. Those are additional geometric theorems.
-/

namespace KnotHolonomy.Family.CPresentation
noncomputable section

/-- Two formal generators of the algebraic presentation. -/
inductive Generator
  | a
  | b
  deriving DecidableEq

/-- Word reversal in a free group: reverse multiplication order, keep each
signed generator unchanged. It is constructed through the opposite group. -/
def wordReverse {α : Type*} (x : FreeGroup α) : FreeGroup α :=
  MulOpposite.unop (FreeGroup.lift (fun g => MulOpposite.op (FreeGroup.of g)) x)

@[simp] theorem wordReverse_of {α : Type*} (g : α) :
    wordReverse (FreeGroup.of g) = FreeGroup.of g := by
  simp [wordReverse]

@[simp] theorem wordReverse_mul {α : Type*} (x y : FreeGroup α) :
    wordReverse (x * y) = wordReverse y * wordReverse x := by
  simp [wordReverse]

@[simp] theorem wordReverse_inv {α : Type*} (x : FreeGroup α) :
    wordReverse x⁻¹ = (wordReverse x)⁻¹ := by
  simp [wordReverse]

@[simp] theorem wordReverse_pow {α : Type*} (x : FreeGroup α) (n : ℕ) :
    wordReverse (x ^ n) = wordReverse x ^ n := by
  simp [wordReverse]

@[simp] theorem wordReverse_one {α : Type*} :
    wordReverse (1 : FreeGroup α) = 1 := by
  simp [wordReverse]

@[simp] theorem wordReverse_wordReverse {α : Type*} (x : FreeGroup α) :
    wordReverse (wordReverse x) = x := by
  refine FreeGroup.induction_on x ?_ ?_ ?_ ?_
  · simp
  · intro g; simp
  · intro g _; simp
  · intro x y hx hy; simp [hx, hy]

/-- The literal C-word in the free group, including its order and signs. -/
def word (m : ℕ) : FreeGroup Generator :=
  (FreeGroup.of Generator.a * (FreeGroup.of Generator.b)⁻¹)^m *
    ((FreeGroup.of Generator.a)⁻¹ * FreeGroup.of Generator.b)^m

/-- The reversal of `word`, written as a product of actual group powers. -/
def reverseWord (m : ℕ) : FreeGroup Generator :=
  (FreeGroup.of Generator.b * (FreeGroup.of Generator.a)⁻¹)^m *
    ((FreeGroup.of Generator.b)⁻¹ * FreeGroup.of Generator.a)^m

theorem wordReverse_word (m : ℕ) : wordReverse (word m) = reverseWord m := by
  simp [word, reverseWord]

/-- A relation is imposed by killing `(a*w^m) * (w^m*b)⁻¹`. -/
def relator (m : ℕ) : FreeGroup Generator :=
  (FreeGroup.of Generator.a * (word m)^m) *
    ((word m)^m * FreeGroup.of Generator.b)⁻¹

def relations (m : ℕ) : Set (FreeGroup Generator) := {relator m}

/-- An actual quotient by the normal closure of the displayed relator.
No identification with an exterior fundamental group is asserted here. -/
abbrev Presented (m : ℕ) := PresentedGroup (relations m)

def meridian (m : ℕ) : Presented m := PresentedGroup.of Generator.a

def secondGenerator (m : ℕ) : Presented m := PresentedGroup.of Generator.b

def presentedWord (m : ℕ) : Presented m := PresentedGroup.mk (relations m) (word m)

/-- The inverse reversal-longitude word in the algebraic presented group.
The geometric peripheral interpretation remains a separate obligation. -/
def longitude (m : ℕ) : Presented m :=
  PresentedGroup.mk (relations m) (((word m)^m * wordReverse ((word m)^m))⁻¹)

theorem relation (m : ℕ) :
    meridian m * (presentedWord m)^m = (presentedWord m)^m * secondGenerator m := by
  have h : PresentedGroup.mk (relations m) (relator m) = 1 :=
    PresentedGroup.one_of_mem (by simp [relations])
  apply eq_of_mul_inv_eq_one
  simpa [meridian, secondGenerator, presentedWord, PresentedGroup.of, relator] using h

theorem longitude_eq (m : ℕ) :
    longitude m = ((presentedWord m)^m *
      (PresentedGroup.mk (relations m) (reverseWord m))^m)⁻¹ := by
  simp [longitude, presentedWord, wordReverse_word]

/-- Explicit two-sided inverses put the Riley generator matrices in a genuine group. -/
def matrixAUnit (M N : ℂ) (hMN : M * N = 1) :
    (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := rileyMatrixA M N
  inv := rileyMatrixAInv M N
  val_inv := (riley_matrix_inverses M N 0 hMN).1
  inv_val := (riley_matrix_inverses M N 0 hMN).2.1

def matrixBUnit (M N y : ℂ) (hMN : M * N = 1) :
    (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := rileyMatrixB M N y
  inv := rileyMatrixBInv M N y
  val_inv := (riley_matrix_inverses M N y hMN).2.2.1
  inv_val := (riley_matrix_inverses M N y hMN).2.2.2

@[simp] theorem matrixAUnit_val (M N : ℂ) (hMN : M * N = 1) :
    (matrixAUnit M N hMN : Matrix (Fin 2) (Fin 2) ℂ) = rileyMatrixA M N := rfl

@[simp] theorem matrixAUnit_inv_val (M N : ℂ) (hMN : M * N = 1) :
    (↑((matrixAUnit M N hMN)⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) = rileyMatrixAInv M N := rfl

@[simp] theorem matrixBUnit_val (M N y : ℂ) (hMN : M * N = 1) :
    (matrixBUnit M N y hMN : Matrix (Fin 2) (Fin 2) ℂ) = rileyMatrixB M N y := rfl

@[simp] theorem matrixBUnit_inv_val (M N y : ℂ) (hMN : M * N = 1) :
    (↑((matrixBUnit M N y hMN)⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) = rileyMatrixBInv M N y := rfl

def matrixGenerators (M N y : ℂ) (hMN : M * N = 1) :
    Generator → (Matrix (Fin 2) (Fin 2) ℂ)ˣ
  | .a => matrixAUnit M N hMN
  | .b => matrixBUnit M N y hMN

theorem lift_word_val (m : ℕ) (M N y : ℂ) (hMN : M * N = 1) :
    (FreeGroup.lift (matrixGenerators M N y hMN) (word m) :
      Matrix (Fin 2) (Fin 2) ℂ) = rileyMatrixWord m M N y := by
  simp only [word, map_mul, map_pow, map_inv, FreeGroup.lift_apply_of,
    matrixGenerators, Units.val_mul, Units.val_pow_eq_pow_val,
    matrixAUnit_val, matrixAUnit_inv_val, matrixBUnit_val, matrixBUnit_inv_val,
    rileyMatrixWord]

theorem lift_reverseWord_val (m : ℕ) (M N y : ℂ) (hMN : M * N = 1) :
    (FreeGroup.lift (matrixGenerators M N y hMN) (reverseWord m) :
      Matrix (Fin 2) (Fin 2) ℂ) = rileyMatrixReverseWord m M N y := by
  simp only [reverseWord, map_mul, map_pow, map_inv, FreeGroup.lift_apply_of,
    matrixGenerators, Units.val_mul, Units.val_pow_eq_pow_val,
    matrixAUnit_val, matrixAUnit_inv_val, matrixBUnit_val, matrixBUnit_inv_val,
    rileyMatrixReverseWord]

/-- The proved matrix relation kills the literal group relator. -/
theorem matrix_relations (m : ℕ) (M N y : ℂ) (hMN : M * N = 1)
    (hrel : rileyMatrixA M N * (rileyMatrixWord m M N y)^m =
      (rileyMatrixWord m M N y)^m * rileyMatrixB M N y) :
    ∀ r ∈ relations m, FreeGroup.lift (matrixGenerators M N y hMN) r = 1 := by
  intro r hr
  have hr' : r = relator m := by simpa [relations] using hr
  subst r
  simp only [relator, map_mul, map_inv]
  apply mul_inv_eq_one.mpr
  apply Units.ext
  simpa [matrixGenerators, lift_word_val] using hrel

/-- Descent through the normal-closure quotient; no extra relator axiom is used. -/
def representation (m : ℕ) (M N y : ℂ) (hMN : M * N = 1)
    (hrel : rileyMatrixA M N * (rileyMatrixWord m M N y)^m =
      (rileyMatrixWord m M N y)^m * rileyMatrixB M N y) :
    Presented m →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  PresentedGroup.toGroup (matrix_relations m M N y hMN hrel)

@[simp] theorem representation_mk (m : ℕ) (M N y : ℂ) (hMN : M * N = 1)
    (hrel : rileyMatrixA M N * (rileyMatrixWord m M N y)^m =
      (rileyMatrixWord m M N y)^m * rileyMatrixB M N y) (x : FreeGroup Generator) :
    representation m M N y hMN hrel (PresentedGroup.mk (relations m) x) =
      FreeGroup.lift (matrixGenerators M N y hMN) x := rfl

@[simp] theorem representation_meridian (m : ℕ) (M N y : ℂ) (hMN : M * N = 1)
    (hrel : rileyMatrixA M N * (rileyMatrixWord m M N y)^m =
      (rileyMatrixWord m M N y)^m * rileyMatrixB M N y) :
    (representation m M N y hMN hrel (meridian m) :
      Matrix (Fin 2) (Fin 2) ℂ) = rileyMatrixA M N := by
  simp [meridian, representation, matrixGenerators, PresentedGroup.toGroup.of]

@[simp] theorem representation_secondGenerator (m : ℕ) (M N y : ℂ) (hMN : M * N = 1)
    (hrel : rileyMatrixA M N * (rileyMatrixWord m M N y)^m =
      (rileyMatrixWord m M N y)^m * rileyMatrixB M N y) :
    (representation m M N y hMN hrel (secondGenerator m) :
      Matrix (Fin 2) (Fin 2) ℂ) = rileyMatrixB M N y := by
  simp [secondGenerator, representation, matrixGenerators, PresentedGroup.toGroup.of]

theorem representation_longitude (m : ℕ) (M N y : ℂ) (hMN : M * N = 1)
    (hrel : rileyMatrixA M N * (rileyMatrixWord m M N y)^m =
      (rileyMatrixWord m M N y)^m * rileyMatrixB M N y) :
    (representation m M N y hMN hrel (longitude m) :
      Matrix (Fin 2) (Fin 2) ℂ) = rileyMatrixLongitude m M N y := by
  simp only [longitude, wordReverse_pow, wordReverse_word, representation_mk,
    map_inv, map_mul, map_pow, Matrix.coe_units_inv, Units.val_mul,
    Units.val_pow_eq_pow_val, lift_word_val, lift_reverseWord_val, rileyMatrixLongitude]

/-- The concrete analytic root supplies the relation, so this is an actual
homomorphism from the presented group, not merely two assigned matrices. -/
def concreteRepresentation (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    Presented m →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  representation m (diagonalMeridian t) (diagonalMeridian t)⁻¹
    ((2 * Real.cos ((concretePhaseModel m hm).u t / (m : ℝ)) : ℝ) : ℂ)
    (mul_inv_cancel₀ (diagonalMeridian_ne_zero t))
    (concreteRiley_matrix_relation m hm t ht)

theorem concreteRepresentation_meridian (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    (concreteRepresentation m hm t ht (meridian m) : Matrix (Fin 2) (Fin 2) ℂ) =
      rileyMatrixA (diagonalMeridian t) (diagonalMeridian t)⁻¹ := by
  simp [concreteRepresentation]

theorem concreteRepresentation_longitude (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    (concreteRepresentation m hm t ht (longitude m) : Matrix (Fin 2) (Fin 2) ℂ) =
      rileyMatrixLongitude m (diagonalMeridian t) (diagonalMeridian t)⁻¹
        ((2 * Real.cos ((concretePhaseModel m hm).u t / (m : ℝ)) : ℝ) : ℂ) := by
  exact representation_longitude m _ _ _ _ _

/-- The existing phase theorem now evaluates a named element of the genuine
presented group. It still makes no claim about a topological longitude. -/
theorem concreteRepresentation_longitude_eigenvalue (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Set.Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    (concreteRepresentation m hm t ht (longitude m) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      Complex.exp ((((concretePhaseModel m hm).beta t : ℝ) : ℂ) * Complex.I) ∧
    (concreteRepresentation m hm t ht (longitude m) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
  rw [concreteRepresentation_longitude]
  exact concretePeripheral_eigenvalue m hm t ht

end
end KnotHolonomy.Family.CPresentation


