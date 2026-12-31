import KnotHolonomy.ProofContracts20261013.ClassicalGauss
import KnotHolonomy.Dots.ParameterDomain
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.Exponential

/-! Tasks 03.05/03.06. Concrete determinant and Hermitian-inertia models on the
chosen actual surface. Their all-loop geometric realization is task 03.03.
Knot/representative invariance and their precise appearance in the actual ASD
index formula must still be proved; model computations alone are not that bridge. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Dots.Interface

/-- Exactly exp(4*pi*i*omega); the factor four is part of the contract. -/
def spectralUnit (ω : ℝ) : ℂ := Complex.exp ((4 * Real.pi * ω : ℝ) * Complex.I)

/-- Selected actual-surface Seifert determinant. No arbitrary normalization unit
is inserted, and no sign of another unit multiple is claimed. -/
def actualSurfaceAlexanderValue (m : ℕ) (hm : 0 < m) (z : ℂ) : ℂ :=
  Matrix.det (fun i j : Fin 2 => (actualGaussMatrixZ m hm i j : ℂ) -
    z * (actualGaussMatrixZ m hm j i : ℂ))

def writtenAlexanderValue (m : ℕ) (z : ℂ) : ℂ :=
  (m : ℂ)^2 * z^2 + (1 - 2 * (m : ℂ)^2) * z + (m : ℂ)^2

def AlexanderModelIdentificationGoal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
    ∀ z : ℂ, actualSurfaceAlexanderValue m hm z = writtenAlexanderValue m z

/-- The strict sine inequality is an OUTPUT derived from the fixed domain. -/
def AlexanderInteriorCalculationGoal : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ x : ParameterInterval m, x ∈ spectralParameters m →
    1 < 2 * (m : ℝ) * Real.sin (2 * Real.pi * (x : ℝ)) ∧
    writtenAlexanderValue m (spectralUnit (x : ℝ)) / spectralUnit (x : ℝ) =
      ((1 - 4 * (m : ℝ)^2 * Real.sin (2 * Real.pi * (x : ℝ))^2 : ℝ) : ℂ)

def ActualSurfaceAlexanderNonvanishingGoal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
    ∀ x : ParameterInterval m, x ∈ spectralParameters m →
      actualSurfaceAlexanderValue m hm (spectralUnit (x : ℝ)) ≠ 0

/-- Hermitian form of the same actual Gauss-entry matrix. -/
def actualSurfaceLTMatrix (m : ℕ) (hm : 0 < m) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => (1 - z) * (actualGaussMatrixZ m hm i j : ℂ) +
    (1 - star z) * (actualGaussMatrixZ m hm j i : ℂ)

/-- A definitional well-formedness fact, not the target signature computation. -/
theorem actualSurfaceLTMatrix_isHermitian (m : ℕ) (hm : 0 < m) (z : ℂ) :
    (actualSurfaceLTMatrix m hm z).IsHermitian := by
  change (actualSurfaceLTMatrix m hm z).conjTranspose = actualSurfaceLTMatrix m hm z
  ext i j
  simp [Matrix.conjTranspose_apply, actualSurfaceLTMatrix, add_comm]

/-- Actual complex Hermitian inertia: count positive minus negative eigenvalues.
This is NOT the ordinary signature at z=-1 reused for every omega. -/
def actualSurfaceLTSignature (m : ℕ) (hm : 0 < m) (z : ℂ) : ℤ :=
  let ev := (actualSurfaceLTMatrix_isHermitian m hm z).eigenvalues
  ((Finset.univ.filter (fun i => 0 < ev i)).card : ℤ) -
    ((Finset.univ.filter (fun i => ev i < 0)).card : ℤ)

def ActualSurfaceLTSignatureGoal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
    ∀ x : ParameterInterval m, x ∈ spectralParameters m →
      actualSurfaceLTSignature m hm (spectralUnit (x : ℝ)) = -2

end KnotHolonomy.ProofContracts20261013.Classical
