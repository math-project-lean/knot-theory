import KnotHolonomy.ContractRevision20261029.ActualAxisDiagonalReduction
import KnotHolonomy.ContractRevision20261109.SourceIdentityHeatCurvature

/-!
The rank-three root character is tied to the original OrbifoldChart isotropy.
The inverse killing gauge fixes the lower-left positive root and its curvature
sign. Real adjoint fibers are only embedded in a complex coordinate model; no
complex scalar structure is imposed on the original real Lie algebra.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix BigOperators

namespace KnotHolonomy.ContractRevision20261109.SourceActualDeckCharacter

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family.SU2Characters
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261029.ActualAxisDiagonalReduction
open SourceCliffordTrace SourceHeatFourierBridge

def angle (nu : ℕ) (k : ℤ) : ℝ := 2 * Real.pi * (k : ℝ) / (nu : ℝ)

theorem angle_neg (nu : ℕ) (k : ℤ) : angle nu (-k) = -angle nu k := by
  simp [angle]
  ring

theorem original_deckGauge_angle (nu ell : ℕ) (k : ℤ) :
    deckGauge ell (deckCircle nu k) = meridian (-((ell : ℝ) * angle nu k)) := by
  unfold deckGauge deckCircle
  change circleDiagonal ((Circle.exp (angle nu k) ^ ell)⁻¹) = _
  rw [← Circle.exp_natCast_mul, ← Circle.exp_neg, circleDiagonal_exp]

def rankTwoGauge (z : ℂ) : Matrix2 := !![z⁻¹, 0; 0, z]
def rankTwoInverse (z : ℂ) : Matrix2 := !![z, 0; 0, z⁻¹]

theorem original_deckGauge_matrix (nu ell : ℕ) (k : ℤ) :
    (deckGauge ell (deckCircle nu k) : Matrix2) =
      rankTwoGauge (rotation ((ell : ℝ) * angle nu k)) := by
  rw [original_deckGauge_angle, meridian_coe, meridianMatrix_exponential]
  change !![rotation (-((ell : ℝ) * angle nu k)), 0;
    0, rotation (- -((ell : ℝ) * angle nu k))] = _
  rw [neg_neg, ← rotation_inv]
  rfl

theorem original_deckGauge_inverse_matrix (nu ell : ℕ) (k : ℤ) :
    ((deckGauge ell (deckCircle nu k))⁻¹ :
      KnotHolonomy.Family.SU2Representation.SU2) =
      (deckGauge ell (deckCircle nu (-k))) :=
  (original_deckGauge_neg nu ell k).symm

theorem original_inverse_matrix (nu ell : ℕ) (k : ℤ) :
    (((deckGauge ell (deckCircle nu k))⁻¹ :
      KnotHolonomy.Family.SU2Representation.SU2) : Matrix2) =
      rankTwoInverse (rotation ((ell : ℝ) * angle nu k)) := by
  rw [original_deckGauge_inverse_matrix, original_deckGauge_matrix, angle_neg]
  rw [mul_neg, ← rotation_inv]
  simp [rankTwoGauge, rankTwoInverse]

/-- Coordinates in the fixed order diagonal, lower-left root, upper-right root. -/
def rootCoordinates (A : Matrix2) : Fin 3 → ℂ := ![A 0 0, A 1 0, A 0 1]
def rootReconstruct (v : Fin 3 → ℂ) : Matrix2 := !![v 0, v 2; v 1, -v 0]
def nativeRootCoordinates (A : AdjointModel) : Fin 3 → ℂ := rootCoordinates (modelMatrix A)

theorem rootCoordinates_reconstruct (v : Fin 3 → ℂ) :
    rootCoordinates (rootReconstruct v) = v := by
  funext i
  fin_cases i <;> simp [rootCoordinates, rootReconstruct]

theorem reconstruct_rootCoordinates (A : Matrix2) (hA : Matrix.trace A = 0) :
    rootReconstruct (rootCoordinates A) = A := by
  have h : A 0 0 + A 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hA
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rootReconstruct, rootCoordinates]
  linear_combination -h

theorem nativeRootCoordinates_injective : Function.Injective nativeRootCoordinates := by
  intro A B h
  apply nativeToActual_injective
  apply Subtype.ext
  change modelMatrix A = modelMatrix B
  rw [← reconstruct_rootCoordinates _ (modelMatrix_mem_su2 A).2,
      ← reconstruct_rootCoordinates _ (modelMatrix_mem_su2 B).2]
  exact congrArg rootReconstruct h

theorem conjugation_root_coordinates (z : ℂ) (hz : z ≠ 0) (A : Matrix2) :
    rootCoordinates (rankTwoGauge z * A * rankTwoInverse z) =
      (Matrix.diagonal ![1, z^2, (z^2)⁻¹]).mulVec (rootCoordinates A) := by
  funext i
  fin_cases i <;>
    simp [rootCoordinates, rankTwoGauge, rankTwoInverse, Matrix.mul_apply,
      Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_succ,
      mul_assoc, mul_comm, hz, pow_two]

theorem squared_rotation (ell : ℕ) (theta : ℝ) :
    rotation ((ell : ℝ) * theta) ^ 2 = rotation (((2 * ell : ℕ) : ℝ) * theta) := by
  rw [rotation_pow]
  congr 1
  push_cast
  ring

def nativeCoordinateEquiv : AdjointModel ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  nativeHilbertEquiv.trans SourceAdjointTrace.coordinates

/-- Fixed complex change of basis from the complexified real native coordinates. -/
def complexRootFrame : RootMatrix :=
  !![Complex.I, 0, 0; 0, -1, Complex.I; 0, 1, Complex.I]
def complexRootInverse : RootMatrix :=
  !![-Complex.I, 0, 0; 0, -(1/2), 1/2; 0, -Complex.I/2, -Complex.I/2]

theorem complexRootFrame_inverse : complexRootFrame * complexRootInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complexRootFrame, complexRootInverse, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num

theorem complexRootInverse_frame : complexRootInverse * complexRootFrame = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complexRootFrame, complexRootInverse, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num

theorem nativeRootCoordinates_frame (A : AdjointModel) :
    nativeRootCoordinates A = complexRootFrame.mulVec
      (fun i => (nativeCoordinateEquiv A i : ℂ)) := by
  unfold nativeRootCoordinates
  rw [← toMatrix_nativeHilbertEquiv]
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [rootCoordinates, complexRootFrame, nativeCoordinateEquiv,
      SourceAdjointTrace.coordinates,
      KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toMatrix_apply,
      coordinateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Complex.mul_re, Complex.mul_im]

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
    (C : OrbifoldChart E nu omega)

/-- Exact original isotropy, including its inverse-gauge sign and nonprimitive exponents. -/
theorem actual_isotropy_root_action (k : ℤ) (A : AdjointModel) :
    nativeRootCoordinates (C.isotropy k A) =
      (rootDeck (2 * C.ell) (angle nu k)).mulVec (nativeRootCoordinates A) := by
  have h := congrArg (fun X : su2 => (X : Matrix2))
    (original_isotropy_nativeToActual E C k A)
  change modelMatrix (C.isotropy k A) =
    (deckGauge C.ell (deckCircle nu k) : Matrix2) * modelMatrix A *
      (((deckGauge C.ell (deckCircle nu k))⁻¹ :
        KnotHolonomy.Family.SU2Representation.SU2) : Matrix2) at h
  unfold nativeRootCoordinates
  rw [h, original_deckGauge_matrix, original_inverse_matrix,
    conjugation_root_coordinates _ (rotation_ne_zero _), squared_rotation]
  rfl

/-- Actual original real isotropy matrix, before extending its scalars. -/
def nativeIsotropyRealMatrix (k : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
    (nativeCoordinateEquiv.conj (C.isotropy k).toLinearEquiv.toLinearMap)

theorem nativeIsotropyRealMatrix_entry (k : ℤ) (i j : Fin 3) :
    nativeIsotropyRealMatrix E C k i j =
      nativeCoordinateEquiv
        (C.isotropy k (nativeCoordinateEquiv.symm (Pi.basisFun ℝ (Fin 3) j))) i := by
  simp [nativeIsotropyRealMatrix, LinearEquiv.conj_apply]

/-- This matrix is the literal scalar extension of the same real action. -/
def nativeIsotropyComplex (k : ℤ) : RootMatrix :=
  (nativeIsotropyRealMatrix E C k).map Complex.ofReal

theorem actual_isotropy_complex_intertwines (k : ℤ) :
    complexRootFrame * nativeIsotropyComplex E C k =
      rootDeck (2 * C.ell) (angle nu k) * complexRootFrame := by
  ext i j
  have h := congrFun (actual_isotropy_root_action E C k
    (nativeCoordinateEquiv.symm (Pi.basisFun ℝ (Fin 3) j))) i
  rw [nativeRootCoordinates_frame, nativeRootCoordinates_frame,
    nativeCoordinateEquiv.apply_symm_apply] at h
  simpa [nativeIsotropyComplex, Matrix.mul_apply, Matrix.map_apply,
    nativeIsotropyRealMatrix_entry, Matrix.mulVec, dotProduct,
    Pi.basisFun_apply, Pi.single_apply, apply_ite] using h

/-- Exact similarity to the three root lines, for every original deck element. -/
theorem actual_isotropy_complex_root_similarity (k : ℤ) :
    complexRootFrame * nativeIsotropyComplex E C k * complexRootInverse =
      rootDeck (2 * C.ell) (angle nu k) := by
  rw [actual_isotropy_complex_intertwines, Matrix.mul_assoc,
    complexRootFrame_inverse, Matrix.mul_one]

theorem actual_isotropy_complex_trace (k : ℤ) :
    Matrix.trace (nativeIsotropyComplex E C k) =
      Matrix.trace (rootDeck (2 * C.ell) (angle nu k)) := by
  rw [← actual_isotropy_complex_root_similarity E C k,
    Matrix.trace_mul_cycle, complexRootInverse_frame, Matrix.one_mul]

/-- The original character, with rank-three subtraction, is the prior N4 character. -/
theorem actual_virtual_character (k : ℤ) :
    Matrix.trace (nativeIsotropyComplex E C k) - 3 =
      virtualCharacter (2 * C.ell) (angle nu k) := by
  rw [actual_isotropy_complex_trace]
  rfl

#print axioms actual_isotropy_root_action
#print axioms nativeRootCoordinates_injective
#print axioms actual_isotropy_complex_root_similarity
#print axioms actual_virtual_character

end KnotHolonomy.ContractRevision20261109.SourceActualDeckCharacter
end
