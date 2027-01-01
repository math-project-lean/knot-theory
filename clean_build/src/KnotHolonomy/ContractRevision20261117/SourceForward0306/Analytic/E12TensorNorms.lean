import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E12Support
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07CoefficientBounds
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeCompactMultipliers
open NativeEuclideanL2 NativeFiniteFourier NativeIntegerFourierJets NativeInvariantSmoothing

abbrev TensorCoefficientHilbert (d r n : ℕ) :=
  EuclideanSpace ℝ ((Fin n → Fin d) × Fin r)

/-- Actual scalar entries of the same ordered tensor on the actual basis. -/
def tensorCoefficientLinear (d r n : ℕ) :
    NativeOrdered d n (NativeE r) →ₗ[ℝ] TensorCoefficientHilbert d r n where
  toFun T := WithLp.toLp 2 (fun p =>
    T (fun j => EuclideanSpace.basisFun (Fin d) ℝ (p.1 j)) p.2)
  map_add' := by intro T S; ext p; rfl
  map_smul' := by intro c T; ext p; rfl

def tensorCoefficientCLM (d r n : ℕ) :
    NativeOrdered d n (NativeE r) →L[ℝ] TensorCoefficientHilbert d r n := by
  letI := nativeOrderedFiniteDimensional d n (NativeE r)
  exact LinearMap.toContinuousLinearMap (tensorCoefficientLinear d r n)

def tensorCoefficientUnflatten (d r n : ℕ) :
    TensorCoefficientHilbert d r n →ₗ[ℝ] ((Fin n → Fin d) → NativeE r) where
  toFun c a := WithLp.toLp 2 (fun j => c (a,j))
  map_add' := by intro c e; funext a; ext j; rfl
  map_smul' := by intro c e; funext a; ext j; rfl

def tensorReconstructionLinear (d r n : ℕ) :
    TensorCoefficientHilbert d r n →ₗ[ℝ] NativeOrdered d n (NativeE r) :=
  (orderedCoefficientReconstructionLinear d n (NativeE r)).comp
    (tensorCoefficientUnflatten d r n)

def tensorReconstructionCLM (d r n : ℕ) :
    TensorCoefficientHilbert d r n →L[ℝ] NativeOrdered d n (NativeE r) :=
  LinearMap.toContinuousLinearMap (tensorReconstructionLinear d r n)

def tensorCoordinateEnergy (d r n : ℕ) (T : NativeOrdered d n (NativeE r)) : ℝ :=
  ∑ a : Fin n → Fin d, ‖T (fun j => EuclideanSpace.basisFun (Fin d) ℝ (a j))‖^2

theorem tensorCoefficient_norm_sq (d r n : ℕ) (T : NativeOrdered d n (NativeE r)) :
    ‖tensorCoefficientCLM d r n T‖^2 = tensorCoordinateEnergy d r n T := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ p : (Fin n → Fin d) × Fin r,
      ‖T (fun j => EuclideanSpace.basisFun (Fin d) ℝ (p.1 j)) p.2‖^2) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  exact (EuclideanSpace.norm_sq_eq
    (T (fun j => EuclideanSpace.basisFun (Fin d) ℝ (a j)))).symm

theorem tensorReconstruction_coefficients (d r n : ℕ) (T : NativeOrdered d n (NativeE r)) :
    tensorReconstructionCLM d r n (tensorCoefficientCLM d r n T) = T := by
  apply actualModelTensor_ext_basis
  intro a
  change actualModelTensorFromCoefficients
    (fun b => WithLp.toLp 2 (fun j => T
      (fun k => EuclideanSpace.basisFun (Fin d) ℝ (b k)) j))
      (fun k => EuclideanSpace.basisFun (Fin d) ℝ (a k)) =
    T (fun k => EuclideanSpace.basisFun (Fin d) ℝ (a k))
  rw [actualModelTensorFromCoefficients_basis]

/-- Explicit constants are norms of the above actual fixed finite matrices,
plus one. They are constructed from d,r,n, not supplied norm equivalences. -/
def tensorEncodingConstant (d r n : ℕ) : ℝ := 1 + ‖tensorCoefficientCLM d r n‖^2
def tensorDecodingConstant (d r n : ℕ) : ℝ := 1 + ‖tensorReconstructionCLM d r n‖^2

theorem tensorCoordinateEnergy_le_operator (d r n : ℕ) (T : NativeOrdered d n (NativeE r)) :
    tensorCoordinateEnergy d r n T ≤ tensorEncodingConstant d r n * ‖T‖^2 := by
  have h := (tensorCoefficientCLM d r n).le_opNorm T
  have hn := norm_nonneg (tensorCoefficientCLM d r n T)
  have hm := mul_nonneg (norm_nonneg (tensorCoefficientCLM d r n)) (norm_nonneg T)
  have hs : ‖tensorCoefficientCLM d r n T‖^2 ≤
      ‖tensorCoefficientCLM d r n‖^2 * ‖T‖^2 := by nlinarith
  rw [tensorCoefficient_norm_sq] at hs
  unfold tensorEncodingConstant
  nlinarith [sq_nonneg ‖T‖]

theorem tensorOperator_le_coordinateEnergy (d r n : ℕ) (T : NativeOrdered d n (NativeE r)) :
    ‖T‖^2 ≤ tensorDecodingConstant d r n * tensorCoordinateEnergy d r n T := by
  have h := (tensorReconstructionCLM d r n).le_opNorm (tensorCoefficientCLM d r n T)
  rw [tensorReconstruction_coefficients] at h
  have hm := mul_nonneg (norm_nonneg (tensorReconstructionCLM d r n))
    (norm_nonneg (tensorCoefficientCLM d r n T))
  have hs : ‖T‖^2 ≤ ‖tensorReconstructionCLM d r n‖^2 *
      ‖tensorCoefficientCLM d r n T‖^2 := by nlinarith [norm_nonneg T]
  rw [tensorCoefficient_norm_sq] at hs
  have he : 0 ≤ tensorCoordinateEnergy d r n T := by
    rw [← tensorCoefficient_norm_sq]; positivity
  unfold tensorDecodingConstant
  nlinarith

theorem tensorEquivalenceConstants_positive (d r n : ℕ) :
    0 < tensorEncodingConstant d r n ∧ 0 < tensorDecodingConstant d r n := by
  constructor <;> simp only [tensorEncodingConstant, tensorDecodingConstant] <;> positivity

end NativeCompactMultipliers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.tensorReconstruction_coefficients
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.tensorCoordinateEnergy_le_operator
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeCompactMultipliers.tensorOperator_le_coordinateEnergy
