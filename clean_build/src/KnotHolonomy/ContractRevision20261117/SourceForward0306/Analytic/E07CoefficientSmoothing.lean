import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07SmoothAverage
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
open NativeEuclideanL2
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)

/-- Finite actual colour-L2 coefficients, reconstructed in the original tensor
fibre. E03 still owns the native completed-section coefficient producer. -/
def nativeTensorCoefficientSmoothed (q : ℕ) (i : A.Chart) (ε : ℝ) (hε : 0 < ε)
    (u : (Fin q → Fin A.dimension) → ChartL2 A.dimension 3) (x : A.Model) :
    NativeAlternating A.dimension q (V i) := by
  letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
  exact orderedAlternatingRetraction A.dimension q (V i)
    (actualModelTensorFromCoefficients (fun k => nativeColourSmoothed A V B i ε hε (u k) x))

theorem nativeTensorCoefficientSmoothed_smooth (q : ℕ) (i : A.Chart) (ε : ℝ) (hε : 0 < ε)
    (u : (Fin q → Fin A.dimension) → ChartL2 A.dimension 3) :
    ContDiffOn ℝ ∞ (nativeTensorCoefficientSmoothed A V B q i ε hε u) (A.domain i) := by
  letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
  exact (orderedAlternatingRetraction A.dimension q (V i)).contDiff.comp_contDiffOn
    (actualModelTensorFromCoefficients_contDiffOn (A.domain i)
      (fun x k => nativeColourSmoothed A V B i ε hε (u k) x)
      (fun k => (nativeColourSmoothed_smooth A V B i ε hε (u k)).contDiffOn))

/-- Reconstruction followed by antisymmetrization is the identity on the
same actual alternating tensor, not an arbitrary coefficient replacement. -/
theorem nativeTensorCoefficient_reconstruct (q : ℕ) (i : A.Chart)
    (T : NativeAlternating A.dimension q (V i)) :
    letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
    orderedAlternatingRetraction A.dimension q (V i)
      (actualModelTensorFromCoefficients (fun k =>
        T (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (k j)))) = T := by
  letI : FiniteDimensional ℝ (V i) := B.finiteDimensional i
  change orderedAlternatingRetraction A.dimension q (V i)
    (actualModelTensorFromCoefficients (fun k => T.toContinuousMultilinearMap
      (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (k j)))) = T
  rw [actualModelTensorFromCoefficients_reconstruct, orderedAlternatingRetraction_apply]

variable (H : NativeHodgeTwoData A V) (R2 : NativeAlternatingTensorData A V B 2)

def nativeGenuineCoefficientSmoothed (i : A.Chart) (ε : ℝ) (hε : 0 < ε)
    (u : (Fin 2 → Fin A.dimension) → ChartL2 A.dimension 3) :
    A.Model → NativeAlternating A.dimension 2 (V i) :=
  nativeGenuineTensorAverageZero A V B H R2 i
    (nativeTensorCoefficientSmoothed A V B 2 i ε hε u)

theorem nativeGenuineCoefficientSmoothed_smooth (i : A.Chart) (ε : ℝ) (hε : 0 < ε)
    (u : (Fin 2 → Fin A.dimension) → ChartL2 A.dimension 3) :
    ContDiffOn ℝ ∞ (nativeGenuineCoefficientSmoothed A V B H R2 i ε hε u) (A.domain i) :=
  nativeGenuineTensorAverageZero_smooth A V B H R2 i _
    (nativeTensorCoefficientSmoothed_smooth A V B 2 i ε hε u)

end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.nativeTensorCoefficientSmoothed_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.nativeTensorCoefficient_reconstruct
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.nativeGenuineCoefficientSmoothed_smooth
