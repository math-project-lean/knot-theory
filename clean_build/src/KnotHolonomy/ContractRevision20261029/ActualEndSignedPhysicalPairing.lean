import KnotHolonomy.ContractRevision20261029.ActualEndSignedL2Readback
import KnotHolonomy.ContractRevision20261029.ActualEndSuspensionPairing
import KnotHolonomy.ContractRevision20261029.ActualPhysicalEndIntegral

/-! The signed physical reconstruction is the SAME arbitrary one-tensor
when applied to its actual end readout. Consequently pairings with genuine
physical tests, not independently chosen same-norm tensors, are transported
in the original physical measure. No regularity of the unknown is added. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualEndSignedPhysicalPairing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeProductEndInverse
open NativeProductEndTangentBasis NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualEndSuspensionL2 ActualEndSuspensionTensor ActualEndSuspensionPairing
open ActualEndSignedL2Readback ActualEndSmoothTestReadout ActualPhysicalEndIntegral

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- P_c inverse applied to P_c a is literally a in the same original
fiber, for every tensor value; no smoothness or AE replacement is needed. -/
theorem actualEndSignedReconstruct_readout_eq
    (c : ℝ) (hc : c*c=1) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (a : CovariantTensor S.bundle 1)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    actualEndReconstructedTensor S z₀ side anchor
      (fun r => actualScalarSignCoordinates c (actualEndSignedTestReadout S.bundle nu z₀ c side a r))
      (nativeProductEndPoint S.completion side p) = a (nativeProductEndPoint S.completion side p) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [actualEndReconstructedTensor_atPoint S hS z₀ side anchor _ p ht]
  have hs : actualScalarSignCoordinates c (actualEndSignedTestReadout S.bundle nu z₀ c side a p) =
      actualOneFormCoordinates S.completion nu z₀ side (p.1.val,p.2)
        ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)
        S.bundle (oneFormLinear a (nativeProductEndPoint S.completion side p)) :=
    actualScalarSignCoordinates_involutive c hc _
  rw [hs,actualOneFormReconstruct_coordinates]
  apply ContinuousMultilinearMap.ext
  intro v
  rw [ContinuousMultilinearMap.ofSubsingleton_apply_apply,oneFormLinear_apply]
  congr 1
  funext i
  exact congrArg v (Subsingleton.elim (0 : Fin 1) i)

include hS in
/-- Exact original metric coefficients of that same physical tensor. -/
theorem actualEndSignedReadout_coefficients
    (c : ℝ) (hc : c*c=1) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (a : CovariantTensor S.bundle 1)
    (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    actualEndReconstructionCoefficients S z₀ side anchor
      (fun r => actualScalarSignCoordinates c (actualEndSignedTestReadout S.bundle nu z₀ c side a r))
      (nativeProductEndPoint S.completion side p) =
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) a
        (nativeProductEndPoint S.completion side p) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [← actualEndReconstructedTensor_coefficients]
  have he := actualEndSignedReconstruct_readout_eq S hS c hc z₀ side anchor a p ht
  simp only [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient,
    KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates.normalizedTensorCoefficient,he]

include hS in
/-- Actual pairing with the SAME physical tensor, in the original physical
tail measure. The source may be the entire nonzero maximal-pair source. -/
theorem actualEndSignedPhysical_integral_pairing
    (c : ℝ) (hc : c*c=1) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (v : NativeEndProduct K side → RealForm) (a : CovariantTensor S.bundle 1) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (∫ q in nativeProductEndPoint S.completion side '' nativeProductEndTail K side,
      inner ℝ (actualEndReconstructionCoefficients S z₀ side anchor
        (fun r => actualScalarSignCoordinates c (v r)) q)
        (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
          AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) a q) ∂S.measure) =
      ∫ p, inner ℝ (v p) (actualEndSignedTestReadout S.bundle nu z₀ c side a p)
        ∂nativeProductEndTailMeasure K (nu : ℝ) side := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [actualPhysicalTail_integral S hS z₀ side]
  apply integral_congr_ae
  have ht : ∀ᵐ p ∂nativeProductEndTailMeasure K (nu : ℝ) side,
      p ∈ nativeProductEndTail K side := by
    rw [← nativeProductEndTailMeasure_restrict K (nu : ℝ) side z₀]
    exact ae_restrict_mem (nativeProductEndTail_measurable K side)
  filter_upwards [ht] with p hp
  rw [← actualEndSignedReadout_coefficients S hS c hc z₀ side anchor a p hp,
    actualEndReconstructionCoefficients_atPoint,actualEndReconstructionCoefficients_atPoint,
    actualEndBorelOneFormCoordinates_inner S hS z₀ side anchor p hp,
    actualScalarSignCoordinates_inner c hc]

#print axioms actualEndSignedReconstruct_readout_eq
#print axioms actualEndSignedReadout_coefficients
#print axioms actualEndSignedPhysical_integral_pairing
end KnotHolonomy.ContractRevision20261029.ActualEndSignedPhysicalPairing
end
