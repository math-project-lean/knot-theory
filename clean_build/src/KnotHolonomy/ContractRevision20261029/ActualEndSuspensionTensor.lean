import KnotHolonomy.ContractRevision20261029.ActualEndSuspensionL2
import KnotHolonomy.ContractRevision20261021.TensorReconstruction

/-! The boundary suspension is an actual original covariant tensor.
The Borel coefficient inverse reconstructs in the same physical fibers,
and on every actual product-tail point this is proved equal to the retained
product-frame reconstruction of the original boundary value. No weak
derivative, completed Sobolev admission or operator equation is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualEndSuspensionTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeProductEndSmoothOneForm NativeEndTranslation NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualEndBorelOneFormCoordinates
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261029.ActualEndSuspensionL2

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- Same-fiber inverse of the actual E21 coefficient vector. The values
outside this one end are auxiliary; every analytic claim below is restricted
to the same actual tail. -/
def actualEndReconstructedTensor (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) : CovariantTensor S.bundle 1 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact fun q => tensorFromMetricCoefficients AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis q 1 (actualEndReconstructionCoefficients S z₀ side anchor w q)

theorem actualEndReconstructedTensor_coefficients (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (actualEndReconstructedTensor S z₀ side anchor w) =
      actualEndReconstructionCoefficients S z₀ side anchor w := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  funext q
  apply PiLp.ext
  rintro ⟨index,out⟩
  change (1 : ℝ) * _ = _
  rw [one_mul]
  exact tensorFromMetricCoefficients_coefficients AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis q 1 (actualEndReconstructionCoefficients S z₀ side anchor w q)
      index out

/-- This is the literal original product-end one-form at the SAME point,
not merely a tensor with the same norm or an independent physical witness. -/
theorem actualEndReconstructedTensor_atPoint (hS : S.GeometryConditions)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (p : NativeEndProduct K side)
    (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    let q := nativeProductEndPoint S.completion side p
    actualEndReconstructedTensor S z₀ side anchor w q =
      ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 4) q) (Fiber S.bundle q)
        (0 : Fin 1) (actualOneFormReconstruct S.completion nu z₀ side (p.1.val,p.2) hp
          S.bundle S.metricData hS.metric ht (w p)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  classical
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let L := actualOneFormReconstruct S.completion nu z₀ side (p.1.val,p.2) hp
    S.bundle S.metricData hS.metric ht (w p)
  let T : ASDAdjoint.CovariantTensor S.bundle 1 := fun r =>
    if hr : r = q then hr.symm ▸ (ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 4) q) (Fiber S.bundle q) (0 : Fin 1) L) else 0
  have hT : T q = ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 4) q) (Fiber S.bundle q) (0 : Fin 1) L := by
    simp only [T,dif_pos rfl]
  have he : actualEndBorelOneFormCoordinates S.completion nu z₀ S.bundle S.adjoint
      ASDDomains.coefficientBasis S.metricData.metric side anchor q (w p) =
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T q := by
    rw [actualEndBorelOneFormCoordinates_reconstruct S.completion nu z₀ S.bundle S.adjoint
      ASDDomains.coefficientBasis S.metricData hS.metric side anchor p ht (w p)]
    ext index
    simp only [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients,one_smul,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient,
      KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates.normalizedTensorCoefficient,
      PiLp.toLp_apply,hT]
    rfl
  have hc : KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (actualEndReconstructedTensor S z₀ side anchor w) q =
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T q := by
    rw [actualEndReconstructedTensor_coefficients,
      actualEndReconstructionCoefficients_atPoint,he]
  exact (weightedTensor_pointwise_injective AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis (fun _ => 1) q one_ne_zero
      (actualEndReconstructedTensor S z₀ side anchor w) T hc).trans hT

/-- Original physical L2 admission of this exact tensor's NEW coefficients. -/
theorem actualEndReconstructedTensor_memLp (hS : S.GeometryConditions) (hnu : 0 < nu)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm)
    (hw : MemLp w 2 (nativeProductEndTailMeasure K (nu : ℝ) side)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (actualEndReconstructedTensor S z₀ side anchor w)) 2
      (S.measure.restrict (nativeProductEndPoint S.completion side ''
        nativeProductEndTail K side)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [actualEndReconstructedTensor_coefficients]
  exact actualEndReconstructionCoefficients_memLp S hS hnu z₀ side anchor w hw

#print axioms actualEndReconstructedTensor_coefficients
#print axioms actualEndReconstructedTensor_atPoint
#print axioms actualEndReconstructedTensor_memLp

end KnotHolonomy.ContractRevision20261029.ActualEndSuspensionTensor
end
