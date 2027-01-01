import KnotHolonomy.ContractRevision20261030.ActualReferencePairClosure
import KnotHolonomy.ContractRevision20261030.RealHilbertDenseAdjointKernel

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The nullspace of the closed-pair output projection's Hilbert adjoint is
exactly the annihilator of the SAME genuine original m-core outputs.
This criterion needs no closability or maximal-domain identification.
The subsequent physical transpose-flux and tail proofs must still use
these original tests and the original scalar/self-dual normalization.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairAdjointKernel
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualBackgroundBracketInterior ActualOriginalLowerClosure
open ActualReferencePairClosure RealHilbertDenseAdjointKernel

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

local instance actualSourceH0_complete :
    CompleteSpace (OriginalTensorSobolevModule S 1 0) :=
  (revisedSobolevSubmodule_isClosed S.bundle S.atlas S.adjoint S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 0).completeSpace_coe

local instance actualAuxiliaryTarget_complete : CompleteSpace (actualAuxiliaryTarget S) :=
  (actualTargetZeroJetReadout S).range.isClosed_topologicalClosure.completeSpace_coe

local instance actualPair_complete (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S) :
    CompleteSpace (actualReferencePairSpace S D0) :=
  (actualReferenceHighPairMap S D0).range.isClosed_topologicalClosure.completeSpace_coe

theorem actualReferencePairOutput_adjoint_kernel_iff
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (y : actualAuxiliaryTarget S) :
    ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := actualReferencePairSpace S D0)
      (F := actualAuxiliaryTarget S) (actualReferencePairOutput S D0) y =
        (0 : actualReferencePairSpace S D0) ↔
      ∀ b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order,
        inner ℝ (actualHighToBaseTarget S (D0 (actualBracketCoreElement S 1 S.order b))) y = 0 := by
  let NX : NormedSpace ℝ (actualReferencePairSpace S D0) := inferInstance
  let NY : NormedSpace ℝ (actualAuxiliaryTarget S) := inferInstance
  let IX : InnerProductSpace ℝ (actualReferencePairSpace S D0) :=
    { (inferInstance : InnerProductSpace ℝ (actualReferencePairSpace S D0)) with
      toNormedSpace := NX }
  let IY : InnerProductSpace ℝ (actualAuxiliaryTarget S) :=
    { (inferInstance : InnerProductSpace ℝ (actualAuxiliaryTarget S)) with
      toNormedSpace := NY }
  have hgeneric := @realHilbert_adjoint_kernel_iff_dense_annihilator
    (actualReferencePairSpace S D0) (actualAuxiliaryTarget S)
    (KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order)
    inferInstance IX inferInstance inferInstance IY inferInstance
  have h := hgeneric (actualReferencePairOutput S D0)
    (fun b => actualReferenceHighToPair S D0 (actualBracketCoreElement S 1 S.order b))
    (actualReferencePairCore_dense S D0) y
  simpa only [actualReferencePairOutput_high] using h

#print axioms actualReferencePairOutput_adjoint_kernel_iff
end KnotHolonomy.ContractRevision20261030.ActualReferencePairAdjointKernel
end
