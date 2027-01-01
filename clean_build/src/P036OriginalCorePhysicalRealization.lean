import P036OriginalTargetDensitySourceReceiver

/-! Actual physical realization of the same original native compact core
in every tensor rank and finite order. The scalar phi is arbitrary here:
only the pointwise zero coefficient is used, so no smoothness or bounded
weight premise is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalCorePhysicalRealization
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.P002I02
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalPhysicalFiniteCore
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
attribute [local instance] originalComplementMeasurableSpace originalComplementBorelSpace

/-- The literal revised zero jet is the literal revised physical coefficient. -/
theorem originalTensorJet_zero_coefficient {p : ℕ}
    (T : ASDAdjoint.CovariantTensor S.bundle p) :
    originalTensorJet S T 0 =
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T :=
  nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint T

/-- No derivative of phi appears in a zero-order physical coefficient. -/
theorem originalWeightedTensor_pointwise_smul {p : ℕ}
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (T : ASDAdjoint.CovariantTensor S.bundle p) (q : ASDGeometry.Complement S.completion) :
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (fun y => phi y • T y) q =
      phi q • KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T q := by
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      ((phi q) • T) q = _
  simp only [KnotHolonomy.ContractRevision20261021.TensorReconstruction.weightedTensor_smul, Pi.smul_apply]

variable (hS : S.GeometryConditions) (p m : ℕ)
  (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) p) (s : OriginalCore S p R)

/-- Exact original MemLp/toLp representative readback at zero order. -/
theorem originalOrderedCoreMap_zero_coefficient :
    ∀ᵐ q ∂S.measure, (originalOrderedCoreMap S hS p m R s).val 0 q =
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (physicalTensor S R s) q := by
  have h := ((physicalCore S hS R m s).val.property.2 0).coeFn_toLp
  change ∀ᵐ q ∂S.measure, (originalOrderedCoreMap S hS p m R s).val 0 q =
    originalTensorJet S (physicalTensor S R s) 0 q at h
  filter_upwards [h] with q hq
  exact hq.trans (congrFun (originalTensorJet_zero_coefficient S (physicalTensor S R s)) q)

/-- The actual original PhysicalRealization field required by CoreGraph.
Its zero tuple, original coefficient map and scalar phi are unchanged. -/
theorem originalNativeCore_physicalRealization
    (phi : ASDGeometry.Complement S.completion → ℝ) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
      p m phi (originalOrderedCoreMap S hS p m R s)
      (fun q => phi q • physicalTensor S R s q) := by
  change ∀ᵐ q ∂S.measure,
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (fun q => phi q • physicalTensor S R s q) q =
      phi q • (originalOrderedCoreMap S hS p m R s).val 0 q
  filter_upwards [originalOrderedCoreMap_zero_coefficient S hS p m R s] with q hq
  exact (originalWeightedTensor_pointwise_smul S phi (physicalTensor S R s) q).trans
    (congrArg (fun z => phi q • z) hq.symm)

#print axioms originalOrderedCoreMap_zero_coefficient
#print axioms originalNativeCore_physicalRealization
end KnotHolonomy.P036OriginalCorePhysicalRealization
