import P053E29RawOriginalNativePhysicalCore
import KnotHolonomy.ContractRevision20261021.CanonicalMetricMeasurability

/-! The original revised weighted jets are measurable in their exact
canonical Borel coordinates. This invokes the existing old measurability
proof and the actual adjoint constant Gram matrix. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalJetMeasurability
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.CanonicalMetricMeasurability
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

theorem smooth_weightedJet_measurable {r : ℕ}
    (T : ASDAdjoint.CovariantTensor S.bundle r)
    (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (n : ℕ) :
    Measurable (ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      (fun _ => 1) T n) := by
  letI := S.completion.ambientT2
  let G0 := basisFiberGram ASDDomains.coefficientBasis
  have hG : ∀ (a x : ASDGeometry.Complement S.completion)
      (hx : x ∈ ContractRevision20261020.NativeFixedChartTensorAssembly.nativeTensorChartBase
        (n := 4) (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel a),
      basisFiberGram (fixedFiberBasis (n := 4) (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel ASDDomains.coefficientBasis a x hx) = G0 := by
    intro a x hx
    exact fixedAdjointFiberGram_constant S.bundle S.adjoint ASDDomains.coefficientBasis a x hx
  exact weightedJet_measurable_of_fixed_fiber_gram ASDAdjoint.AdjointModel
    S.metricData.metric ASDDomains.coefficientBasis S.nativeAdjoint.val S.nativeAdjoint.property.1
    G0 hG (fun _ => 1) measurable_const T hT n

theorem physical_weightedJet_aestronglyMeasurable (hS : S.GeometryConditions) {r : ℕ}
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) r) (s : OriginalCore S r R) (n : ℕ) :
    AEStronglyMeasurable
      (ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
        S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) (physicalTensor S R s) n) S.measure := by
  exact (smooth_weightedJet_measurable S (physicalTensor S R s)
    (physicalTensor_smooth S R s) n).aestronglyMeasurable

#print axioms smooth_weightedJet_measurable
#print axioms physical_weightedJet_aestronglyMeasurable
end KnotHolonomy.P036OriginalJetMeasurability
