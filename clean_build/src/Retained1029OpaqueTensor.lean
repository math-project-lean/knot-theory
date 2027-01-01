import Incoming1027SameMetricV3
import Bilinear1029PullbackV7
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open SourceActualIncomingMetricRestriction001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingNativeCapGauge001
namespace GG08Reentry1029
open Geometry.GG02.Reentry983

def retained1029Tensor (p:Completion.Surface d.disk) (a:ℝ) (z:E4) : E4→L[ℝ]E4→L[ℝ]ℝ :=
 let r:=(retained950NativeGauge a).symm
 bilinear1029Pullback r.toContinuousLinearMap
   (actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) (r z))

theorem retained1029Tensor_apply (p:Completion.Surface d.disk) (a:ℝ) (z u v:E4) :
 retained1029Tensor x d n S p a z u v=
 actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
 ((retained950NativeGauge a).symm z) ((retained950NativeGauge a).symm u) ((retained950NativeGauge a).symm v) :=rfl

theorem retained1029_full_tensor (hS:S.GeometryConditions) (p:Completion.Surface d.disk) (a:ℝ) :
 ContDiff ℝ ∞ (retained1029Tensor x d n S p a) ∧
 (∀z u v,retained1029Tensor x d n S p a z u v=retained1029Tensor x d n S p a z v u) ∧
 (∀z v:E4,v≠0→0<retained1029Tensor x d n S p a z v v) :=by
 let r:=(retained950NativeGauge a).symm
 refine ⟨?_,?_,?_⟩
 · exact bilinear1029Pullback_smooth r _
     (actualCoverMetricTensor_contDiff n (S.metricData.surfaceMetrics p)
       (S.metricData.normalConnections p) (hS.metric.2.1.2.1 p))
 · intro z u v
   rw [retained1029Tensor_apply,retained1029Tensor_apply]
   exact actualCoverMetricTensor_symmetric n _ _ (r z) (r u) (r v)
 · intro z v hv
   rw [retained1029Tensor_apply]
   exact actualCoverMetricTensor_positive n _ _ (r z) (r v)
     (fun h=>hv (r.injective (h.trans r.map_zero.symm)))
#print axioms retained1029_full_tensor
end GG08Reentry1029
end KnotHolonomy.ContractRevision20261117.SourceForward0306
