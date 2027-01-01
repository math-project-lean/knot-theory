import Ordinary1017PostedRatioV2
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1017
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.RetainedRepair809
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
open SourceActualCapCyclicCover



open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceCapFilledChartEmbedding
open SourceCapHalfspaceModel SourceInteriorEuclideanCharts SourceCapFilledChartedSpace


open SourceSmoothCollarInclusions SourceActualTwoCapSmooth001




open GG02.OriginalFrame809 GG06.Reentry981
open GG02.Reentry984
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
open GG02.Reentry1014
theorem outgoing1017_ordinary_projection_ratio
 (q:capAttachmentOriginalPiece x d S.completion) (z:E4)
 (f:E4→E4) (U:Set E4) (oU:IsOpen U) (hz:z∈U):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 letI:=S.completion.ambientT2
 z∈(retained949OrdinaryParameter x d n S q).source →
 (∀u∈U,∃c:capAttachmentBall x d,∃r:capAttachmentOriginalPiece x d S.completion,
  c.val=f u ∧ r.val=retained949OrdinaryParameter x d n S q u ∧
  Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c=rightInclusion (actualTwoCapOverlap x d S.completion) r) →
 ∃c:ℝ,0<c ∧ (-1:ℝ)*(fderiv ℝ f z).det=c*retained809OrdinaryWeight x d n S q z :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 intro source witness
 obtain ⟨k,amb,phys⟩:=outgoing1014_parameter_germs x d n S
  (retained949OrdinaryParameter x d n S q) f U oU z hz witness
 exact ordinary1017_posted_scalar_ratio x d n S q true z k f source amb phys
#print axioms outgoing1017_ordinary_projection_ratio
theorem incoming1017_ordinary_projection_ratio
 (q:capAttachmentOriginalPiece x d S.completion) (z:E4)
 (f:E4→E4) (U:Set E4) (oU:IsOpen U) (hz:z∈U):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 letI:=S.completion.ambientT2
 z∈(retained949OrdinaryParameter x d n S q).source →
 (∀u∈U,∃c:incomingCapBall,∃r:capAttachmentOriginalPiece x d S.completion,
  c.val=f u ∧ r.val=retained949OrdinaryParameter x d n S q u ∧
  Geometry.GP942.Rescue809.incomingInclusion x d S.completion c=rightInclusion (actualTwoCapOverlap x d S.completion) r) →
 ∃c:ℝ,0<c ∧ (1:ℝ)*(fderiv ℝ f z).det=c*retained809OrdinaryWeight x d n S q z :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 intro source witness
 obtain ⟨k,amb,phys⟩:=incoming1014_parameter_germs x d n S
  (retained949OrdinaryParameter x d n S q) f U oU z hz witness
 exact ordinary1017_posted_scalar_ratio x d n S q false z k f source amb phys
#print axioms incoming1017_ordinary_projection_ratio
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1017
