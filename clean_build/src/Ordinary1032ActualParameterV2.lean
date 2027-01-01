import Outgoing1031NormalizedTensor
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
namespace GG08Reentry1032
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 SourceOpenInclusionSmooth001

theorem ordinary1032_complement (q:capAttachmentOriginalPiece x d S.completion)
 (z:E4) (hz:z∈(retained949RegularChart x d n S q).domain) :
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 retained949OrdinaryParameter x d n S q z∈S.completion.complementOpen :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 dsimp only
 obtain ⟨_,r,hr,post⟩:=retained949_ordinary_parameter_readback x d n S q z hz
 have reg:(retained949RegularChart x d n S q).projection z∉actualTwoCapDivisor x d S.completion:=
  retained949_regular_target x d n S q ((retained949RegularCoordinate x d n S q).map_source hz)
 change retained949OrdinaryParameter x d n S q z∉range (Completion.surfaceMap d.disk)
 rw [hr]
 exact (not_congr (actualTwoCapDivisor_original_readback x d S.completion r)).mp (post ▸ reg)

def ordinary1032Parameter (q:capAttachmentOriginalPiece x d S.completion)
 (v:(retained949RegularChart x d n S q).domain) :
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ASDGeometry.Complement S.completion) ∞ :=by
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 letI:=S.completion.ambientT2
 let P:=retained949OrdinaryParameter x d n S q
 let b:S.completion.complementOpen:=⟨P v.val,ordinary1032_complement x d n S q v.val v.property⟩
 exact P.trans (openInclusionPartialDiffeomorph (𝓡 4) S.completion.complementOpen b).symm

theorem ordinary1032_source (q:capAttachmentOriginalPiece x d S.completion)
 (v:(retained949RegularChart x d n S q).domain) (z:E4)
 (hz:z∈(retained949RegularChart x d n S q).domain) :
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 z∈(ordinary1032Parameter x d n S q v).source :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 dsimp only
 refine ⟨(retained949_ordinary_parameter_readback x d n S q z hz).1,?_⟩
 let P:=retained949OrdinaryParameter x d n S q
 let b:S.completion.complementOpen:=⟨P v.val,ordinary1032_complement x d n S q v.val v.property⟩
 change P z∈(openInclusionPartialDiffeomorph (𝓡 4) S.completion.complementOpen b).target
 rw [openInclusionPartialDiffeomorph_target]
 exact ordinary1032_complement x d n S q z hz
#print axioms ordinary1032_complement
#print axioms ordinary1032_source
end GG08Reentry1032
end KnotHolonomy.ContractRevision20261117.SourceForward0306
