import Incoming1035ParameterV2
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
namespace GG08Reentry1035
open GG08Reentry1027 GG08Reentry1028 Filter

theorem incoming1035_regular_source (center:incomingCapBall) (z:E4)
 (hz:z∈(openInclusionPartialDiffeomorph (𝓡 4) incomingCapBall center).symm.source)
 (reg:(openInclusionPartialDiffeomorph (𝓡 4) incomingCapBall center).symm z∈incomingComplementOpen) :
 ∃b:incomingComplementOpen,z∈(incoming1035RegularParameter center b).source :=by
 let b:incomingComplementOpen:=⟨_,reg⟩
 refine ⟨b,hz,?_⟩
 change (openInclusionPartialDiffeomorph (𝓡 4) incomingCapBall center).symm z∈
  (openInclusionPartialDiffeomorph (𝓡 4) incomingComplementOpen b).target
 rw [openInclusionPartialDiffeomorph_target]
 exact reg

theorem incoming1035_actual_chart_slots (hn:0<n) (β:ℝ)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (center:incomingCapBall) (b:incomingComplementOpen) (z:E4)
 (hz:z∈(incoming1035RegularParameter center b).source) :
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 ∀gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
 ActualSameCapMetricRestrictions x d n S hn g β gX →
 let Q:=incoming1035RegularParameter center b
 let J:=mfderiv (𝓡 4) (𝓡 4) Q z
 let K:=mfderiv (𝓡 4) (𝓡 4) (actualIncomingNativeCapProjection n) (Q z)
 let I:=mfderiv (𝓡 4) (𝓡 4) (incomingComplementInclusion x d S.completion)
   (actualIncomingNativeCapProjection n (Q z))
 ∀u v:E4,gX.tensor (incomingComplementInclusion x d S.completion (actualIncomingNativeCapProjection n (Q z)))
   (I (K (J u))) (I (K (J v)))=incoming1028Tensor x d n S hn center z u v :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 dsimp only
 intro gX res u v
 let Q:=incoming1035RegularParameter center b
 let J:=mfderiv (𝓡 4) (𝓡 4) Q z
 obtain ⟨pt,slots⟩:=incoming1035_parameter_slots center b z hz
 have h:=incoming1027_same_gX_two_slots x d n S hn β g gX res (Q z) (J u) (J v)
 have su:=congrArg (fun L=>L u) slots
 have sv:=congrArg (fun L=>L v) slots
 change _=incomingGlobalTensor x d S hn _ _ _
 rw [h]
 rw [pt]
 exact congrArg₂ (fun (a b:E4)=>incomingGlobalTensor x d S hn
  ((openInclusionPartialDiffeomorph (𝓡 4) incomingCapBall center).symm z) a b) su sv
#print axioms incoming1035_actual_chart_slots
#print axioms incoming1035_regular_source
end GG08Reentry1035
end KnotHolonomy.ContractRevision20261117.SourceForward0306
