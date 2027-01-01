import Incoming1035CoarseReadbackV2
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

open Incoming809 SourceActualIncomingBallNative001

theorem incoming1035_dictionary_tensor (hn:0<n) (β:ℝ)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (center:incomingCapBall) (z:E4)
 (hz:z∈(incoming949Chart x d n S hn center).domain)
 (reg:(incoming949Chart x d n S hn center).projection z∉actualTwoCapDivisor x d S.completion) :
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 ∀gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
 ActualSameCapMetricRestrictions x d n S hn g β gX →
 ∀P:PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ActualTwoCapComplement x d S.completion) ∞,
 z∈P.source →
 (∀t∈P.source,t∈(incoming949Chart x d n S hn center).domain→
   (P t).val=(incoming949Chart x d n S hn center).projection t) →
 ∀u v:E4,gX.tensor (P z) (mfderiv (𝓡 4) (𝓡 4) P z u) (mfderiv (𝓡 4) (𝓡 4) P z v)=
 incoming1028Tensor x d n S hn center z u v :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 dsimp only
 intro gX res P zp post u v
 let b:incomingComplementOpen:=⟨incoming863InverseChart center z,
   incoming1035_regular_native_point x d n S hn center z hz reg⟩
 let Q:=incoming1035RegularParameter center b
 have zQ:z∈Q.source:=by
  refine ⟨hz,?_⟩
  change incoming863InverseChart center z∈(openInclusionPartialDiffeomorph (𝓡 4) incomingComplementOpen b).target
  rw [openInclusionPartialDiffeomorph_target]
  exact b.property
 let F:=incomingComplementInclusion x d S.completion ∘ actualIncomingNativeCapProjection n ∘ Q
 have germ:(P:E4→ActualTwoCapComplement x d S.completion)=ᶠ[𝓝 z] F:=by
  filter_upwards [P.open_source.mem_nhds zp,Q.open_source.mem_nhds zQ] with t tp tq
  apply Subtype.ext
  exact (post t tp tq.1).trans (incoming1035_coarse_readback x d n S hn center b t tq).symm
 have base:=germ.self_of_nhds
 have derivative:=germ.mfderiv_eq (I:=𝓡 4) (I':=𝓡 4)
 rw [base,derivative]
 exact incoming1035_composite_slots x d n S hn β g center b z zQ gX res u v
#print axioms incoming1035_dictionary_tensor
end GG08Reentry1035
end KnotHolonomy.ContractRevision20261117.SourceForward0306
