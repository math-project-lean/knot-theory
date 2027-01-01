import Selected1061CompactBoundsV2
import Null1061API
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
open scoped ENNReal
namespace GG09Selected1061
open SourceCornerChartMeasure SourceChartMetricDensity SourceActualIncomingBallDensity001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingBallNative001 Incoming809
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
theorem actual_domain_compact_exhaustion (hn:0<n)
 (D:GG07Data x d n S hn) (i:Fin D.charts.finite.size) :
 ∃K:ℕ→Set E4,Monotone K ∧ (∀m,IsCompact (K m)) ∧ (∀m,K m⊆(D.charts.chart i).domain) ∧
  (⋃m,K m)=(D.charts.chart i).domain :=by
 let U:=(D.charts.chart i).domain
 have op:IsOpen U:=(D.charts.chart i).domain_open
 let : LocallyCompactSpace U:=op.isOpenEmbedding_subtypeVal.locallyCompactSpace
 let : SigmaCompactSpace U:=sigmaCompactSpace_of_locallyCompact_secondCountable
 let K:ℕ→Set E4:=fun m=>Subtype.val '' compactCovering U m
 refine ⟨K,?_,fun m=>(isCompact_compactCovering U m).image continuous_subtype_val,?_,?_⟩
 · intro m l hml
   exact Set.image_mono (compactCovering_subset U hml)
 · intro m y hy
   obtain ⟨q,_,rfl⟩:=hy
   exact q.property
 · ext y
   constructor
   · intro hy
     obtain ⟨m,q,_,rfl⟩:=Set.mem_iUnion.mp hy
     exact q.property
   · intro hy
     obtain ⟨m,hm⟩:=exists_mem_compactCovering (⟨y,hy⟩:U)
     exact Set.mem_iUnion.mpr ⟨m,⟨⟨y,hy⟩,hm,rfl⟩⟩

theorem actual_bounded_compact_exhaustion (hn:0<n)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (D:GG07Data x d n S hn) (M:GG08Data x d n S hn g D) (i:Fin D.charts.finite.size) :
 ∃(K:ℕ→Set E4)(B:ℕ→ℝ),Monotone K ∧ (∀m,IsCompact (K m)) ∧
 (∀m,K m⊆(D.charts.chart i).domain) ∧ (⋃m,K m)=(D.charts.chart i).domain ∧
 (∀m,0≤B m ∧ ∀y∈K m,0<selectedRealGram x d n S hn g D M i y ∧
  selectedRealGram x d n S hn g D M i y≤B m) :=by
 obtain ⟨K,mono,hc,hs,cover⟩:=actual_domain_compact_exhaustion x d n S hn D i
 have bounds:=fun m=>actual_compact_Gram_bound x d n S hn g D M i (K m) (hc m) (hs m)
 choose B hb using bounds
 exact ⟨K,B,mono,hc,hs,cover,hb⟩
#print axioms actual_domain_compact_exhaustion
#print axioms actual_bounded_compact_exhaustion
end GG09Selected1061
end KnotHolonomy.ContractRevision20261117.SourceForward0306
