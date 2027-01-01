import Outgoing1095RawGram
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


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809

open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983


open Geometry.GG02.Repair809 SourceCornerChartMeasure

theorem outgoing1096_corner_inj (hn:0<n) (q:actual962FullPiece x d n):
 let :=capFilledChartedSpace x d n hn
 Set.InjOn (cornerChartPoint (𝓡∂4) q.val) (cornerChartTarget (𝓡∂4) q.val) :=by
 let :=capFilledChartedSpace x d n hn
 change Set.InjOn (cornerChartPoint (𝓡∂4) q.val) (cornerChartTarget (𝓡∂4) q.val)
 intro y hy z hz eq
 rcases hy with ⟨u,hu,rfl⟩
 rcases hz with ⟨v,hv,rfl⟩
 have pe:(chartAt (EuclideanHalfSpace 4) q.val).symm u=(chartAt (EuclideanHalfSpace 4) q.val).symm v:=by
  simpa only [cornerChartPoint,(𝓡∂4).left_inv] using eq
 exact congrArg (𝓡∂4) ((chartAt (EuclideanHalfSpace 4) q.val).symm.injOn hu hv pe)

theorem outgoing1096_active_preimage (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val):
 let :=capFilledChartedSpace x d n hn
 cornerChartTarget (𝓡∂4) q.val ∩ cornerChartPoint (𝓡∂4) q.val ⁻¹' outgoing1093Region x d n S hn q=
 (actual962Chart x d n hn q).source ∩ (actual962Chart x d n hn q) ⁻¹' outgoing1093Region x d n S hn q :=by
 let :=capFilledChartedSpace x d n hn
 let j:=actual962Chart x d n hn q
 ext y
 constructor
 · intro hy
   have ht:cornerChartPoint (𝓡∂4) q.val y∈j.target:=
    ((actual962_window_data x d n hn q fixed).2.2.1 hy.2.1).1
   let u:=j.symm (cornerChartPoint (𝓡∂4) q.val y)
   have hu:u∈j.source:=j.map_target ht
   have eq:cornerChartPoint (𝓡∂4) q.val u=cornerChartPoint (𝓡∂4) q.val y:=
    (outgoing1094_raw_corner_point x d n hn q u hu).symm.trans (j.right_inv ht)
   have eu:u=y:=outgoing1096_corner_inj x d n hn q
    (outgoing1094_source_corner_target x d n hn q u hu) hy.1 eq
   have hys:y∈j.source:=eu ▸ hu
   refine ⟨hys,?_⟩
   change j y∈outgoing1093Region x d n S hn q
   rw [outgoing1094_raw_corner_point x d n hn q y hys]
   exact hy.2
 · intro hy
   refine ⟨outgoing1094_source_corner_target x d n hn q y hy.1,?_⟩
   change cornerChartPoint (𝓡∂4) q.val y∈outgoing1093Region x d n S hn q
   rw [←outgoing1094_raw_corner_point x d n hn q y hy.1]
   exact hy.2
#print axioms outgoing1096_corner_inj
#print axioms outgoing1096_active_preimage
end KnotHolonomy.ContractRevision20261117.SourceForward0306
