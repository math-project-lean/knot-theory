import Outgoing1094RawGerm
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

theorem outgoing1094_target_parent_source (hn:0<n) (q:actual962FullPiece x d n):
 let :=capFilledChartedSpace x d n hn
 (actual962Chart x d n hn q).target⊆(chartAt (EuclideanHalfSpace 4) q.val).source :=by
 let :=capFilledChartedSpace x d n hn
 change (actual962Chart x d n hn q).target⊆(chartAt (EuclideanHalfSpace 4) q.val).source
 intro z hz
 let j:=actual962Chart x d n hn q
 have hy:=j.map_target hz
 have hc:=outgoing1094_source_corner_target x d n hn q (j.symm z) hy
 have hp:cornerChartPoint (𝓡∂4) q.val (j.symm z)∈(chartAt (EuclideanHalfSpace 4) q.val).source :=by
  rcases hc with ⟨h,hh,he⟩
  rw [←he]
  change (chartAt (EuclideanHalfSpace 4) q.val).symm ((𝓡∂4).symm ((𝓡∂4) h))∈_
  rw [(𝓡∂4).left_inv]
  exact (chartAt (EuclideanHalfSpace 4) q.val).map_target hh
 rw [←outgoing1094_raw_corner_point x d n hn q (j.symm z) hy] at hp
 rwa [j.right_inv hz] at hp

theorem outgoing1094_sigma_sign_corner (hn:0<n) (k:Circle)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
 (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
 (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)
 (q:actual962FullPiece x d n) (fixed:capFilledPositiveDeck x d n q.val=q.val):
 let :=capFilledChartedSpace x d n hn
 sigma.restrict (outgoing1093Region x d n S hn q)=
 (cornerChartMeasure (𝓡∂4) volume (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q.val).restrict
  (outgoing1093Region x d n S hn q) :=by
 let :=capFilledChartedSpace x d n hn
 have sub:outgoing1093Region x d n S hn q⊆(chartAt (EuclideanHalfSpace 4) q.val).source:=by
  intro z hz
  exact outgoing1094_target_parent_source x d n hn q
   (((actual962_window_data x d n hn q fixed).2.2.1 hz.1).1)
 have hv:MeasurableSet (outgoing1093Region x d n S hn q):=(outgoing1093_region_open x d n S hn q fixed).measurableSet
 have loc:=phys.2.2.2.2.2.2.1 q.val
 apply Measure.ext
 intro E hE
 have eq:=congrArg (fun mu:Measure (CapFilledCarrier x d n)=>mu (E∩outgoing1093Region x d n S hn q)) loc
 rw [Measure.restrict_apply (hE.inter hv),inter_eq_left.mpr (fun _ hz=>sub hz.2)] at eq
 rw [Measure.restrict_apply hE,Measure.restrict_apply hE]
 exact eq
#print axioms outgoing1094_target_parent_source
#print axioms outgoing1094_sigma_sign_corner
end KnotHolonomy.ContractRevision20261117.SourceForward0306
