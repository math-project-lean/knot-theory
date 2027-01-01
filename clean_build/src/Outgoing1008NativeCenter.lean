import Outgoing1008JointGate
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1008
open GG02.G5R812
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
attribute [local reducible] axisBox fullDisk punctBox axisPlane
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
open SourceActualIncomingBallNative001
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
open GG06.Rescue809 GG02.OriginalFrame809 GG02.OriginalBeta809 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry996 GG02.Reentry993
open GG02.Reentry999 GG02.Reentry1002 GG02.Reentry1007 GG02.Outgoing809 GG02.OriginalWeight809
theorem outgoing1008_native_center (hn:0<n) (a:axisPlane) (δ:ℝ)
 (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n))
 (emb:IsOpenEmbedding (fun q=>(L q).val.2)) (q₀:axisBox a δ)
 (q:actual962FullPiece x d n) (matched:q.val=(L q₀).val.2)
 (axis:q.val∈range (capBranchInclusion x d n))
 (ws wt:ℝ) (V:Set (Coord 4)) (oV:IsOpen V)
 (weight:wt=actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center):
 let es:=GG02.original891SourceFrame
 let et:=GG02.original891TargetFrame
 let P:=outgoing884Pair x d n hn a δ L emb q₀ es et
 let Q:=coordinate990Partial P ws wt V oV
 let T:=native950FrameConjugate es Q
 es.symm (originalBoxPos q₀)∈V →
 retained950NativeGauge ws (originalBoxPos q₀)∈T.source ∧
 T (retained950NativeGauge ws (originalBoxPos q₀))=
 retained950NativeGauge (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)
   (outgoing809SignData x d n S hn q).center :=by
 intro es et P Q T cv
 let c:=es.symm (originalBoxPos q₀)
 have ps:c∈P.source:=(outgoing884_center x d n hn a δ L emb q₀ es et).1
 have qs:axis953Frame ws c∈Q.source:=
  (coordinate990_source P ws wt V oV c).mpr ⟨cv,ps⟩
 have rep:retained950NativeGauge ws (originalBoxPos q₀)=es (axis953Frame ws c):=by
  have h:=gauge999_native_apply ws c
  change retained950NativeGauge ws (es (es.symm (originalBoxPos q₀)))=es (axis953Frame ws c) at h
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
 rw [rep]
 constructor
 · apply (native950_frame_source es Q _).mpr
   simpa only [ContinuousLinearEquiv.symm_apply_apply] using qs
 · rw [native950_frame_apply,coordinate990_apply]
   have coord:=outgoing1007_reference_coordinate x d n S hn a δ L emb q₀ q matched axis es et
   change et (P c)=(outgoing809SignData x d n S hn q).center at coord
   have frames:et=es:=rfl
   have coord':es (P c)=(outgoing809SignData x d n S hn q).center:=
    (congrArg (fun e:Coord 4≃L[ℝ]E4=>e (P c)) frames).symm.trans coord
   calc
    es (axis953Frame wt (P c))=retained950NativeGauge wt (es (P c)):=
     (gauge999_native_apply wt (P c)).symm
    _=retained950NativeGauge wt (outgoing809SignData x d n S hn q).center:=congrArg (retained950NativeGauge wt) coord'
    _=retained950NativeGauge (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)
      (outgoing809SignData x d n S hn q).center:=
     congrArg (fun w=>retained950NativeGauge w (outgoing809SignData x d n S hn q).center) weight
#print axioms outgoing1008_native_center
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1008
