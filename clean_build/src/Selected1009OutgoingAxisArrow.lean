import Outgoing1009RegisteredAxisPairV3
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1009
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
open GG02.Reentry999 GG02.Reentry997
open GG02.Reentry995 GG02.G5R812
open GG02.Reentry1009 GG02.Outgoing809 GG02.OriginalWeight809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
open GG02.NormalizedFamily809
theorem selected1009_outgoing_axis_arrow (hn:0<n)
 (A:GG06Data x d n S hn)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (D5:GG05Data x d n S hn g A.beta)
 (i j:Fin A.finite.size) (p:Completion.Surface d.disk)
 (bp:retained949Domain x d n S p) (q:actual962FullPiece x d n)
 (hi:A.finite.index i=Sum.inr (Sum.inr (Sum.inl ⟨p,bp⟩)))
 (hj:A.finite.index j=Sum.inl q) (v u:Model 4)
 (hv:v∈(A.chart i).domain) (hu:u∈(A.chart j).domain)
 (same:(A.chart i).projection v=(A.chart j).projection u)
 (axis:(A.chart i).projection v∈SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion):
 ∃F:Native950Arrow (fun k=>(A.chart k).domain) (fun k=>(A.chart k).projection),
 F.sourceChart=i ∧ F.targetChart=j ∧ v∈F.map.source ∧ F.map v=u :=by
 have ci:A.chart i=retained809NormalizedChart x d n S hn A.beta p bp:=by
  simp only [GG06Data.chart,hi,normalized809Family]
 have cj:A.chart j=outgoing809NormalizedChart x d n S hn q:=by
  simp only [GG06Data.chart,hj,normalized809Family]
 rw [ci] at hv axis
 rw [cj] at hu
 rw [ci,cj] at same
 obtain ⟨R,vr,hit,rs,rt,fw,bw,pos,proj⟩:=
  outgoing1009_registered_axis_pair x d n S hn g A.beta D5 p bp q v u hv hu same axis
 let F:Native950Arrow (fun k=>(A.chart k).domain) (fun k=>(A.chart k).projection):=
  {sourceChart:=i,targetChart:=j,map:=R,
   source_subset:=by rw [ci];exact rs,
   target_subset:=by rw [cj];exact rt,
   smooth:=fw,smooth_inverse:=bw,
   projection_eq:=by rw [ci,cj];exact proj,
   orientation:=pos}
 exact ⟨F,rfl,rfl,vr,hit⟩
#print axioms selected1009_outgoing_axis_arrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1009
