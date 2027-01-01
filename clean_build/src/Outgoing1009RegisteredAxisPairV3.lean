import Outgoing1009AxisReferencePair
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
open GG02.Reentry999 GG02.Reentry1002 GG02.Reentry1007 GG02.Outgoing809 GG02.OriginalWeight809
open GG02.Reentry1008 GG02.Reentry995
open GG02.Reentry1006 GG02.Reentry1005
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry998
open GG02.NormalizedFamily809
set_option allowUnsafeReducibility true in
attribute [local reducible] Normalized809Index
theorem outgoing1009_registered_axis_pair (hn:0<n)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ) (β:ℝ)
 (D5:GG05Data x d n S hn g β) (p:Completion.Surface d.disk)
 (bp:retained949Domain x d n S p) (q:actual962FullPiece x d n) (v u:Model 4)
 (hv:v∈(retained809NormalizedChart x d n S hn β p bp).domain)
 (hu:u∈(outgoing809NormalizedChart x d n S hn q).domain)
 (same:(retained809NormalizedChart x d n S hn β p bp).projection v=
  (outgoing809NormalizedChart x d n S hn q).projection u)
 (axis:(retained809NormalizedChart x d n S hn β p bp).projection v∈
  SourceActualTwoCapDivisor001.actualTwoCapDivisor x d S.completion):
 ∃R:OpenPartialHomeomorph (Model 4) (Model 4),
 v∈R.source ∧ R v=u ∧
 R.source⊆(retained809NormalizedChart x d n S hn β p bp).domain ∧
 R.target⊆(outgoing809NormalizedChart x d n S hn q).domain ∧
 ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧
 (∀z∈R.source,0<(fderiv ℝ R z).det) ∧
 (∀z∈R.source,(outgoing809NormalizedChart x d n S hn q).projection (R z)=
   (retained809NormalizedChart x d n S hn β p bp).projection z) :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 let aw:=actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
 let zt:=(retained950NativeGauge aw).symm u
 let w:=actual962Chart x d n hn q zt
 obtain ⟨a,av,src,b,_below,point,window,cover,_chartmem,full,gauge⟩:=
  outgoing1006_actual_window x d n S hn g β D5 p bp q v u hv hu same axis
 let ref:actual962FullPiece x d n:=⟨w,full⟩
 have axw:ref.val∈range (capBranchInclusion x d n):=
  outgoing1007_normalized_axis_point x d n S hn q u hu (same ▸ axis)
 have va:retained950NativeGauge (retained984Weight x d n S p bp.val) a.val=v:=by
  rw [av,ContinuousLinearEquiv.apply_symm_apply]
 have mem:retained950NativeGauge (retained984Weight x d n S p bp.val) a.val∈
   (retained809NormalizedChart x d n S hn β p bp).domain:=va.symm ▸ hv
 let cq:=retained950NativeGauge (actual950OutgoingWeight x d n hn ref (outgoing809SignData x d n S hn ref).center)
   (outgoing809SignData x d n S hn ref).center
 obtain ⟨R,vr,hit,rs,rt,rf,rb,rp,rπ⟩:=
  outgoing1009_axis_reference_pair x d n S hn g β p bp a b point src window ref axw cover gauge mem
 rw [va] at vr hit
 change R v=cq at hit
 have cm:cq∈(outgoing809NormalizedChart x d n S hn ref).domain:=
  (outgoing809_normalized_center x d n S hn ref).1
 have eq:(outgoing809NormalizedChart x d n S hn ref).projection cq=
   (outgoing809NormalizedChart x d n S hn q).projection u:=by
  rw [←hit]
  exact (rπ v vr).trans same
 obtain ⟨K,ck,kh,ks,kt,kf,kb,kp,kπ⟩:=outgoing1005_normalized_pair x d n S hn ref q cq u cm hu eq
 let C:=normalized809Family x d n S hn β
 let F:Native950Arrow (fun i=>(C i).domain) (fun i=>(C i).projection):=
  { sourceChart:=.inr (.inr (.inl ⟨p,bp⟩)),targetChart:=.inl ref,map:=R,
    source_subset:=rs,target_subset:=rt,smooth:=rf,smooth_inverse:=rb,orientation:=rp,projection_eq:=rπ }
 let H:Native950Arrow (fun i=>(C i).domain) (fun i=>(C i).projection):=
  { sourceChart:=.inl ref,targetChart:=.inl q,map:=K,
    source_subset:=ks,target_subset:=kt,smooth:=kf,smooth_inverse:=kb,orientation:=kp,projection_eq:=kπ }
 let J:=F.compose H rfl
 have vm:v∈J.map.source:=by
  refine ⟨vr,?_⟩
  change R v∈K.source
  rw [hit]
  exact ck
 have jh:J.map v=u:=(congrArg K hit).trans kh
 exact ⟨J.map,vm,jh,J.source_subset,J.target_subset,J.smooth,J.smooth_inverse,J.orientation,J.projection_eq⟩
#print axioms outgoing1009_registered_axis_pair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1009
