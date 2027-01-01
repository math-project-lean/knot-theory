import Outgoing1008NativeCenter
import Outgoing1008PositiveLocal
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
theorem outgoing1009_axis_reference_pair (hn:0<n)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ) (β:ℝ)
 (p:Completion.Surface d.disk) (bp:retained949Domain x d n S p)
 (a:axisPlane) (b:UnitS3 × capAttachmentTimeOpen x d)
 (point:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion true b)
 (src:a.val∈uniformizingSource S.completion n (S.atlas.charts p).chart)
 (window:Outgoing933SignedNativeWindow x d n S hn g β p a)
 (q:actual962FullPiece x d n) (axis:q.val∈range (capBranchInclusion x d n))
 (cover:(capBranchedProjection x d n q.val).val=(capAttachmentCapPoint x d b).val)
 (gh:retained950NativeGauge (retained984Weight x d n S p bp.val)=retained950NativeGauge (retained984Weight x d n S p a.val))
 (mem:retained950NativeGauge (retained984Weight x d n S p bp.val) a.val∈
   (retained809NormalizedChart x d n S hn β p bp).domain):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 letI:=capFilledChartedSpace x d n hn
 letI:=capFilledIsManifold x d n hn
 let v:=retained950NativeGauge (retained984Weight x d n S p bp.val) a.val
 let cq:=retained950NativeGauge (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)
   (outgoing809SignData x d n S hn q).center
 ∃R:OpenPartialHomeomorph (Model 4) (Model 4),
 v∈R.source ∧ R v=cq ∧
 R.source⊆(retained809NormalizedChart x d n S hn β p bp).domain ∧
 R.target⊆(outgoing809NormalizedChart x d n S hn q).domain ∧
 ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧
 (∀u∈R.source,0<(fderiv ℝ R u).det) ∧
 (∀u∈R.source,(outgoing809NormalizedChart x d n S hn q).projection (R u)=
   (retained809NormalizedChart x d n S hn β p bp).projection u) :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 intro v cq
 obtain ⟨δ,hd,L,emb,_param,matched,post,V,oV,cV,_sub,safe,positive,_projection⟩:=
  outgoing995_aligned_positive x d n S hn g β p a b point src window q.val cover
 let q₀:=actual950AxisCenter a hd
 let es:=GG02.original891SourceFrame
 let et:=GG02.original891TargetFrame
 let P:=outgoing884Pair x d n hn a δ L emb q₀ es et
 let ws:=retained984Weight x d n S p a.val
 let wt:= -(Native911.sc02ChartSign x d n hn (outgoing865SameInteriorLift x d n hn L q₀)
   (et (P (es.symm a.val))))
 let Q:=coordinate990Partial P ws wt V oV
 let T:=native950FrameConjugate es Q
 have sw:normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart
   (normalUniformizingCoordinates n (es (es.symm a.val)))=ws:=by
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl
 change _ ∧ _ ∧ ContDiffOn ℝ ∞ _ _ ∧ ContDiffOn ℝ ∞ _ _ ∧ _ ∧ _ at positive
 rw [sw] at positive
 have tw:wt=actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center:=by
  have h:=outgoing1007_reference_weight x d n S hn a δ L emb q₀ q matched axis es et
  change -Native911.sc02ChartSign x d n hn _ (et (P (es.symm (originalBoxPos (actual950AxisCenter a hd)))))=_ at h
  rw [actual950_axis_center] at h
  exact h
 have cv:es.symm (originalBoxPos q₀)∈V:=by
  change es.symm (originalBoxPos (actual950AxisCenter a hd))∈V
  rw [actual950_axis_center]
  exact cV
 have cen:=outgoing1008_native_center x d n S hn a δ L emb q₀ q matched axis ws wt V oV tw cv
 have veq:v=retained950NativeGauge ws (originalBoxPos q₀):=by
  change retained950NativeGauge (retained984Weight x d n S p bp.val) a.val=_
  rw [gh]
  change retained950NativeGauge ws a.val=retained950NativeGauge ws (originalBoxPos (actual950AxisCenter a hd))
  rw [actual950_axis_center]
 obtain ⟨R,rs,agree,rsub,rtarget,fw,bw,pos,proj⟩:=
  outgoing1008_native_positive_local x d n S hn β p bp a δ L emb post q₀ ws wt V oV gh q matched tw safe
   positive.2.2.1 positive.2.2.2.1 positive.2.2.2.2.1
 have vs:v∈T.source:=veq.symm ▸ cen.1
 have hit:T v=cq:=by rw [veq];exact cen.2
 have vr:v∈R.source:=by
  rw [rs]
  refine ⟨vs,mem,?_⟩
  change T v∈(outgoing809NormalizedChart x d n S hn q).domain
  rw [hit]
  exact (outgoing809_normalized_center x d n S hn q).1
 refine ⟨R,vr,(agree v vr).trans hit,rsub,rtarget,fw,bw,pos,proj⟩
#print axioms outgoing1009_axis_reference_pair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1009
