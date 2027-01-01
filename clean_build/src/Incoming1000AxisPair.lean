import Incoming1000CenterV2
import Incoming1000PositiveLocal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1000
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
theorem incoming1000_axis_positive_pair (hn:0<n) (β:ℝ)
 (p:Completion.Surface d.disk) (bp:retained949Domain x d n S p)
 (a:axisPlane) (b:UnitS3 × capAttachmentTimeOpen x d)
 (point:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b)
 (src:a.val∈uniformizingSource S.completion n (S.atlas.charts p).chart)
 (window:Incoming933SignedNativeWindow x d n S hn β p a)
 (w:incomingCapBall) (cover:incomingNativeBallMap n w=incomingAttachmentCapPoint x d b)
 (gh:retained950NativeGauge (retained984Weight x d n S p bp.val)=retained950NativeGauge (retained984Weight x d n S p a.val))
 (center:incomingCapBall)
 (mem:retained950NativeGauge (retained984Weight x d n S p bp.val) a.val∈
   (retained809NormalizedChart x d n S hn β p bp).domain):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 let v:=retained950NativeGauge (retained984Weight x d n S p bp.val) a.val
 ∃R:OpenPartialHomeomorph (Model 4) (Model 4),
 v∈R.source ∧ R v=w.val ∧
 R.source⊆(retained809NormalizedChart x d n S hn β p bp).domain ∧
 R.target⊆(incoming949Chart x d n S hn center).domain ∧
 ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧
 (∀u∈R.source,0<(fderiv ℝ R u).det) ∧
 (∀u∈R.source,(incoming949Chart x d n S hn center).projection (R u)=
   (retained809NormalizedChart x d n S hn β p bp).projection u) :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 intro v
 obtain ⟨δ,hd,L,emb,_param,matched,post,V,oV,cV,sub,safe,positive,_projection⟩:=
  incoming995_aligned_positive x d n S hn β p a b point src window w cover
 let q₀:=actual950AxisCenter a hd
 let es:=GG02.original891SourceFrame
 let et:=GG02.original891TargetFrame
 let s:=fun q:axisBox a δ=>es.symm (originalBoxPos q)
 let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
 let t:=fun q=>incoming773LiftPoint x d n (L q)
 let j:=incoming872CoordinateChart (t q₀) et
 let P:=coordinate880Partial q₀ s hs t emb j
 let ws:=retained984Weight x d n S p a.val
 let Q:=coordinate990Partial P ws 1 V oV
 let T:=native950FrameConjugate es Q
 have weight:normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart
   (normalUniformizingCoordinates n (es (es.symm a.val)))=ws:=by
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl
 change _ ∧ _ ∧ ContDiffOn ℝ ∞ _ _ ∧ ContDiffOn ℝ ∞ _ _ ∧ _ ∧ _ at positive
 rw [weight] at positive
 have cv:s q₀∈V:=by
  change es.symm (originalBoxPos (actual950AxisCenter a hd))∈V
  rw [actual950_axis_center]
  exact cV
 have cen:=incoming1000_native_center x d n a δ L emb q₀ ws V oV cv
 have veq:v=retained950NativeGauge ws (originalBoxPos q₀):=by
  change retained950NativeGauge (retained984Weight x d n S p bp.val) a.val=_
  rw [gh]
  change retained950NativeGauge ws a.val=retained950NativeGauge ws (originalBoxPos (actual950AxisCenter a hd))
  rw [actual950_axis_center]
 obtain ⟨R,rs,agree,rsub,rtarget,fw,bw,pos,proj⟩:=
  incoming1000_native_positive_local x d n S hn β p bp a δ L emb post q₀ ws V oV gh center safe
   positive.2.2.1 positive.2.2.2.1 positive.2.2.2.2.1
 have vs:v∈T.source:=veq.symm ▸ cen.1
 have vr:v∈R.source:=by rw [rs];exact ⟨vs,mem⟩
 refine ⟨R,vr,?_,rsub,rtarget,fw,bw,pos,proj⟩
 rw [agree v vr,veq,cen.2]
 exact congrArg Subtype.val matched.symm
#print axioms incoming1000_axis_positive_pair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1000
