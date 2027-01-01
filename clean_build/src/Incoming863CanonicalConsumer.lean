import Incoming863PhysicalSupplier

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001





open SourceActualIncomingBallNative001 SourceOpenCollarGluing


open SourceActualIncomingMetricDeck001

open SourceActualIncomingGlobalMetric001
open SourceOpenInclusionSmooth001
theorem incoming863_canonical_D3_window (hn:0<n) (hS:S.GeometryConditions)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ]ℝ) (β:ℝ)
 (D3:GG03Data x d n S hn g β) (p:Completion.Surface d.disk) (a:axisPlane) :
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 ∀_ha:a.val∈(S.atlas.charts p).chart.chart.source,
 ∀b:UnitS3 × capAttachmentTimeOpen x d,
 (S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b →
 b.2.val<β →
 ∃δ:ℝ,0<δ ∧ ∃W:Set (IncomingNativeFilledSeam x d n),
 ∃F:punctBox (a:=a) (R:=δ) ≃ₜ W,
 (∀u,(F u).val.val.1.2.val<β) ∧
 ∃L:C(axisBox a δ,IncomingNativeFilledSeam x d n),
 (∀u:punctBox (a:=a) (R:=δ),L (incDiskBox u)=(F u).val) ∧
 (∀q:axisBox a δ,
  (incoming773LiftPoint x d n (L q)).val∈interior (incomingCapBall:Set E4) ∧
  Incoming863PhysicalChart x d n S hn (incoming773LiftPoint x d n (L q))) := by
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 intro ha b hb ht
 obtain ⟨r,hr,U,ou,E,H,paths,deck0,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,dist,rep,src,att,comp,uniq⟩:=
   D3.incoming p a ha b hb ht
 exact ⟨δ,hd,W,F,act,L,agree,fun q=>incoming863_same_L_chart x d n S hn hS L q⟩
#print axioms incoming863_canonical_D3_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
