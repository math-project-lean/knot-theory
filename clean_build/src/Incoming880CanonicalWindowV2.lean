import Incoming880ActualPairV2

noncomputable section
set_option autoImplicit false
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
open GC03 GC06

theorem incoming880_canonical_window_pair (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ) (β : ℝ)
    (D3 : GG03Data x d n S hn g β) (p : Completion.Surface d.disk) (a : axisPlane) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ _ha : a.val∈(S.atlas.charts p).chart.chart.source,
    ∀ b : UnitS3 × capAttachmentTimeOpen x d,
    (S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion false b →
    b.2.val<β →
    ∃ δ : ℝ, 0<δ ∧ ∃ L : C(axisBox a δ,IncomingNativeFilledSeam x d n),
    ∃ op : IsOpenEmbedding (fun q => incoming773LiftPoint x d n (L q)),
    ∃ H : axisBox a δ ≃ₜ range (fun q => incoming773LiftPoint x d n (L q)),
      (∀ q,(H q).val=incoming773LiftPoint x d n (L q)) ∧
      (∀ q,originalCollarAmbient x d S.completion false (L q).val.1=
        uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
      ∀ (q₀ : axisBox a δ) (es : Coord 4 ≃L[ℝ] Model 4) (et : Coord 4 ≃L[ℝ] E4),
        let s := fun q : axisBox a δ => es.symm (originalBoxPos q)
        let hs := es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
        let t := fun q => incoming773LiftPoint x d n (L q)
        let j := incoming872CoordinateChart (t q₀) et
        Coordinate880AtData q₀ s hs t op j H := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro ha b hb ht
  obtain ⟨r,hr,U,ou,E,H0,paths,deck0,δ,hd,le,W,ow,wu,F,ag,act,L,op,agree,post,inv,dd,dist,rep,src,att,comp,uniq⟩ :=
    D3.incoming p a ha b hb ht
  obtain ⟨_,H,hH,_⟩ := inv
  exact ⟨δ,hd,L,op,H,hH,post,fun q₀ es et => incoming880_given_same_H x d n L op H hH q₀ es et⟩
#print axioms incoming880_canonical_window_pair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
