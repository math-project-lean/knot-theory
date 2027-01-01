import Original779ActualJoint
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
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem original786_boxPower_surjective (hn : 0<n) {a : axisPlane} {ρ : ℝ} :
    Surjective (boxPower n (a:=a) (R:=ρ)) := by
  intro q
  obtain ⟨v,hv⟩ := positiveNativeUniformizing_onto n hn (normalInclusion q.2.val)
  have en : coverMap n (normalProjection v)=q.2.val := by
    have e := congrArg normalProjection hv
    simpa only [normalProjection_normalUniformizingCoordinates,original_normalProjection_inclusion] using e
  have bd : ‖normalProjection v‖<ρ := by rw [←coverMap_norm n (normalProjection v),en]; exact q.2.property
  refine ⟨(q.1,⟨normalProjection v,bd⟩),?_⟩
  exact Prod.ext rfl (Subtype.ext en)

theorem original786_fullBox_openEmbedding (a : axisPlane) (ρ : ℝ) :
    IsOpenEmbedding (originalBoxPos (a:=a) (R:=ρ)) := by
  have h1 : IsOpenEmbedding (fun q : Metric.ball a ρ=>q.val) := Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  have h2 : IsOpenEmbedding (fun q : fullDisk ρ=>q.val) :=
    (isOpen_lt continuous_norm continuous_const).isOpenEmbedding_subtypeVal
  exact GG06.originalSplitE4.toHomeomorph.isOpenEmbedding.comp (h1.prodMap h2)

theorem original786_postedBox_open (hn : 0<n) (p : Completion.Surface d.disk)
    {a : axisPlane} {ρ : ℝ}
    (source : ∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart) :
    IsOpen (range (fun q : axisBox a ρ=>uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))) := by
  let C := (S.atlas.charts p).chart
  have pow (q : axisBox a ρ) : uniformizingMap S.completion n C (originalBoxPos q)=C.chart (originalBoxPos (boxPower n q)) :=
    congrArg C.chart (join_cov (q.1.val,q.2.val))
  have sub : range (originalBoxPos (a:=a) (R:=ρ)) ⊆ C.chart.source := by
    rintro _ ⟨q,rfl⟩
    obtain ⟨w,hw⟩ := original786_boxPower_surjective n hn q
    have hs := source w
    change normalUniformizingCoordinates n (axisBoxJoin (w.1.val,w.2.val))∈C.chart.source at hs
    rw [join_cov] at hs
    change originalBoxPos (boxPower n w)∈C.chart.source at hs
    rwa [hw] at hs
  have eq : range (fun q : axisBox a ρ=>uniformizingMap S.completion n C (originalBoxPos q))=
      C.chart '' range (originalBoxPos (a:=a) (R:=ρ)) := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨_,⟨boxPower n q,rfl⟩,(pow q).symm⟩
    · rintro ⟨_,⟨q,rfl⟩,rfl⟩
      obtain ⟨w,hw⟩ := original786_boxPower_surjective n hn q
      exact ⟨w,(pow w).trans (congrArg (fun v=>C.chart (originalBoxPos v)) hw)⟩
  rw [eq]
  exact C.chart.isOpen_image_of_subset_source (original786_fullBox_openEmbedding a ρ).isOpen_range sub
#print axioms original786_postedBox_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
