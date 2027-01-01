import Original786SaturatedOpenSeam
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

theorem original786_capOrdinaryBall_isOpenMap : IsOpenMap (capOrdinaryBall x d) := by
  have emb : IsOpenEmbedding (fun v=>(capAttachmentCapPoint x d v).val) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp (capAttachmentCapPoint_isOpenEmbedding x d)
  intro A hA
  have eq : capOrdinaryBall x d '' A =
      Subtype.val ⁻¹' ((fun v=>(capAttachmentCapPoint x d v).val) '' A) := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v,hv,rfl⟩
    · rintro ⟨v,hv,eq⟩
      exact ⟨v,hv,Subtype.ext eq⟩
  rw [eq]
  exact (emb.isOpenMap A hA).preimage continuous_subtype_val

theorem outgoing786_parameter_range (p : Completion.Surface d.disk)
    {a : axisPlane} {ρ : ℝ} (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n))
    (post : ∀ q,originalCollarAmbient x d S.completion true (Z q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) :
    range (fun q=>(Z q).val.1) = originalCollarAmbient x d S.completion true ⁻¹'
      range (fun q : axisBox a ρ=>uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) := by
  ext v
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q,(post q).symm⟩
  · rintro ⟨q,hq⟩
    exact ⟨q,(originalCollar_embedding x d S.completion true).injective ((post q).trans hq)⟩

theorem outgoing786_fullcap_range_preimage (hn : 0<n)
    {a : axisPlane} {ρ : ℝ} (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n))
    (iter : ∀ (q : axisBox a ρ) (j : ℕ),(Z ((full779_positive n)^[j] q)).val.2=
      (capFilledPositiveDeck x d n)^[j] (Z q).val.2) :
    range (fun q=>(Z q).val.2)=capBranchedProjection x d n ⁻¹'
      (capOrdinaryBall x d '' range (fun q=>(Z q).val.1)) := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨_,⟨q,rfl⟩,(Subtype.ext (Z q).property).symm⟩
  · rintro ⟨_,⟨q,rfl⟩,hq⟩
    have ep : capBranchedProjection x d n z=capBranchedProjection x d n (Z q).val.2 :=
      hq.symm.trans (Subtype.ext (Z q).property).symm
    obtain ⟨j,hj⟩ := (originalFullCapProjection_fiber_iff_orbit x d n hn z (Z q).val.2).mp ep
    exact ⟨(full779_positive n)^[j.val] q,(iter q j.val).trans hj.symm⟩

theorem outgoing786_fullcap_open_range (hn : 0<n) (p : Completion.Surface d.disk)
    {a : axisPlane} {ρ : ℝ} (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n))
    (post : ∀ q,originalCollarAmbient x d S.completion true (Z q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (source : ∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart)
    (iter : ∀ (q : axisBox a ρ) (j : ℕ),(Z ((full779_positive n)^[j] q)).val.2=
      (capFilledPositiveDeck x d n)^[j] (Z q).val.2) :
    IsOpen (range (fun q=>(Z q).val.2)) := by
  have op : IsOpen (range (fun q=>(Z q).val.1)) := by
    rw [outgoing786_parameter_range x d n S p Z post]
    exact (original786_postedBox_open x d n S hn p source).preimage
      (originalCollar_embedding x d S.completion true).continuous
  rw [outgoing786_fullcap_range_preimage x d n hn Z iter]
  exact ((original786_capOrdinaryBall_isOpenMap x d) _ op).preimage (capBranchedProjection_continuous x d n)
#print axioms outgoing786_fullcap_open_range
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
