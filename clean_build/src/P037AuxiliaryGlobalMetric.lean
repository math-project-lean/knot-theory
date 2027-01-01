import P037AuxiliaryMetricDefinition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037AuxiliaryGlobalMetric
open P037GlobalMetric P037MetricGluing P037OriginalFlat P037ActualNative P037Postings
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG41Original Geometry.GG41Product Geometry.GG25Canonical
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037IncomingAuxiliary

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]

section Incoming
local notation "N" => ActualIncomingNativeCap x d
local notation "Tail" => P037IncomingShort.ShortTail B.gamma

theorem incoming_cap_readback (p : incomingCapBall) (v w : E4) :
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le;
    incomingTensor x d n hn S anchor B hS
      (P037IncomingGeometry.shortCapPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le p)
      (mfderiv (𝓡 4) (𝓡 4)
        (P037IncomingGeometry.shortCapPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le) p v)
      (mfderiv (𝓡 4) (𝓡 4)
        (P037IncomingGeometry.shortCapPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le) p w) =
      P037IncomingMetric.capMetric x d n hn S p v w := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  apply posting_metric_readback (𝓡 4) (incomingMatchedCharts x d S anchor hn B)
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingMetric.nativeMetric x d n hn S anchor B hS) (𝓡 4)
    (P037IncomingGeometry.shortCapPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingGeometry.shortCapPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingMetric.capMetric x d n hn S) P037IncomingGeometry.ballChart (.inl ())
  · intro q hq
    exact ⟨q,hq,rfl⟩
  · intro q hq
    change (P037IncomingGeometry.ballChart.toOpenPartialHomeomorph.lift_openEmbedding
      (capPoint_isOpenEmbedding x d)) (capPoint x d q) = _
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl
  · intro z a b
    rfl
  · exact mem_univ p

theorem incoming_tail_readback (p : Tail) (v w : EuclideanSpace ℝ (Fin 3) × ℝ) :
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le;
    incomingTensor x d n hn S anchor B hS
      (P037IncomingGeometry.shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le p)
      (mfderiv SphereTimeModel (𝓡 4)
        (P037IncomingGeometry.shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le) p v)
      (mfderiv SphereTimeModel (𝓡 4)
        (P037IncomingGeometry.shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le) p w) =
      P037IncomingMetric.tailMetric x d n hn S anchor B p v w := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  let i := (P037IncomingShort.tailChart_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le p).choose
  have hi : p ∈ (P037IncomingShort.tailChart x d B.gamma B.gamma_pos i).source :=
    (P037IncomingShort.tailChart_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le p).choose_spec
  apply posting_metric_readback (𝓡 4) (incomingMatchedCharts x d S anchor hn B)
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingMetric.nativeMetric x d n hn S anchor B hS) SphereTimeModel
    (P037IncomingGeometry.shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingGeometry.shortTailPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingMetric.tailMetric x d n hn S anchor B)
    (P037IncomingShort.tailChart x d B.gamma B.gamma_pos i) (.inr i)
  · intro q hq
    exact ⟨q,hq,rfl⟩
  · intro q hq
    change ((P037IncomingShort.tailChart x d B.gamma B.gamma_pos i).toOpenPartialHomeomorph.lift_openEmbedding
      (P037IncomingShort.shortTailPoint_isOpenEmbedding x d B.gamma B.gamma_lt_width.le))
        (P037IncomingShort.shortTailPoint x d B.gamma B.gamma_lt_width.le q) = _
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl
  · intro z a b
    rfl
  · exact hi
end Incoming

section Outgoing
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "U" => nativeAuxCapInterior x d n
local notation "Tail" => OutgoingBoundary x d n × gg40SignedTailTime B.gamma
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

theorem outgoing_cap_readback (p : U) (v w : E4) :
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B;
    outgoingTensor x d n hn S anchor B hS (outgoingCapPosting x d n hn S anchor B hS p)
      (mfderiv K (𝓡 4) (outgoingCapPosting x d n hn S anchor B hS) p v)
      (mfderiv K (𝓡 4) (outgoingCapPosting x d n hn S anchor B hS) p w) =
      P037OutgoingMetric.capMetric x d n hn S anchor B p v w := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  obtain ⟨i,hi⟩ := P037OutgoingAtlas.capChart_cover x d n hn p
  apply posting_metric_readback (𝓡 4) (outgoingMatchedCharts x d S hS anchor hn B)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
    (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS) K
    (outgoingCapPosting x d n hn S anchor B hS) (outgoingCapPosting_source x d n hn S anchor B hS)
    (P037OutgoingMetric.capMetric x d n hn S anchor B) (P037OutgoingAtlas.capChart x d n hn i) (.inl i)
  · intro q hq
    exact ⟨q,hq,rfl⟩
  · intro q hq
    change ((P037OutgoingAtlas.capChart x d n hn i).toOpenPartialHomeomorph.lift_openEmbedding
      (leftInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)))
        (leftInclusion (outgoingActualNativeOverlap x d n hn) q) = _
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl
  · intro z a b
    rfl
  · exact hi

theorem outgoing_tail_readback (p : Tail) (v w : Model) :
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B;
    outgoingTensor x d n hn S anchor B hS (outgoingTailPosting x d n hn S anchor B hS p)
      (mfderiv OutgoingNativeProductModel (𝓡 4) (outgoingTailPosting x d n hn S anchor B hS) p v)
      (mfderiv OutgoingNativeProductModel (𝓡 4) (outgoingTailPosting x d n hn S anchor B hS) p w) =
      P037OutgoingMetric.tailMetric x d n hn S anchor B p v w := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  obtain ⟨i,hi⟩ := P037OutgoingAtlas.tailChart_cover x d n hn S anchor B p
  apply posting_metric_readback (𝓡 4) (outgoingMatchedCharts x d S hS anchor hn B)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
    (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS) OutgoingNativeProductModel
    (outgoingTailPosting x d n hn S anchor B hS) (outgoingTailPosting_source x d n hn S anchor B hS)
    (P037OutgoingMetric.tailMetric x d n hn S anchor B) (P037OutgoingAtlas.tailChart x d n hn S anchor B i) (.inr i)
  · intro q hq
    exact ⟨q,hq,rfl⟩
  · intro q hq
    change ((P037OutgoingAtlas.tailChart x d n hn S anchor B i).toOpenPartialHomeomorph.lift_openEmbedding
      (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B))
        (actualGG40SignedTailPosting x d n hn S anchor B q) = _
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    rfl
  · intro z a b
    rfl
  · exact hi
end Outgoing

#print axioms incoming_cap_readback
#print axioms incoming_tail_readback
#print axioms outgoing_cap_readback
#print axioms outgoing_tail_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037AuxiliaryGlobalMetric
