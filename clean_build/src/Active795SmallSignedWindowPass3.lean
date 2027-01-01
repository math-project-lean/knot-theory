import Original770SmallBox
import Original786BoxBaseOpenV2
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
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapFilledChartEmbedding
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem original795_both_sides_smaller_signed_box
    (p : Completion.Surface d.disk) (a:axisPlane) (side:Bool)
    (ha:a.val∈(S.atlas.charts p).chart.chart.source)
    (k0:UnitS3 × capAttachmentTimeOpen x d)
    (at0:(S.atlas.charts p).chart.chart a.val=originalCollarAmbient x d S.completion side k0)
    (r:ℝ) (hr:0<r)
    (K:punctBox (a:=a) (R:=r)→UnitS3 × capAttachmentTimeOpen x d)
    (post:∀ q,originalCollarAmbient x d S.completion side (K q)=uniformizingMap S.completion n (S.atlas.charts p).chart (origPunctPos q))
    (Q:Set (UnitS3 × capAttachmentTimeOpen x d)) (oq:IsOpen Q) (kq:k0∈Q):
    ∃ δ:ℝ,0<δ ∧ ∃ hδ:δ≤r,∀ q:punctBox (a:=a) (R:=δ),K (signed770_shrink hδ q)∈Q:=by
  let C:=(S.atlas.charts p).chart
  obtain ⟨R,hR,k,H⟩:=actualOriginalSeamBox x d S.completion C side a ha ⟨k0,at0.symm⟩
  let q0:axisBox a R:=(⟨a,Metric.mem_ball_self hR⟩,⟨0,by simpa using hR⟩)
  have zpow:boxPower n q0=q0:=by
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change coverMap n (0:Model 2)=0
    apply norm_eq_zero.mp
    rw [coverMap_norm,norm_zero]
  have zeroPos:originalBoxPos q0=a.val:=by simp [q0,originalBoxPos,axisBoxJoin]
  have kzero:k (boxPower n q0)=k0:=by
    rw [zpow]
    apply (originalCollar_embedding x d S.completion side).injective
    rw [(H q0).2.1,zeroPos];exact at0
  have ck:Continuous (fun q:axisBox a R=>k (boxPower n q)):=k.continuous.comp (boxPower_continuous n)
  obtain ⟨ε,he,inside⟩:=Metric.mem_nhds_iff.mp (ck.continuousAt.preimage_mem_nhds (oq.mem_nhds (kzero ▸ kq)))
  let δ:=min (min R ε) r
  have hδ:δ≤r:=min_le_right _ _
  refine ⟨δ,lt_min (lt_min hR he) hr,hδ,?_⟩
  intro q
  have dR:δ≤R:=le_trans (min_le_left _ _) (min_le_left _ _)
  have de:δ≤ε:=le_trans (min_le_left _ _) (min_le_right _ _)
  let w:axisBox a R:=(⟨q.1.val,lt_of_lt_of_le q.1.property dR⟩,⟨q.2.val,lt_of_lt_of_le q.2.property.2 dR⟩)
  have dw:dist w q0<ε:=by
    change max (dist q.1.val a) (dist q.2.val 0)<ε
    rw [max_lt_iff,dist_zero_right];exact ⟨lt_of_lt_of_le q.1.property de,lt_of_lt_of_le q.2.property.2 de⟩
  have eq:K (signed770_shrink hδ q)=k (boxPower n w):=by
    apply (originalCollar_embedding x d S.completion side).injective
    rw [post,(H (boxPower n w)).2.1]
    exact congrArg C.chart (join_cov (q.1.val,q.2.val))
  rw [eq]
  exact inside dw
#print axioms original795_both_sides_smaller_signed_box
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
