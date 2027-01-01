import Incoming991NativeProjectionV2
import Coordinate991ProjectionV2
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry993
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809 KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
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
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
open KnotHolonomy.FullContracts20261013.ASDAdjoint KnotHolonomy.FullContracts20261013.ASDSectors
open Geometry.GP01
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open Geometry.GG06

open GG02.Reentry983
open SourceActualIncomingBallNative001
/-- The SAME actual incoming window intertwines its entire source-safe coordinate overlap
with the literal registered retained map and physical cap projection into the original X. -/
theorem incoming993_literal_projection (p:Completion.Surface d.disk) (a:axisPlane) (δ:ℝ)
    (L:C(axisBox a δ,IncomingNativeFilledSeam x d n))
    (emb:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)))
    (post:∀q,originalCollarAmbient x d S.completion false (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (q₀:axisBox a δ) (u:Coord 4):
    let es:=GG02.original891SourceFrame
    let et:=GG02.original891TargetFrame
    let src:=fun v:axisBox a δ=>es.symm (originalBoxPos v)
    let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
    let t:=fun v=>incoming773LiftPoint x d n (L v)
    let j:=incoming872CoordinateChart (t q₀) et
    let E:=coordinate880Partial q₀ src hs t emb j
    u∈E.source → es u∈uniformizingSource S.completion n (S.atlas.charts p).chart →
    ∃hu:es u∈GG06.Rescue809.retained949Domain x d n S p,
      GG06.Rescue809.retained949Map x d n S p ⟨es u,hu⟩=
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNativeBallMap n (j (E u))) :=by
  intro es et src hs t j E hu hsource
  obtain ⟨q,hq,hm⟩ := (coordinate880_source_iff q₀ src hs t emb j u).mp hu
  subst u
  have coord:es (src q)=originalBoxPos q:=es.apply_symm_apply _
  have eq:(incomingAttachmentOriginalPoint x d S.completion (L q).val.1).val=
      uniformizingMap S.completion n (S.atlas.charts p).chart (es (src q)) :=by
    rw [coord]
    exact post q
  have ret:uniformizingMap S.completion n (S.atlas.charts p).chart (es (src q))∈
      capAttachmentOriginalPiece x d S.completion :=by
    rw [←eq]
    exact (incomingAttachmentOriginalPoint x d S.completion (L q).val.1).property
  refine ⟨⟨hsource,ret⟩,?_⟩
  have fw:= (coordinate880_forward_readback q₀ src hs t emb j q hm).2.1
  rw [fw,j.right_inv hm]
  rw [Reentry991.incoming991_native_projection x d S.completion n (L q)]
  apply congrArg (rightInclusion (actualTwoCapOverlap x d S.completion))
  exact Subtype.ext eq.symm
#print axioms incoming993_literal_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry993
