import Outgoing993LiteralProjectionV2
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

open Geometry.GG02.Native911
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02 (coordinate880Partial)

open GG02.Reentry983
open GG02.Reentry990
theorem outgoing993_normalized_projection (hn:0<n) (p:Completion.Surface d.disk) (a:axisPlane) (δ:ℝ)
    (L:C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb:IsOpenEmbedding (fun q=>(L q).val.2))
    (post:∀q,originalCollarAmbient x d S.completion true (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (q₀:axisBox a δ) (ws wt:ℝ) (V:Set (Coord 4)) (oV:IsOpen V):
    letI:=capFilledChartedSpace x d n hn
    letI:=capFilledIsManifold x d n hn
    let es:=GG02.original891SourceFrame
    let et:=GG02.original891TargetFrame
    let E:=outgoing884Pair x d n hn a δ L emb q₀ es et
    let j:=outgoing877CoordinateChart x d n hn (outgoing865SameInteriorLift x d n hn L q₀) et
    let Q:=coordinate990Partial E ws wt V oV
    (∀u∈V,es u∈uniformizingSource S.completion n (S.atlas.charts p).chart) →
    ∀v∈Q.source,
    ∃hu:es ((axis953Frame ws).symm v)∈GG06.Rescue809.retained949Domain x d n S p,
    ∃c:capAttachmentBall x d,
      (capBranchedProjection x d n (j ((axis953Frame wt).symm (Q v)))).val=c.val ∧
      GG06.Rescue809.retained949Map x d n S p ⟨es ((axis953Frame ws).symm v),hu⟩=
        Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c :=by
  intro es et E j Q safe v hv
  obtain ⟨u,rfl⟩ := (axis953Frame ws).surjective v
  have hu := (coordinate990_source E ws wt V oV u).mp hv
  have raw:=outgoing993_literal_projection x d n S hn p a δ L emb post q₀ u hu.2 (safe u hu.1)
  simpa only [Q,coordinate990_apply,ContinuousLinearEquiv.symm_apply_apply] using raw
#print axioms outgoing993_normalized_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry993
