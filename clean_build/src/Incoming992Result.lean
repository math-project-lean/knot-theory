import Incoming992SafePartialV2
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry992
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

open GG02.Reentry983 GG02.Reentry990
/-- Conditional on the supplied original933 window, SAME physical incoming L and SAME E
admit normalized raw-positive neighborhoods throughout the supplied smaller source box. -/
def incoming992SafePartial (_hn:0<n) (_β:ℝ) (p:Completion.Surface d.disk) (a:axisPlane)
    : Prop :=
    letI:=S.completion.ambientCharts
    letI:=S.completion.ambientManifold
    ∃δ:ℝ,0<δ ∧ ∃L:C(axisBox a δ,IncomingNativeFilledSeam x d n),
    ∃emb:IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)),
    (∀q,originalCollarAmbient x d S.completion false (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    ∃ρ:ℝ,0<ρ ∧ ∃hρ:ρ≤δ,
    (∀q:axisBox a ρ,originalBoxPos (full778_shrink hρ q)∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
    ∀q:axisBox a ρ,
      let q₀:=full778_shrink hρ q
      let es:=GG02.original891SourceFrame
      let et:=GG02.original891TargetFrame
      let src:=fun v:axisBox a δ=>es.symm (originalBoxPos v)
      let hs:=es.symm.toHomeomorph.isOpenEmbedding.comp (original786_fullBox_openEmbedding a δ)
      let t:=fun v=>incoming773LiftPoint x d n (L v)
      let j:=incoming872CoordinateChart (t q₀) et
      let E:=coordinate880Partial q₀ src hs t emb j
      let c:=src q₀
      let ws:=normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart
        (normalUniformizingCoordinates n (es c))
      ∃(V:Set (Coord 4)) (oV:IsOpen V),c∈V ∧ V⊆E.source ∧
        (∀v∈V,es v∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
        let Q:=coordinate990Partial E ws 1 V oV
        axis953Frame ws c∈Q.source ∧ Q (axis953Frame ws c)=axis953Frame 1 (E c) ∧
        ContDiffOn ℝ ∞ Q Q.source ∧ ContDiffOn ℝ ∞ Q.symm Q.target ∧
        (∀u∈Q.source,0<(fderiv ℝ Q u).det) ∧ (∀v∈Q.target,0<(fderiv ℝ Q.symm v).det)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry992
