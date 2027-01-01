import KnotHolonomy.ContractRevision20261109.SourceActualBallSmoothInclusion
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OutgoingOrdinaryBallReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG05SignedActualBaseGerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06LiteralRegularNormalInverses
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)

set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)


open GG25Canonical MeasureTheory

open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap
local notation "chart(" p ")" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001


open GP01 KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.Development.ImmersedCobordism Completion

open GG06

open SourceActualBallSmoothInclusion SourceActualBallSmoothAtlas SourceCapCoverChartReadback SourceCapFilledChartedSpace SourceActualCapCyclicCover
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open Manifold
local notation "Ih" => modelWithCornersEuclideanHalfSpace 4
#check actualBall_contMDiffAt_iff_ambient
#check capCoverBaseChart_maximal
#check capFilledCoverChart_projection_source
#check contMDiffOn_of_mem_maximalAtlas
#check contMDiff_model
#check actualBallIsManifold
def outgoingSeamToFull (w : ActualOutgoingFilledSeam x d n) : outgoingFullPiece x d n :=
  ⟨w.val.2, by change (capBranchedProjection x d n w.val.2).val ∈ (capAttachmentBall x d : Set E4)
               rw [w.property]; exact (capAttachmentCapPoint x d w.val.1).property⟩
theorem outgoingSeamToFull_cont : Continuous (outgoingSeamToFull x d (n:=n)) :=
  (continuous_snd.comp continuous_subtype_val).subtype_mk _
theorem outgoingSeamToFull_proj (w : ActualOutgoingFilledSeam x d n) :
    capBranchedProjection x d n (outgoingSeamToFull x d w).val=capOrdinaryBall x d w.val.1 :=
  Subtype.ext w.property
#print axioms outgoingSeamToFull_proj
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
