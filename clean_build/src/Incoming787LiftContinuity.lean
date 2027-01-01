import Incoming773RegularLift
import HistoricalActualPostingPointsV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceNativeComplexCover
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam



open SourceActualTwoCapComplement SourceActualIncomingNativeCapGauge001

open SourceActualIncomingAttachmentSmooth001
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem incoming787LiftPoint_continuous : Continuous (incoming773LiftPoint x d n) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : IncomingNativeFilledSeam x d n => incomingPlaneProjection (incomingAttachmentCapPoint x d z.val.1).val + incomingNormalEmbedding (normalComplexCLM z.val.2))
  exact (incomingPlaneProjection.continuous.comp (continuous_subtype_val.comp
    ((incomingAttachmentCapPoint_smooth x d).continuous.comp (continuous_fst.comp continuous_subtype_val)))).add
    (incomingNormalEmbedding.continuous.comp (normalComplexCLM.continuous.comp (continuous_snd.comp continuous_subtype_val)))

theorem incoming787RegularLift_continuousAt {T : Type*} [TopologicalSpace T]
    (z : T → IncomingNativeFilledSeam x d n) (hz : ∀ s,(z s).val.2≠0) (t : T)
    (ct : ContinuousAt z t) :
    ContinuousAt (fun s=>incoming773RegularLift x d n (z s) (hz s)) t :=
by
  apply tendsto_subtype_rng.mpr
  exact (incoming787LiftPoint_continuous x d n).continuousAt.comp ct
#print axioms incoming787LiftPoint_continuous
#print axioms incoming787RegularLift_continuousAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
