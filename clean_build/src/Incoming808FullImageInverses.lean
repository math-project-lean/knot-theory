import Incoming808FullOpenMap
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
attribute [local reducible] ActualOutgoingFilledSeam IncomingNativeFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

def Full808InversePair {a : axisPlane} {ρ : ℝ}
    (Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n)) : Prop :=
    (∃ H : axisBox a ρ ≃ₜ range Z,
      (∀ q,(H q).val=Z q) ∧ (∀ v,Z (H.symm v)=v.val) ∧ (∀ q,H.symm (H q)=q)) ∧
    (∃ H : axisBox a ρ ≃ₜ range (fun q=>incoming773LiftPoint x d n (Z q)),
      (∀ q,(H q).val=incoming773LiftPoint x d n (Z q)) ∧ (∀ v,incoming773LiftPoint x d n (Z (H.symm v))=v.val) ∧ (∀ q,H.symm (H q)=q))

theorem incoming808_full_image_inverses {a : axisPlane} {ρ : ℝ}
    (Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n))
    (emb : IsOpenEmbedding Z ∧ IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (Z q))) : Full808InversePair x d n Z := by
  constructor
  · let H := emb.1.isEmbedding.toHomeomorph
    exact ⟨H,fun _=>rfl,fun v=>congrArg Subtype.val (H.apply_symm_apply v),H.symm_apply_apply⟩
  · let H := emb.2.isEmbedding.toHomeomorph
    exact ⟨H,fun _=>rfl,fun v=>congrArg Subtype.val (H.apply_symm_apply v),H.symm_apply_apply⟩
#print axioms incoming808_full_image_inverses
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
