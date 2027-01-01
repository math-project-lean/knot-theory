import Actual829FullAttachmentV2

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
attribute [local reducible] ActualOutgoingFilledSeam ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001





open SourceActualIncomingBallNative001 SourceOpenCollarGluing SourceActualIncomingAttachment001


def Original829InverseData {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {a : axisPlane} {r δ : ℝ} (hd : δ≤r) (U W : Set M)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) (F : punctBox (a:=a) (R:=δ) ≃ₜ W)
    (L : axisBox a δ → M) (K : M → N) (div : Set N) : Prop :=
    (∀ w : W,∃ v : U,v.val=w.val ∧ E.symm v=signed770_shrink hd (F.symm w)) ∧
    ∃ H : axisBox a δ ≃ₜ range (K ∘ L),
      (∀ q,(H q).val=K (L q)) ∧ (∀ b,K (L (H.symm b))=b.val) ∧
      (∀ q,H.symm (H q)=q) ∧
      (∀ (w : W) (b : range (K ∘ L)),b.val=K w.val → H.symm b=incDiskBox (F.symm w)) ∧
      (∀ b : range (K ∘ L),(H.symm b).2.val=0 ↔ b.val∈div)

theorem original829_inverse_data {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {a : axisPlane} {r δ : ℝ} (hd : δ≤r) (U W : Set M) (wu : W⊆U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) (F : punctBox (a:=a) (R:=δ) ≃ₜ W)
    (ag : ∀ q,(F q).val=(E (signed770_shrink hd q)).val)
    (L : axisBox a δ → M) (K : M → N) (div : Set N) (emb : IsOpenEmbedding (K ∘ L))
    (agree : ∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val)
    (axis : ∀ q,K (L q)∈div ↔ q.2.val=0) : Original829InverseData hd U W E F L K div := by
  refine ⟨?_,original829_full_inverse_regular_axis W F L K div emb agree axis⟩
  intro w
  exact ⟨⟨w.val,wu w.property⟩,rfl,original829_restricted_inverse hd U W wu E F ag w⟩
#print axioms original829_inverse_data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
