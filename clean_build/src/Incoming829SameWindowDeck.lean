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





open SourceActualIncomingBallNative001 SourceOpenCollarGluing


open SourceActualIncomingMetricDeck001

theorem incoming829_same_restricted_full_deck (hn : 0<n)
    {a : axisPlane} {r δ : ℝ} (hd : δ≤r)
    (U W : Set (IncomingNativeFilledSeam x d n))
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) (F : punctBox (a:=a) (R:=δ) ≃ₜ W)
    (ag : ∀ q,(F q).val=(E (signed770_shrink hd q)).val)
    (deck : ∀ q,(E (origPositive n q)).val.val.1=(E q).val.val.1 ∧
      (E (origPositive n q)).val.val.2=nativeNormalRotation (deckRoot n) (E q).val.val.2)
    (L : C(axisBox a δ,IncomingNativeFilledSeam x d n)) (emb : IsOpenEmbedding L)
    (agree : ∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val)
    (axis : ∀ q,incoming773LiftPoint x d n (L q)∈incomingCapDivisor ↔ q.2.val=0) :
    (∀ q,(L (full779_positive n q)).val.1=(L q).val.1 ∧
      (L (full779_positive n q)).val.2=nativeNormalRotation (deckRoot n) (L q).val.2) ∧
    (∀ (q : axisBox a δ) (j : ℕ),incoming773LiftPoint x d n (L ((full779_positive n)^[j] q))=
      (incomingMetricDeck n 1)^[j] (incoming773LiftPoint x d n (L q))) ∧
    (∀ q : axisBox a δ,(full779_positive n)^[n] q=q) ∧
    (∀ q : axisBox a δ,full779_positive n ((full779_positive n)^[n-1] q)=q ∧
      (full779_positive n)^[n-1] (full779_positive n q)=q) ∧
    (∀ q : axisBox a δ,incoming773LiftPoint x d n (L ((full779_positive n)^[n-1] q))=
      incomingMetricDeck n (-1) (incoming773LiftPoint x d n (L q))) := by
  have df (q : punctBox (a:=a) (R:=δ)) :
      (F (origPositive n q)).val.val.1=(F q).val.val.1 ∧
      (F (origPositive n q)).val.val.2=nativeNormalRotation (deckRoot n) (F q).val.val.2 := by
    rw [ag,ag]
    exact deck (signed770_shrink hd q)
  have ar (q : axisBox a δ) : (L q).val.2=0 ↔ q.2.val=0 :=
    (incoming815_lift_divisor_iff x d n (L q)).symm.trans (axis q)
  have af (q : axisBox a δ) (hq : q.2.val≠0) : L q=(F (punct778_fromFull le_rfl q hq)).val :=
    agree (punct778_fromFull le_rfl q hq)
  have dd := incoming808_full_deck x d n le_rfl F L af ar df
  have ii := incoming808_full_upstream_iterate x d n L dd
  exact ⟨dd,ii,incoming808_full_inverse_deck x d n hn L emb.injective ii⟩
#print axioms incoming829_same_restricted_full_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
