import Original829InverseData
import Incoming829SameWindowDeck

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




open SourceActualIncomingMetricDeck001

def Incoming829DeckData (_hn : 0<n) {a : axisPlane} {δ : ℝ}
    (L : C(axisBox a δ,IncomingNativeFilledSeam x d n)) : Prop :=
    (∀ q,(L (full779_positive n q)).val.1=(L q).val.1 ∧
      (L (full779_positive n q)).val.2=nativeNormalRotation (deckRoot n) (L q).val.2) ∧
    (∀ (q : axisBox a δ) (j : ℕ),incoming773LiftPoint x d n (L ((full779_positive n)^[j] q))=
      (incomingMetricDeck n 1)^[j] (incoming773LiftPoint x d n (L q))) ∧
    (∀ q : axisBox a δ,(full779_positive n)^[n] q=q) ∧
    (∀ q : axisBox a δ,full779_positive n ((full779_positive n)^[n-1] q)=q ∧
      (full779_positive n)^[n-1] (full779_positive n q)=q) ∧
    (∀ q : axisBox a δ,incoming773LiftPoint x d n (L ((full779_positive n)^[n-1] q))=
      incomingMetricDeck n (-1) (incoming773LiftPoint x d n (L q)))

theorem incoming829_same_window_inverse_attachment (hn : 0<n) (p : Completion.Surface d.disk)
    {a : axisPlane} {r δ β : ℝ} (hd : δ≤r)
    (U W : Set (IncomingNativeFilledSeam x d n)) (wu : W⊆U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) (F : punctBox (a:=a) (R:=δ) ≃ₜ W)
    (ag : ∀ q,(F q).val=(E (signed770_shrink hd q)).val)
    (act : ∀ q,(F q).val.val.1.2.val<β)
    (L : C(axisBox a δ,IncomingNativeFilledSeam x d n))
    (emb : IsOpenEmbedding L ∧ IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)))
    (agree : ∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val)
    (post : ∀ q,originalCollarAmbient x d S.completion false (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (axis : ∀ q,incoming773LiftPoint x d n (L q)∈incomingCapDivisor ↔ q.2.val=0)
    (deck : ∀ q,(E (origPositive n q)).val.val.1=(E q).val.val.1 ∧
      (E (origPositive n q)).val.val.2=nativeNormalRotation (deckRoot n) (E q).val.val.2) :
    Original829InverseData hd U W E F L (incoming773LiftPoint x d n) incomingCapDivisor ∧
    (∀ q,originalCollarAmbient x d S.completion false (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    (∀ q,incomingNativeBallMap n (incoming773LiftPoint x d n (L q))=incomingAttachmentCapPoint x d (L q).val.1) ∧
    (∀ q,leftInclusion (actualTwoCapOverlap x d S.completion) (.inr (incomingNativeBallMap n (incoming773LiftPoint x d n (L q))))=
      rightInclusion (actualTwoCapOverlap x d S.completion) (incomingAttachmentOriginalPoint x d S.completion (L q).val.1)) ∧
    (∀ w : W,∃ hz : w.val.val.2≠0,∃ below : w.val.val.1.2.val<β,
      leftInclusion (actualTwoCapOverlap x d S.completion) (.inr (incomingNativeBallMap n (incoming773LiftPoint x d n w.val)))=
      (retainedOriginalComplementInclusion x d S.completion β (incoming755_retainedPoint x d S.completion n β w.val hz below)).val) ∧
    Incoming829DeckData x d n hn L := by
  refine ⟨original829_inverse_data hd U W wu E F ag L (incoming773LiftPoint x d n)
      incomingCapDivisor emb.2 agree axis,post,fun q=>incoming773LiftPoint_projection x d n (L q),
      fun q=>incoming829_full_attachment_readback x d n S.completion (L q),?_,
      incoming829_same_restricted_full_deck x d n hn hd U W E F ag deck L emb.1 agree axis⟩
  intro w
  have eq : L (incDiskBox (F.symm w))=w.val :=
    (agree (F.symm w)).trans (congrArg Subtype.val (F.apply_symm_apply w))
  have hz : w.val.val.2≠0 := by
    intro zero
    have ar := (incoming815_lift_divisor_iff x d n (L (incDiskBox (F.symm w)))).symm.trans (axis (incDiskBox (F.symm w)))
    have h := ar.mp (eq.symm ▸ zero)
    exact (F.symm w).2.property.1 h
  have below : w.val.val.1.2.val<β := by
    have h := act (F.symm w)
    simpa only [F.apply_symm_apply] using h
  exact ⟨hz,below,incoming829_regular_retained_readback x d n S.completion β w.val hz below⟩
#print axioms incoming829_same_window_inverse_attachment
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
