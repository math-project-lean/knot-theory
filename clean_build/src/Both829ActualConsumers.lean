import Outgoing829SameWindow
import Incoming829SameWindowV2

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




theorem outgoing829_consume_822 (hn : 0<n) (p : Completion.Surface d.disk)
    (a : axisPlane) (r β : ℝ) (U : Set (ActualOutgoingFilledSeam x d n))
    (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (H : Outgoing822PostedWindow x d n S hn p a r β U E) :
    ∃ δ : ℝ,0<δ ∧ ∃ hd : δ≤r,∃ W : Set (ActualOutgoingFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃ F : punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀ q,(F q).val=(E (signed770_shrink hd q)).val) ∧
    (∀ q,(F q).val.val.1.2.val<β) ∧
    ∃ L : C(axisBox a δ,ActualOutgoingFilledSeam x d n),
    (∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
    Original829InverseData hd U W E F L (fun z : ActualOutgoingFilledSeam x d n=>z.val.2) (range (capBranchInclusion x d n)) ∧
    (∀ q,originalCollarAmbient x d S.completion true (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    (∀ q,leftInclusion (actualTwoCapOverlap x d S.completion) (.inl (outgoing829_physical_ordinary_projection x d n (L q)))=
      rightInclusion (actualTwoCapOverlap x d S.completion) (capAttachmentOriginalPoint x d S.completion (L q).val.1)) ∧
    (∀ w : W,∃ hz : w.val.val.2∉range (capBranchInclusion x d n),∃ below : w.val.val.1.2.val<β,
      leftInclusion (actualTwoCapOverlap x d S.completion) (.inl (outgoing829_physical_ordinary_projection x d n w.val))=
      (retainedOriginalComplementInclusion x d S.completion β (outgoing755_retainedPoint x d S.completion n β w.val hz below)).val) ∧
    Outgoing822DeckData x d n hn L := by
  obtain ⟨δ,hδ,hd,W,ow,wu,F,ag,act,L,ol,ok,agree,post,source,axis,ran,deck⟩ := H
  have result := outgoing829_same_window_inverse_attachment x d n S hn p hd U W wu E F ag act L ok agree post axis deck
  exact ⟨δ,hδ,hd,W,ow,wu,F,ag,act,L,agree,result.1,result.2.1,result.2.2.2⟩

theorem incoming829_consume_815 (hn : 0<n) (p : Completion.Surface d.disk)
    (a : axisPlane) (r β : ℝ) (U : Set (IncomingNativeFilledSeam x d n))
    (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (H : Incoming815PostedWindow x d n S p a r β U E)
    (deck : ∀ q,(E (origPositive n q)).val.val.1=(E q).val.val.1 ∧
      (E (origPositive n q)).val.val.2=nativeNormalRotation (deckRoot n) (E q).val.val.2) :
    ∃ δ : ℝ,0<δ ∧ ∃ hd : δ≤r,∃ W : Set (IncomingNativeFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃ F : punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀ q,(F q).val=(E (signed770_shrink hd q)).val) ∧
    (∀ q,(F q).val.val.1.2.val<β) ∧
    ∃ L : C(axisBox a δ,IncomingNativeFilledSeam x d n),
    (∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
    Original829InverseData hd U W E F L (incoming773LiftPoint x d n) incomingCapDivisor ∧
    (∀ q,originalCollarAmbient x d S.completion false (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    (∀ q,leftInclusion (actualTwoCapOverlap x d S.completion) (.inr (incomingNativeBallMap n (incoming773LiftPoint x d n (L q))))=
      rightInclusion (actualTwoCapOverlap x d S.completion) (incomingAttachmentOriginalPoint x d S.completion (L q).val.1)) ∧
    (∀ w : W,∃ hz : w.val.val.2≠0,∃ below : w.val.val.1.2.val<β,
      leftInclusion (actualTwoCapOverlap x d S.completion) (.inr (incomingNativeBallMap n (incoming773LiftPoint x d n w.val)))=
      (retainedOriginalComplementInclusion x d S.completion β (incoming755_retainedPoint x d S.completion n β w.val hz below)).val) ∧
    Incoming829DeckData x d n hn L := by
  obtain ⟨δ,hδ,hd,W,ow,wu,F,ag,act,L,ol,ok,agree,post,axis,ran⟩ := H
  have result := incoming829_same_window_inverse_attachment x d n S hn p hd U W wu E F ag act L ⟨ol,ok⟩ agree post axis deck
  exact ⟨δ,hδ,hd,W,ow,wu,F,ag,act,L,agree,result.1,result.2.1,result.2.2.2⟩
#print axioms outgoing829_consume_822
#print axioms incoming829_consume_815
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
