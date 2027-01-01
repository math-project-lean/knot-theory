import Original829InverseData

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



theorem outgoing829_same_window_inverse_attachment (hn : 0<n) (p : Completion.Surface d.disk)
    {a : axisPlane} {r δ β : ℝ} (hd : δ≤r)
    (U W : Set (ActualOutgoingFilledSeam x d n)) (wu : W⊆U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) (F : punctBox (a:=a) (R:=δ) ≃ₜ W)
    (ag : ∀ q,(F q).val=(E (signed770_shrink hd q)).val)
    (act : ∀ q,(F q).val.val.1.2.val<β)
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding (fun q=>(L q).val.2))
    (agree : ∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val)
    (post : ∀ q,originalCollarAmbient x d S.completion true (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (axis : ∀ q,(L q).val.2∈range (capBranchInclusion x d n) ↔ q.2.val=0)
    (deck : Outgoing822DeckData x d n hn L) :
    Original829InverseData hd U W E F L (fun z : ActualOutgoingFilledSeam x d n=>z.val.2) (range (capBranchInclusion x d n)) ∧
    (∀ q,originalCollarAmbient x d S.completion true (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    (∀ q,(capBranchedProjection x d n (L q).val.2).val=(capAttachmentCapPoint x d (L q).val.1).val) ∧
    (∀ q,leftInclusion (actualTwoCapOverlap x d S.completion) (.inl (outgoing829_physical_ordinary_projection x d n (L q)))=
      rightInclusion (actualTwoCapOverlap x d S.completion) (capAttachmentOriginalPoint x d S.completion (L q).val.1)) ∧
    (∀ w : W,∃ hz : w.val.val.2∉range (capBranchInclusion x d n),∃ below : w.val.val.1.2.val<β,
      leftInclusion (actualTwoCapOverlap x d S.completion) (.inl (outgoing829_physical_ordinary_projection x d n w.val))=
      (retainedOriginalComplementInclusion x d S.completion β (outgoing755_retainedPoint x d S.completion n β w.val hz below)).val) ∧
    Outgoing822DeckData x d n hn L := by
  refine ⟨original829_inverse_data hd U W wu E F ag L (fun z : ActualOutgoingFilledSeam x d n=>z.val.2)
      (range (capBranchInclusion x d n)) emb agree axis,post,fun q=>(L q).property,
      fun q=>outgoing829_full_attachment_readback x d n S.completion (L q),?_,deck⟩
  intro w
  have eq : L (incDiskBox (F.symm w))=w.val :=
    (agree (F.symm w)).trans (congrArg Subtype.val (F.apply_symm_apply w))
  have hz : w.val.val.2∉range (capBranchInclusion x d n) := by
    intro bad
    have h := (axis (incDiskBox (F.symm w))).mp (eq.symm ▸ bad)
    exact (F.symm w).2.property.1 h
  have below : w.val.val.1.2.val<β := by
    have h := act (F.symm w)
    simpa only [F.apply_symm_apply] using h
  exact ⟨hz,below,outgoing829_regular_retained_readback x d n S.completion β w.val hz below⟩
#print axioms outgoing829_same_window_inverse_attachment
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
