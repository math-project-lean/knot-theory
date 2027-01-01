import Outgoing822FullDeckReadbackV2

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


def Outgoing822DeckData (hn : 0<n) {a : axisPlane} {δ : ℝ}
    (L : C(axisBox a δ,ActualOutgoingFilledSeam x d n)) : Prop :=
    (∀ (q : axisBox a δ) (j : ℕ),(L ((full779_positive n)^[j] q)).val.2=
      (capFilledPositiveDeck x d n)^[j] (L q).val.2) ∧
    (∀ (q : axisBox a δ) (j : ℕ),(L ((full779_positive n)^[j] q)).val.1=(L q).val.1) ∧
    (∀ q : axisBox a δ,(full779_positive n)^[n] q=q) ∧
    (∀ q : axisBox a δ,full779_positive n ((full779_positive n)^[n-1] q)=q ∧
      (full779_positive n)^[n-1] (full779_positive n q)=q) ∧
    (∀ q : axisBox a δ,(L ((full779_positive n)^[n-1] q)).val.2=
      (actualFullCapPositiveDeckHomeomorph x d n hn).symm (L q).val.2)

def Outgoing822PostedWindow (hn : 0<n) (p : Completion.Surface d.disk) (a : axisPlane) (r β : ℝ)
    (U : Set (ActualOutgoingFilledSeam x d n)) (E : punctBox (a:=a) (R:=r) ≃ₜ U) : Prop :=
  ∃ δ : ℝ,0<δ ∧ ∃ hδ : δ≤r,∃ W : Set (ActualOutgoingFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃ F : punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀ q,(F q).val=(E (signed770_shrink hδ q)).val) ∧
    (∀ q,(F q).val.val.1.2.val<β) ∧
    ∃ L : C(axisBox a δ,ActualOutgoingFilledSeam x d n),
    IsOpenEmbedding L ∧ IsOpenEmbedding (fun q=>(L q).val.2) ∧
    (∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
    (∀ q,originalCollarAmbient x d S.completion true (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    (∀ q : axisBox a δ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
    (∀ q, (L q).val.2∈(range (capBranchInclusion x d n)) ↔ q.2.val=0) ∧
    range (fun q=>(F q).val.val.2)=
      range (fun q=>(L q).val.2) \ (range (capBranchInclusion x d n)) ∧
    Outgoing822DeckData x d n hn L

theorem outgoing822_posted_implies_matched (hn : 0<n) (p : Completion.Surface d.disk) (a : axisPlane) (r β : ℝ)
    (U : Set (ActualOutgoingFilledSeam x d n)) (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (H : Outgoing822PostedWindow x d n S hn p a r β U E) :
    Matched813Window a r U E (fun z=>z.val.1.2.val) β (fun z : ActualOutgoingFilledSeam x d n=>z.val.2) (range (capBranchInclusion x d n)) := by
  obtain ⟨δ,hδ,hd,W,ow,wu,F,ag,act,L,ol,ok,agree,post,source,axis,ran,dd⟩ := H
  let B : C(axisBox a δ,CapFilledCarrier x d n) := ⟨fun q=>(L q).val.2,ok.continuous⟩
  exact ⟨δ,hδ,hd,W,ow,wu,F,ag,act,B,ok,fun q=>congrArg (fun z : ActualOutgoingFilledSeam x d n=>z.val.2) (agree q),axis,ran⟩

theorem outgoing822_same_Z_posted_window (hn : 0<n) (p : Completion.Surface d.disk)
    {a : axisPlane} {r ρ s β : ℝ} (hρ : ρ≤r) (hpρ : 0<ρ) (hs : s≤r) (hps : 0<s)
    {U : Set (ActualOutgoingFilledSeam x d n)} (hU : IsOpen U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (inside : ∀ q : punctBox (a:=a) (R:=s),(E (signed770_shrink hs q)).val.val.1.2.val<β)
    (Z : C(axisBox a ρ,ActualOutgoingFilledSeam x d n))
    (emb : IsOpenEmbedding Z ∧ IsOpenEmbedding (fun q=>(Z q).val.2))
    (agree : ∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val)
    (post : ∀ q,originalCollarAmbient x d S.completion true (Z q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (source : ∀ q : axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart)
    (axis : ∀ q,(Z q).val.2∈range (capBranchInclusion x d n) ↔ q.2.val=0)
    (iter : ∀ (q : axisBox a ρ) (j : ℕ),(Z ((full779_positive n)^[j] q)).val.2=
      (capFilledPositiveDeck x d n)^[j] (Z q).val.2) :
    Outgoing822PostedWindow x d n S hn p a r β U E := by
  let δ := min ρ s
  have hδρ : δ≤ρ := min_le_left _ _
  have hδs : δ≤s := min_le_right _ _
  have hδr : δ≤r := hδρ.trans hρ
  obtain ⟨W,ow,wu,F,ag,_⟩ := original813_literal_signed_restriction hδr U hU E
  let L : C(axisBox a δ,ActualOutgoingFilledSeam x d n) :=
    ⟨fun q=>Z (full778_shrink hδρ q),Z.continuous.comp (full778_shrink_continuous hδρ)⟩
  refine ⟨δ,lt_min hpρ hps,hδr,W,ow,wu,F,ag,?_,L,
    emb.1.comp (original813_full_shrink_open hδρ),emb.2.comp (original813_full_shrink_open hδρ),?_,?_,?_,?_,?_,?_⟩
  · intro q
    rw [ag q]
    exact inside (signed770_shrink hδs q)
  · intro q
    rw [ag q]
    exact agree (full778_shrink hδρ (incDiskBox q)) q.2.property.1
  · intro q
    exact post (full778_shrink hδρ q)
  · intro q
    exact source (full778_shrink hδρ q)
  · intro q
    exact axis (full778_shrink hδρ q)
  · have eq : (fun q=>(F q).val.val.2)=
        fun q=>(E (signed770_shrink hδr q)).val.val.2 := funext (fun q=>congrArg (fun z : ActualOutgoingFilledSeam x d n=>z.val.2) (ag q))
    rw [eq]
    exact original813_exact_filled_minus_divisor hρ hδρ (fun q=>(E q).val.val.2)
      (fun q=>(Z q).val.2) (range (capBranchInclusion x d n))
      (fun q h=>congrArg (fun z : ActualOutgoingFilledSeam x d n=>z.val.2) (agree q h))
      axis
  · have ii (q : axisBox a δ) (j : ℕ) : (L ((full779_positive n)^[j] q)).val.2=
        (capFilledPositiveDeck x d n)^[j] (L q).val.2 := by
      change (Z (full778_shrink hδρ ((full779_positive n)^[j] q))).val.2=_
      rw [box792_local_inclusion_iterate (full778_shrink hδρ) (fun _=>⟨rfl,rfl⟩)]
      exact iter _ j
    exact ⟨ii,outgoing822_full_iterate_parameter x d n L ii,
      outgoing822_full_inverse_deck x d n hn L (emb.1.comp (original813_full_shrink_open hδρ)).injective ii⟩

#print axioms outgoing822_same_Z_posted_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
