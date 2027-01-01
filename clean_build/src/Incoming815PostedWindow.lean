import Incoming815MatchedWindowV2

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


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001


def Incoming815PostedWindow (p : Completion.Surface d.disk) (a : axisPlane) (r β : ℝ)
    (U : Set (IncomingNativeFilledSeam x d n)) (E : punctBox (a:=a) (R:=r) ≃ₜ U) : Prop :=
  ∃ δ : ℝ,0<δ ∧ ∃ hδ : δ≤r,∃ W : Set (IncomingNativeFilledSeam x d n),IsOpen W ∧ W⊆U ∧
    ∃ F : punctBox (a:=a) (R:=δ) ≃ₜ W,
    (∀ q,(F q).val=(E (signed770_shrink hδ q)).val) ∧
    (∀ q,(F q).val.val.1.2.val<β) ∧
    ∃ L : C(axisBox a δ,IncomingNativeFilledSeam x d n),
    IsOpenEmbedding L ∧ IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (L q)) ∧
    (∀ q : punctBox (a:=a) (R:=δ),L (incDiskBox q)=(F q).val) ∧
    (∀ q,originalCollarAmbient x d S.completion false (L q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q)) ∧
    (∀ q, incoming773LiftPoint x d n (L q)∈incomingCapDivisor ↔ q.2.val=0) ∧
    range (fun q=>incoming773LiftPoint x d n (F q).val)=
      range (fun q=>incoming773LiftPoint x d n (L q)) \ incomingCapDivisor

theorem incoming815_posted_implies_matched (p : Completion.Surface d.disk) (a : axisPlane) (r β : ℝ)
    (U : Set (IncomingNativeFilledSeam x d n)) (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (H : Incoming815PostedWindow x d n S p a r β U E) :
    Matched813Window a r U E (fun z=>z.val.1.2.val) β (incoming773LiftPoint x d n) incomingCapDivisor := by
  obtain ⟨δ,hδ,hd,W,ow,wu,F,ag,act,L,ol,ok,agree,post,axis,ran⟩ := H
  let B : C(axisBox a δ,incomingCapBall) := ⟨fun q=>incoming773LiftPoint x d n (L q),ok.continuous⟩
  exact ⟨δ,hδ,hd,W,ow,wu,F,ag,act,B,ok,fun q=>congrArg (incoming773LiftPoint x d n) (agree q),axis,ran⟩

theorem incoming815_same_Z_posted_window (p : Completion.Surface d.disk)
    {a : axisPlane} {r ρ s β : ℝ} (hρ : ρ≤r) (hpρ : 0<ρ) (hs : s≤r) (hps : 0<s)
    {U : Set (IncomingNativeFilledSeam x d n)} (hU : IsOpen U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (inside : ∀ q : punctBox (a:=a) (R:=s),(E (signed770_shrink hs q)).val.val.1.2.val<β)
    (Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n))
    (emb : IsOpenEmbedding Z ∧ IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (Z q)))
    (agree : ∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val)
    (post : ∀ q,originalCollarAmbient x d S.completion false (Z q).val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (originalBoxPos q))
    (axis : ∀ q,(Z q).val.2=0 ↔ q.2.val=0) :
    Incoming815PostedWindow x d n S p a r β U E := by
  let δ := min ρ s
  have hδρ : δ≤ρ := min_le_left _ _
  have hδs : δ≤s := min_le_right _ _
  have hδr : δ≤r := hδρ.trans hρ
  obtain ⟨W,ow,wu,F,ag,_⟩ := original813_literal_signed_restriction hδr U hU E
  let L : C(axisBox a δ,IncomingNativeFilledSeam x d n) :=
    ⟨fun q=>Z (full778_shrink hδρ q),Z.continuous.comp (full778_shrink_continuous hδρ)⟩
  refine ⟨δ,lt_min hpρ hps,hδr,W,ow,wu,F,ag,?_,L,
    emb.1.comp (original813_full_shrink_open hδρ),emb.2.comp (original813_full_shrink_open hδρ),?_,?_,?_,?_⟩
  · intro q
    rw [ag q]
    exact inside (signed770_shrink hδs q)
  · intro q
    rw [ag q]
    exact agree (full778_shrink hδρ (incDiskBox q)) q.2.property.1
  · intro q
    exact post (full778_shrink hδρ q)
  · intro q
    exact (incoming815_lift_divisor_iff x d n (L q)).trans (axis (full778_shrink hδρ q))
  · have eq : (fun q=>incoming773LiftPoint x d n (F q).val)=
        fun q=>incoming773LiftPoint x d n (E (signed770_shrink hδr q)).val := funext (fun q=>congrArg (incoming773LiftPoint x d n) (ag q))
    rw [eq]
    exact original813_exact_filled_minus_divisor hρ hδρ (fun q=>incoming773LiftPoint x d n (E q).val)
      (fun q=>incoming773LiftPoint x d n (Z q)) incomingCapDivisor
      (fun q h=>congrArg (incoming773LiftPoint x d n) (agree q h))
      (fun q=>(incoming815_lift_divisor_iff x d n (Z q)).trans (axis q))
#print axioms incoming815_same_Z_posted_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
