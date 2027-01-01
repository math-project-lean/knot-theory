import Incoming844CompleteWindowV2
import Outgoing844CompleteWindowV2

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

open SourceActualIncomingGlobalMetric001
theorem incoming849_same_L_relative_deck (hn:0<n)
    {a:axisPlane} {δ:ℝ} (L:C(axisBox a δ,IncomingNativeFilledSeam x d n))
    (dd:Incoming829DeckData x d n hn L) :
    let B:=fun q=>incoming773LiftPoint x d n (L q)
    let R:=range B
    let D:=incomingMetricDeck n 1
    let Dinv:=incomingMetricDeck n (-1)
    let G:=incomingGlobalTensor x d S hn
    D '' R=R ∧ Dinv '' R=R ∧ (D^[n-1]) '' R=R ∧
    (∀q:axisBox a δ,(D^[n-1]) (B q)=Dinv (B q)) ∧
    (∀u v:incomingCapBall,ambientIntrinsic 𝓘(ℝ,E4) G R (D u) (D v)=ambientIntrinsic 𝓘(ℝ,E4) G R u v) ∧
    (∀u v:incomingCapBall,ambientIntrinsic 𝓘(ℝ,E4) G R (Dinv u) (Dinv v)=ambientIntrinsic 𝓘(ℝ,E4) G R u v) ∧
    (∀q q':axisBox a δ,ambientIntrinsic 𝓘(ℝ,E4) G R ((D^[n-1]) (B q)) ((D^[n-1]) (B q'))=
      ambientIntrinsic 𝓘(ℝ,E4) G R (B q) (B q')) := by
  intro B R D Dinv G
  have forward (q:axisBox a δ) : B (full779_positive n q)=D (B q) := by
    simpa only [Function.iterate_one] using dd.2.1 q 1
  have inverse (q:axisBox a δ) : B ((full779_positive n)^[n-1] q)=Dinv (B q) := dd.2.2.2.2 q
  have period (q:axisBox a δ) : full779_positive n ((full779_positive n)^[n-1] q)=q ∧
      (full779_positive n)^[n-1] (full779_positive n q)=q := dd.2.2.2.1 q
  have im : D '' R=R := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
      exact ⟨full779_positive n q,forward q⟩
    · rintro _ ⟨q,rfl⟩
      refine ⟨B ((full779_positive n)^[n-1] q),⟨_,rfl⟩,?_⟩
      rw [←forward,(period q).1]
  have iminv : Dinv '' R=R := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨q,rfl⟩,rfl⟩
      exact ⟨(full779_positive n)^[n-1] q,inverse q⟩
    · rintro _ ⟨q,rfl⟩
      refine ⟨B (full779_positive n q),⟨_,rfl⟩,?_⟩
      rw [←inverse,(period q).2]
  have same (q:axisBox a δ) : (D^[n-1]) (B q)=Dinv (B q) :=
    (dd.2.1 q (n-1)).symm.trans (inverse q)
  have imiter : (D^[n-1]) '' R=R := by
    have h : (D^[n-1]) '' R=Dinv '' R := by
      apply Set.image_congr
      rintro _ ⟨q,rfl⟩
      exact same q
    exact h.trans iminv
  have iso (u v:incomingCapBall) : ambientIntrinsic 𝓘(ℝ,E4) G R (D u) (D v)=ambientIntrinsic 𝓘(ℝ,E4) G R u v := by
    have h:=actualIncomingDeck_intrinsic_image x d S hn 1 R u v
    change ambientIntrinsic 𝓘(ℝ,E4) G (D '' R) (D u) (D v)=ambientIntrinsic 𝓘(ℝ,E4) G R u v at h
    rw [im] at h
    exact h
  have isoinv (u v:incomingCapBall) : ambientIntrinsic 𝓘(ℝ,E4) G R (Dinv u) (Dinv v)=ambientIntrinsic 𝓘(ℝ,E4) G R u v := by
    have h:=actualIncomingDeck_intrinsic_image x d S hn (-1) R u v
    change ambientIntrinsic 𝓘(ℝ,E4) G (Dinv '' R) (Dinv u) (Dinv v)=ambientIntrinsic 𝓘(ℝ,E4) G R u v at h
    rw [iminv] at h
    exact h
  refine ⟨im,iminv,imiter,same,iso,isoinv,?_⟩
  intro q q'
  rw [same q,same q']
  exact isoinv _ _
#print axioms incoming849_same_L_relative_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
