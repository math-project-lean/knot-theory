import Incoming773NativeDeck
import Incoming773NativeSaturation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) 
open GG17
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
variable (n : ℕ) (hn : 0<n)
open SourceActualSeifertCap SourceActualCapCyclicCover
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceNativeDiskPositiveLift SourceActualCapPositiveDeck SourceActualCapCyclicFibers
open SourceCapPointMeridianCharacter SourceCapBranchedTopology
universe u
open ASDNormalConventions
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
local notation "G" => S.completion
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam punctBox axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open SourceCapFullDiskTransition SourceActualCapNativeCoverTransition




open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingUnknotCollar001
include hn hS hPositive in
theorem incoming773_actual_physical_window (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d G false)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
      ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      (∀ q,(E q).val.val.2≠0 ∧ origPunctPos q∈OffAxisSource n C ∧
        originalCollarAmbient x d G false (E q).val.val.1=uniformizingMap G n C (origPunctPos q)) ∧
      (∀ k q,incoming773LiftPoint x d n (E ((origPositive n)^[k] q)).val=
        (incomingMetricDeck n 1)^[k] (incoming773LiftPoint x d n (E q).val)) ∧
      ∀ β : ℝ,
        let W : Set incomingCapBall :=
          (fun q => incoming773LiftPoint x d n (E q).val) '' {q | (E q).val.val.1.2.val < β}
        incomingNativeBallMap n ⁻¹' (incomingNativeBallMap n '' W)=W := by
  obtain ⟨r,hr,U,hU,E,H,iter,fibre,sat⟩ := incoming767_actual_active_window_saturated x d n hn S hS hPositive p a ha hp
  refine ⟨r,hr,U,hU,E,H,?_,?_⟩
  · intro k q
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      have step := iter 1 ((origPositive n)^[k] q)
      simp only [Function.iterate_one] at step
      rw [incoming773LiftPoint_positive_deck x d n _ _ step.1 step.2,ih]
  · intro β W
    have h := incoming773_native_saturation x d n _ (sat β)
    have eq : incoming773LiftPoint x d n ''
        ((fun q => (E q).val) '' {q | (E q).val.val.1.2.val < β})=W := by
      rw [Set.image_image]
    rwa [eq] at h
#print axioms incoming773_actual_physical_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
