import ActualOutgoingActiveSaturation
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
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open SourceCapFullDiskTransition



theorem outgoing758_literal_projection_function :
    (fun z : ActualOutgoingFilledSeam x d n => capBranchedProjection x d n z.val.2) =
    (fun z : ActualOutgoingFilledSeam x d n => capOrdinaryBall x d z.val.1) := by
  funext z
  exact Subtype.ext z.property

include hn hS hPositive in
theorem outgoing758_actual_ordinary_cap_window (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d G true)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
      ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      (∀ q, originalCollarAmbient x d G true (E q).val.val.1 = uniformizingMap G n C (origPunctPos q)) ∧
      (∀ k q, (E ((origPositive n)^[k] q)).val.val.2 =
        (capFilledPositiveDeck x d n)^[k] (E q).val.val.2) ∧
      (∀ q w,(E q).val.val.1=(E w).val.val.1 ↔ ∃ j : Fin n,q=(origPositive n)^[j.val] w) ∧
      ∀ β : ℝ,
        let A := {q | (E q).val.val.1.2.val < β}
        let W := (fun q => (E q).val.val.2) '' A
        let T := capOrdinaryBall x d '' ((fun q => (E q).val.val.1) '' A)
        W = capBranchedProjection x d n ⁻¹' T := by
  obtain ⟨r,hr,U,hU,E,post,iter,fibre,param,sat⟩ := outgoing758_actual_active_window_saturated x d n hn S hS hPositive p a ha hp
  refine ⟨r,hr,U,hU,E,post,iter,?_,?_⟩
  · intro q w
    rw [←fibre]
    constructor
    · intro h
      exact (congrFun (outgoing758_literal_projection_function x d n) (E q).val).trans
        ((congrArg (capOrdinaryBall x d) h).trans
          (congrFun (outgoing758_literal_projection_function x d n) (E w).val).symm)
    · exact outgoing758_parameter_of_projection x d n (E q).val (E w).val
  · intro β A W T
    have eq : T=capBranchedProjection x d n '' W := by
      change capOrdinaryBall x d '' ((fun q => (E q).val.val.1) '' A)=
        capBranchedProjection x d n '' ((fun q => (E q).val.val.2) '' A)
      rw [Set.image_image,Set.image_image]
      congr 1
      funext q
      exact (congrFun (outgoing758_literal_projection_function x d n) (E q).val).symm
    rw [eq]
    exact (sat β).symm
#print axioms outgoing758_literal_projection_function
#print axioms outgoing758_actual_ordinary_cap_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
