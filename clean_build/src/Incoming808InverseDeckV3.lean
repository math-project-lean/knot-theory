import Incoming808FullDeckV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceNativeComplexCover
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam



open SourceActualTwoCapComplement SourceActualIncomingNativeCapGauge001

open SourceActualIncomingAttachmentSmooth001
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open GG25Canonical
set_option allowUnsafeReducibility true in
attribute [local reducible] axisPlane punctBox


open GG02
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
set_option maxHeartbeats 500000


open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open SourceNativeDiskRadial SourceNativeProductAngleCover


open SourceActualCapNativeCoverTransition SourceFiniteFourier


theorem incoming808_full_inverse_deck (hn : 0<n)
    {a : axisPlane} {ρ : ℝ} (Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n))
    (inj : Injective Z)
    (iter : ∀ (q : axisBox a ρ) (j : ℕ),incoming773LiftPoint x d n (Z ((full779_positive n)^[j] q))=
      (incomingMetricDeck n 1)^[j] (incoming773LiftPoint x d n (Z q))) :
    (∀ q : axisBox a ρ,(full779_positive n)^[n] q=q) ∧
    (∀ q : axisBox a ρ,full779_positive n ((full779_positive n)^[n-1] q)=q ∧
      (full779_positive n)^[n-1] (full779_positive n q)=q) ∧
    (∀ q : axisBox a ρ,incoming773LiftPoint x d n (Z ((full779_positive n)^[n-1] q))=
      incomingMetricDeck n (-1) (incoming773LiftPoint x d n (Z q))) := by
  have per (q : axisBox a ρ) : (full779_positive n)^[n] q=q := by
    apply inj
    apply incoming773LiftPoint_injective x d n
    rw [iter,incomingMetricDeck_iterate]
    exact congrFun (incomingMetricDeck_order n hn) _
  have one : n-1+1=n := Nat.sub_add_cancel hn
  have inv (q : axisBox a ρ) : full779_positive n ((full779_positive n)^[n-1] q)=q ∧
      (full779_positive n)^[n-1] (full779_positive n q)=q := by
    constructor
    · have h : (full779_positive n)^[n-1+1] q=q := by simpa only [one] using per q
      exact (Function.iterate_succ_apply' (full779_positive n) (n-1) q).symm.trans h
    · have h : (full779_positive n)^[n-1+1] q=q := by simpa only [one] using per q
      exact (Function.iterate_succ_apply (full779_positive n) (n-1) q).symm.trans h
  refine ⟨per,inv,?_⟩
  intro q
  have step := iter ((full779_positive n)^[n-1] q) 1
  simp only [Function.iterate_one,(inv q).1] at step
  have cancel (b : incomingCapBall) : incomingMetricDeck n (-1) (incomingMetricDeck n 1 b)=b := by
    have h := congrFun (incomingMetricDeck_add n (-1) 1) b
    simpa only [neg_add_cancel,incomingMetricDeck_zero,id_eq,Function.comp_apply] using h.symm
  calc
    incoming773LiftPoint x d n (Z ((full779_positive n)^[n-1] q)) =
      incomingMetricDeck n (-1) (incomingMetricDeck n 1 (incoming773LiftPoint x d n (Z ((full779_positive n)^[n-1] q)))) := (cancel _).symm
    _ = incomingMetricDeck n (-1) (incoming773LiftPoint x d n (Z q)) := congrArg (incomingMetricDeck n (-1)) step.symm
#print axioms incoming808_full_inverse_deck
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
