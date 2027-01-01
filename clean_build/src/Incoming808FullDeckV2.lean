import Incoming804GivenEFullSupplier
import Incoming773NativeDeck
import Original792CylinderOpen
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

theorem incoming808_full_deck
    {a : axisPlane} {r ρ : ℝ} (hρ : ρ≤r)
    {U : Set (IncomingNativeFilledSeam x d n)} (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n))
    (agree : ∀ (q : axisBox a ρ) (hq : q.2.val≠0),Z q=(E (punct778_fromFull hρ q hq)).val)
    (axis : ∀ q,(Z q).val.2=0 ↔ q.2.val=0)
    (deck : ∀ q,(E (origPositive n q)).val.val.1=(E q).val.val.1 ∧
      (E (origPositive n q)).val.val.2=nativeNormalRotation (deckRoot n) (E q).val.val.2)
    (q : axisBox a ρ) :
    (Z (full779_positive n q)).val.1=(Z q).val.1 ∧
    (Z (full779_positive n q)).val.2=nativeNormalRotation (deckRoot n) (Z q).val.2 := by
  by_cases hq : q.2.val=0
  · rw [full779_positive,dite_eq_left hq,(axis q).mpr hq]
    exact ⟨rfl,by simp [nativeNormalRotation]⟩
  · have hr : (full779_positive n q).2.val≠0 := by
      rw [full779_positive,dite_eq_right hq]
      exact (origPositive n (punct778_fromFull le_rfl q hq)).2.property.1
    have er : punct778_fromFull hρ (full779_positive n q) hr=origPositive n (punct778_fromFull hρ q hq) := by
      simp only [full779_positive,dite_eq_right hq]
      rfl
    rw [agree _ hr,agree q hq,er]
    exact deck _

theorem incoming808_full_upstream_iterate
    {a : axisPlane} {ρ : ℝ} (Z : C(axisBox a ρ,IncomingNativeFilledSeam x d n))
    (deck : ∀ q,(Z (full779_positive n q)).val.1=(Z q).val.1 ∧
      (Z (full779_positive n q)).val.2=nativeNormalRotation (deckRoot n) (Z q).val.2)
    (q : axisBox a ρ) (j : ℕ) :
    incoming773LiftPoint x d n (Z ((full779_positive n)^[j] q))=
      (incomingMetricDeck n 1)^[j] (incoming773LiftPoint x d n (Z q)) := by
  have step (w : axisBox a ρ) := incoming773LiftPoint_positive_deck x d n (Z w) (Z (full779_positive n w)) (deck w).1 (deck w).2
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',step,ih]
#print axioms incoming808_full_upstream_iterate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
