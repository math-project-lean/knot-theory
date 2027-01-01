import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ExactFullCapDeckIntertwiner
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25OriginalFilledCollarHomeomorphism
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Family.KnotComplement GG01 GG22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
open SourceActualCapPositiveDeck SourceCapFullDiskTransition

def fullCylinderPositiveClock (hn : 0<n) : boundaryCylinder x d n ≃ₜ boundaryCylinder x d n :=
  (originalFullBoundaryDeck x d n hn).prodCongr (Homeomorph.refl _)
theorem actualFullCollar_clock_powers (hn : 0<n) (k : ℕ) (v : boundaryCylinder x d n) :
    actualFullCollarHomeomorph x d n hn ((fullCylinderPositiveClock x d n hn)^[k] v)=
      (actualOutgoingFilledDeckHomeomorph x d n hn)^[k] (actualFullCollarHomeomorph x d n hn v) :=
  (show Function.Semiconj (actualFullCollarHomeomorph x d n hn)
    (fullCylinderPositiveClock x d n hn) (actualOutgoingFilledDeckHomeomorph x d n hn)
      from actualFullCylinder_clock x d n hn).iterate_right k v
theorem actualFullCollar_inverse_clock_powers (hn : 0<n) (k : ℕ) (z : ActualOutgoingFilledSeam x d n) :
    (actualFullCollarHomeomorph x d n hn).symm ((actualOutgoingFilledDeckHomeomorph x d n hn)^[k] z)=
    (fullCylinderPositiveClock x d n hn)^[k] ((actualFullCollarHomeomorph x d n hn).symm z) := by
  apply (actualFullCollarHomeomorph x d n hn).injective
  rw [Homeomorph.apply_symm_apply,actualFullCollar_clock_powers,Homeomorph.apply_symm_apply]
#print axioms actualFullCollar_clock_powers
#print axioms actualFullCollar_inverse_clock_powers
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
