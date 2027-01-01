import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01PhysicalTimeLift
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22PositiveDeck
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open GG20 GG22
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (G : Completion.Geometry d.disk) (n : ℕ)

def actualOutgoingPositiveForward (e : ActualOutgoingLiftedEnd x d G n) :
    ActualOutgoingLiftedEnd x d G n :=
  ⟨(actualBoundaryPositiveDeck x d n e.val.1,e.val.2),
    (actualBoundaryPositiveDeck_projection x d n e.val.1).trans e.property⟩

def actualOutgoingPositiveBackward (e : ActualOutgoingLiftedEnd x d G n) :
    ActualOutgoingLiftedEnd x d G n :=
  ⟨((actualBoundaryPositiveDeck x d n).symm e.val.1,e.val.2),by
    have h := actualBoundaryPositiveDeck_projection x d n
      ((actualBoundaryPositiveDeck x d n).symm e.val.1)
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm.trans e.property⟩

/-- The retained positive cap generator, not a newly selected generator,
acting on the SAME original physical-end pullback with physical point fixed. -/
def actualOutgoingPositiveDeck : ActualOutgoingLiftedEnd x d G n ≃ₜ ActualOutgoingLiftedEnd x d G n where
  toFun := actualOutgoingPositiveForward x d G n
  invFun := actualOutgoingPositiveBackward x d G n
  left_inv e := by
    apply Subtype.ext
    exact Prod.ext ((actualBoundaryPositiveDeck x d n).symm_apply_apply e.val.1) rfl
  right_inv e := by
    apply Subtype.ext
    exact Prod.ext ((actualBoundaryPositiveDeck x d n).apply_symm_apply e.val.1) rfl
  continuous_toFun :=
    (((actualBoundaryPositiveDeck x d n).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (((actualBoundaryPositiveDeck x d n).symm.continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

theorem actualOutgoingPositiveDeck_physical (e : ActualOutgoingLiftedEnd x d G n) :
    (actualOutgoingPositiveDeck x d G n e).val.2=e.val.2 := rfl

theorem actualOutgoingPositiveDeck_cap (e : ActualOutgoingLiftedEnd x d G n) :
    actualBoundaryCoverCap x d n (actualOutgoingPositiveDeck x d G n e).val.1=
      SourceActualCapPositiveDeck.capPositiveDeck x d n (actualBoundaryCoverCap x d n e.val.1) := rfl

theorem actualOutgoingTimeLift_positiveDeck
    (a : ActualBoundaryCover x d n) (t : Completion.PositiveTime) :
    actualOutgoingPositiveDeck x d G n (actualOutgoingTimeLift x d G n (a,t))=
      actualOutgoingTimeLift x d G n (actualBoundaryPositiveDeck x d n a,t) := by
  apply Subtype.ext
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualOutgoingPositiveDeck
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualOutgoingTimeLift_positiveDeck
