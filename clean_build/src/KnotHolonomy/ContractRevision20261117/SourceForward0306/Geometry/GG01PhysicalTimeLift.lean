import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG22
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

/-- The actual outgoing cap boundary cover pulled back along the ORIGINAL
physical end projection. This is definitionally GG24's physical carrier. -/
abbrev ActualOutgoingLiftedEnd := Function.Pullback
  (actualBoundaryCoverProjection x d n) (actualPhysicalEndProjection G true)

/-- The existing cap lift is extended along actual positive end time,
without inventing a new covering or a new native spatial lift. -/
def actualOutgoingTimeLift (ac : ActualBoundaryCover x d n × Completion.PositiveTime) :
    ActualOutgoingLiftedEnd x d G n :=
  ⟨(ac.1,(actualPhysicalEndProduct G true).symm
    (actualBoundaryCoverProjection x d n ac.1,ac.2)),by
    exact (congrArg Prod.fst ((actualPhysicalEndProduct G true).apply_symm_apply
      (actualBoundaryCoverProjection x d n ac.1,ac.2))).symm⟩

def actualOutgoingTimeLiftInverse (e : ActualOutgoingLiftedEnd x d G n) :
    ActualBoundaryCover x d n × Completion.PositiveTime :=
  (e.val.1,(actualPhysicalEndProduct G true e.val.2).2)

def actualOutgoingTimeLiftHomeomorph :
    (ActualBoundaryCover x d n × Completion.PositiveTime) ≃ₜ ActualOutgoingLiftedEnd x d G n where
  toFun := actualOutgoingTimeLift x d G n
  invFun := actualOutgoingTimeLiftInverse x d G n
  left_inv ac := by
    apply Prod.ext
    · rfl
    · have h := congrArg Prod.snd ((actualPhysicalEndProduct G true).apply_symm_apply
        (actualBoundaryCoverProjection x d n ac.1,ac.2))
      simpa only [actualOutgoingTimeLiftInverse,actualOutgoingTimeLift] using h
  right_inv e := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (actualPhysicalEndProduct G true).symm (actualBoundaryCoverProjection x d n e.val.1,(actualPhysicalEndProduct G true e.val.2).2)=e.val.2
      rw [e.property]
      exact (actualPhysicalEndProduct G true).symm_apply_apply e.val.2
  continuous_toFun :=
    (continuous_fst.prodMk ((actualPhysicalEndProduct G true).symm.continuous.comp
      (((actualBoundaryCoverProjection x d n).continuous.comp continuous_fst).prodMk
        continuous_snd))).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (((actualPhysicalEndProduct G true).continuous.comp
        (continuous_snd.comp continuous_subtype_val)).snd)

theorem actualOutgoingTimeLift_projection
    (ac : ActualBoundaryCover x d n × Completion.PositiveTime) :
    actualPhysicalEndProjection G true (actualOutgoingTimeLift x d G n ac).val.2=
      actualBoundaryCoverProjection x d n ac.1 :=
  (actualOutgoingTimeLift x d G n ac).property.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualOutgoingTimeLiftHomeomorph
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualOutgoingTimeLift_projection
