import MP05983OriginalReceiverJoint
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05983
open DG08.CurrentSphereGeometry MP05981.CurrentCylinder

def reverseTime (t : I) : I := ⟨1-t,by constructor <;> linarith [t.property.1,t.property.2]⟩
@[simp] theorem reverseTime_zero : reverseTime 0 = 1 := by apply Subtype.ext; norm_num [reverseTime]
@[simp] theorem reverseTime_one : reverseTime 1 = 0 := by apply Subtype.ext; norm_num [reverseTime]
@[simp] theorem reverseTime_twice (t : I) : reverseTime (reverseTime t) = t := by
  apply Subtype.ext; simp [reverseTime]
def reversedSuspension : C(I × Circle,Sphere2) :=
  suspensionToSphere.comp ⟨fun q => (reverseTime q.1,q.2),by
    apply Continuous.prodMk
    · exact (continuous_const.sub continuous_fst.subtype_val).subtype_mk _
    · exact continuous_snd⟩
def poleSwap : C(Sphere2,Sphere2) :=
  cylinderSphereMap reversedSuspension Sphere2.south Sphere2.north
    (by intro z; simp [reversedSuspension]) (by intro z; simp [reversedSuspension])
theorem poleSwap_suspension (t : I) (z : Circle) :
    poleSwap (suspensionToSphere (t,z)) = suspensionToSphere (reverseTime t,z) :=
  cylinderSphereMap_suspension _ _ _ _ _ (t,z)
theorem poleSwap_involutive : Function.Involutive poleSwap := by
  intro q
  obtain ⟨⟨t,z⟩,rfl⟩ := suspensionToSphere_surjective q
  rw [poleSwap_suspension,poleSwap_suspension,reverseTime_twice]
theorem poleSwap_surjective : Function.Surjective poleSwap := poleSwap_involutive.surjective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05983
