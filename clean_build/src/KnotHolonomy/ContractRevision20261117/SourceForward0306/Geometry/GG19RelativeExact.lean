import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19RelativeGeometry
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19TubeHomology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open DifferentialGeometry.Topology

theorem original_exterior_connecting_injective (K : Representative) :
    Function.Injective (integralRelativeConnecting 1 (exteriorOpen K : Set S3)) := by
  letI := originalS3_H2_subsingleton
  intro x y hxy
  have hz : integralRelativeConnecting 1 (exteriorOpen K : Set S3) (x-y) = 0 := by
    rw [map_sub,hxy,sub_self]
  obtain ⟨t,ht⟩ := (integralRelative_exact_relative 1 (exteriorOpen K : Set S3) (x-y)).mp hz
  have ht0 : t=0 := Subsingleton.elim _ _
  rw [ht0,map_zero] at ht
  exact sub_eq_zero.mp ht.symm

theorem original_exterior_connecting_surjective (K : Representative) :
    Function.Surjective (integralRelativeConnecting 1 (exteriorOpen K : Set S3)) := by
  letI := originalS3_H1_subsingleton
  intro y
  exact (integralRelative_exact_subspace 1 (exteriorOpen K : Set S3) y).mp (Subsingleton.elim _ _)

def originalExteriorConnectingEquiv (K : Representative) :
    integralRelativeHomology 2 (exteriorOpen K : Set S3) ≃ₗ[ℤ] H1 (ExteriorOpen K) :=
  LinearEquiv.ofBijective (integralRelativeConnecting 1 (exteriorOpen K : Set S3))
    ⟨original_exterior_connecting_injective K,original_exterior_connecting_surjective K⟩

theorem actual_intersection_connecting_injective (K : Representative) (anchor : Circle)
    (D : GG18Data K anchor) :
    Function.Injective (integralRelativeConnecting 1 (relativeIntersection K)) := by
  letI := actualTube_H2_subsingleton K anchor D
  intro x y hxy
  have hz : integralRelativeConnecting 1 (relativeIntersection K) (x-y) = 0 := by
    rw [map_sub,hxy,sub_self]
  obtain ⟨t,ht⟩ := (integralRelative_exact_relative 1 (relativeIntersection K) (x-y)).mp hz
  have ht0 : t=0 := Subsingleton.elim _ _
  rw [ht0,map_zero] at ht
  exact sub_eq_zero.mp ht.symm

/-- Every actual exterior H1 class has a canonical relative-excision lift to
an intersection class whose actual tube inclusion is zero. -/
def exteriorLiftToRelativeIntersection (K : Representative) :
    H1 (ExteriorOpen K) →ₗ[ℤ] H1 ↑(relativeIntersection K) :=
  (integralRelativeConnecting 1 (relativeIntersection K)).comp
    ((actualExcisionLinearEquiv K 2).symm.toLinearMap.comp
      (originalExteriorConnectingEquiv K).symm.toLinearMap)

theorem exteriorLift_exterior (K : Representative) (x : H1 (ExteriorOpen K)) :
    integralSingularHomologyMap 1 (relativeIntersectionToExterior K)
      (exteriorLiftToRelativeIntersection K x) = x := by
  have h := congrArg (fun L => L ((actualExcisionLinearEquiv K 2).symm
      ((originalExteriorConnectingEquiv K).symm x))) (actual_relative_connecting_square K)
  change integralSingularHomologyMap 1 (relativeIntersectionToExterior K)
    (exteriorLiftToRelativeIntersection K x) =
    integralRelativeConnecting 1 (exteriorOpen K : Set S3)
      ((actualExcisionLinearEquiv K 2) ((actualExcisionLinearEquiv K 2).symm
        ((originalExteriorConnectingEquiv K).symm x))) at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.trans ((originalExteriorConnectingEquiv K).apply_symm_apply x)

theorem exteriorLift_tube (K : Representative) (x : H1 (ExteriorOpen K)) :
    integralSingularHomologyMap 1 (relativeIntersectionToTube K)
      (exteriorLiftToRelativeIntersection K x) = 0 := by
  apply (integralRelative_exact_subspace 1 (relativeIntersection K) _).mpr
  exact ⟨_,rfl⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.originalExteriorConnectingEquiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actual_intersection_connecting_injective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.exteriorLift_exterior
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.exteriorLift_tube
