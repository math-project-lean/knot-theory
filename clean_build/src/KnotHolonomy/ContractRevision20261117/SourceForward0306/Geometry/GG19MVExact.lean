import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19RelativeExact
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19TubeLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open DifferentialGeometry.Topology

theorem actual_relative_joint_kernel_zero (K : Representative) (anchor : Circle) (D : GG18Data K anchor)
    (z : H1 ↑(relativeIntersection K))
    (ha : integralSingularHomologyMap 1 (relativeIntersectionToExterior K) z=0)
    (hb : integralSingularHomologyMap 1 (relativeIntersectionToTube K) z=0) : z=0 := by
  obtain ⟨r,hr⟩ := (integralRelative_exact_subspace 1 (relativeIntersection K) z).mp hb
  have h := congrArg (fun L => L r) (actual_relative_connecting_square K)
  change integralSingularHomologyMap 1 (relativeIntersectionToExterior K)
    (integralRelativeConnecting 1 (relativeIntersection K) r) =
    integralRelativeConnecting 1 (exteriorOpen K : Set S3) ((actualExcisionLinearEquiv K 2) r) at h
  rw [hr,ha] at h
  have he : actualExcisionLinearEquiv K 2 r=0 :=
    original_exterior_connecting_injective K (h.symm.trans (map_zero _).symm)
  have hr0 : r=0 := (actualExcisionLinearEquiv K 2).injective (he.trans (map_zero _).symm)
  rw [hr0,map_zero] at hr
  exact hr.symm

theorem actual_mvDifference_injective (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    Function.Injective (mvDifference K) := by
  intro x y hxy
  have ha := congrArg Prod.fst hxy
  have hb := congrArg Prod.snd hxy
  change integralSingularHomologyMap 1 (overlapToExterior K) x =
    integralSingularHomologyMap 1 (overlapToExterior K) y at ha
  change -integralSingularHomologyMap 1 (overlapToTube K) x =
    -integralSingularHomologyMap 1 (overlapToTube K) y at hb
  have hb' := neg_injective hb
  have hz : overlapRelativeHomologyEquiv K (x-y)=0 := by
    apply actual_relative_joint_kernel_zero K anchor D
    · rw [overlapRelative_exterior,map_sub,ha,sub_self]
    · rw [overlapRelative_tube,map_sub,hb',sub_self]
  have hzero : x-y=0 := (overlapRelativeHomologyEquiv K).injective (hz.trans (map_zero _).symm)
  exact sub_eq_zero.mp hzero

theorem actual_mvDifference_surjective (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    Function.Surjective (mvDifference K) := by
  intro y
  let c0 := tubeLiftToRelativeIntersection K (-y.2)
  let c := c0+exteriorLiftToRelativeIntersection K
    (y.1-integralSingularHomologyMap 1 (relativeIntersectionToExterior K) c0)
  have hcA : integralSingularHomologyMap 1 (relativeIntersectionToExterior K) c=y.1 := by
    dsimp [c]
    rw [map_add,exteriorLift_exterior]
    abel
  have hcB : integralSingularHomologyMap 1 (relativeIntersectionToTube K) c= -y.2 := by
    dsimp [c,c0]
    rw [map_add,exteriorLift_tube,tubeLift_relative_tube K anchor D,add_zero]
  refine ⟨(overlapRelativeHomologyEquiv K).symm c,?_⟩
  apply Prod.ext
  · change integralSingularHomologyMap 1 (overlapToExterior K)
      ((overlapRelativeHomologyEquiv K).symm c)=y.1
    rw [← overlapRelative_exterior,LinearEquiv.apply_symm_apply]
    exact hcA
  · change -integralSingularHomologyMap 1 (overlapToTube K)
      ((overlapRelativeHomologyEquiv K).symm c)=y.2
    rw [← overlapRelative_tube,LinearEquiv.apply_symm_apply,hcB,neg_neg]

/-- The literal actual difference map is an isomorphism in this S3 degree.
The proof is the original pair LES/excision diagram chase, not a rank premise. -/
def actualMVDifferenceEquiv (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    H1 (Overlap K) ≃ₗ[ℤ] H1 (ExteriorOpen K) × H1 (TubeOpen K) :=
  LinearEquiv.ofBijective (mvDifference K)
    ⟨actual_mvDifference_injective K anchor D,actual_mvDifference_surjective K anchor D⟩

/-- The actual MV connecting map uses the original absolute→relative map,
inverse open excision, and original relative connecting map, then actual overlap coordinates. -/
def actualMVConnecting (K : Representative) : integralSingularHomology 2 S3 →ₗ[ℤ] H1 (Overlap K) :=
  (overlapRelativeHomologyEquiv K).symm.toLinearMap.comp
    ((integralRelativeConnecting 1 (relativeIntersection K)).comp
      ((actualExcisionLinearEquiv K 2).symm.toLinearMap.comp
        (integralAbsoluteToRelative 2 (exteriorOpen K : Set S3))))

theorem actualMVConnecting_zero (K : Representative) (x : integralSingularHomology 2 S3) :
    actualMVConnecting K x=0 := by
  letI := originalS3_H2_subsingleton
  rw [Subsingleton.elim x 0,map_zero]

theorem actual_MV_exact_overlap (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    Function.Exact (actualMVConnecting K) (mvDifference K) := by
  intro x
  constructor
  · intro hx
    have hz : x=0 := actual_mvDifference_injective K anchor D (hx.trans (map_zero _).symm)
    exact ⟨0,by rw [map_zero,hz]⟩
  · rintro ⟨z,rfl⟩
    rw [actualMVConnecting_zero,map_zero]

theorem actual_MV_exact_sum (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    Function.Exact (mvDifference K) (mvSum K) := by
  intro y
  constructor
  · intro _
    exact actual_mvDifference_surjective K anchor D y
  · intro _
    letI := originalS3_H1_subsingleton
    exact Subsingleton.elim _ _

def actualTorusMVDifferenceEquiv (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    H1 KnotHolonomy.Family.KnotBoundaryTorus.TorusSource ≃ₗ[ℤ]
      H1 (ExteriorOpen K) × H1 (TubeOpen K) :=
  (overlapH1EquivTorus K anchor D).symm.trans (actualMVDifferenceEquiv K anchor D)

def actualTorusMVConnecting (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    integralSingularHomology 2 S3 →ₗ[ℤ] H1 KnotHolonomy.Family.KnotBoundaryTorus.TorusSource :=
  (overlapH1EquivTorus K anchor D).toLinearMap.comp (actualMVConnecting K)

theorem actual_MV_exact_torus (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    Function.Exact (actualTorusMVConnecting K anchor D) (actualTorusMVDifferenceEquiv K anchor D) := by
  intro x
  constructor
  · intro hx
    have hz : x=0 := (actualTorusMVDifferenceEquiv K anchor D).injective (hx.trans (map_zero _).symm)
    exact ⟨0,by rw [map_zero,hz]⟩
  · rintro ⟨z,rfl⟩
    letI := originalS3_H2_subsingleton
    rw [Subsingleton.elim z 0,map_zero,map_zero]

theorem actual_MV_exact_torus_sum (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    Function.Exact (actualTorusMVDifferenceEquiv K anchor D) (mvSum K) := by
  intro y
  constructor
  · intro _
    exact (actualTorusMVDifferenceEquiv K anchor D).surjective y
  · intro _
    letI := originalS3_H1_subsingleton
    exact Subsingleton.elim _ _

theorem actualTorusMVDifference_readback (K : Representative) (anchor : Circle) (D : GG18Data K anchor)
    (x : H1 KnotHolonomy.Family.KnotBoundaryTorus.TorusSource) :
    actualTorusMVDifferenceEquiv K anchor D x =
      (integralSingularHomologyMap 1 ((overlapToExterior K).comp (torusInOverlap K)) x,
      -integralSingularHomologyMap 1 ((overlapToTube K).comp (torusInOverlap K)) x) := by
  rw [integralSingularHomologyMap_comp,integralSingularHomologyMap_comp]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actualMVDifferenceEquiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actual_MV_exact_overlap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actual_MV_exact_sum

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actual_MV_exact_torus
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actualTorusMVDifference_readback
