import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19RelativeGeometry
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19HomologyHomeomorph
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family KnotBoundaryTorus
open DifferentialGeometry.Topology

def circleSectionInOverlap (K : Representative) : C(Circle,Overlap K) :=
  (torusInOverlap K).comp ⟨fun z => (z,1),continuous_id.prodMk continuous_const⟩

def tubeLiftToOverlap (K : Representative) : H1 (TubeOpen K) →ₗ[ℤ] H1 (Overlap K) :=
  (integralSingularHomologyMap 1 (circleSectionInOverlap K)).comp
    (integralSingularHomologyMap 1 (tubeProjection K))

theorem tubeLift_tube (K : Representative) (anchor : Circle) (D : GG18Data K anchor)
    (x : H1 (TubeOpen K)) :
    integralSingularHomologyMap 1 (overlapToTube K) (tubeLiftToOverlap K x) = x := by
  apply (tubeH1EquivCircle K anchor D).injective
  have he : (tubeProjection K).comp ((overlapToTube K).comp (circleSectionInOverlap K)) =
      ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro z
    exact tubeProjection_overlapTorus K (z,1)
  have h := congrArg (integralSingularHomologyMap 1) he
  rw [integralSingularHomologyMap_comp,integralSingularHomologyMap_comp,
    integralSingularHomologyMap_id] at h
  exact congrArg (fun L => L (integralSingularHomologyMap 1 (tubeProjection K) x)) h

def overlapRelativeHomologyEquiv (K : Representative) : H1 (Overlap K) ≃ₗ[ℤ] H1 ↑(relativeIntersection K) :=
  actualHomologyHomeomorph 1 (relativeOverlapHomeomorph K)

theorem overlapRelative_tube (K : Representative) (x : H1 (Overlap K)) :
    integralSingularHomologyMap 1 (relativeIntersectionToTube K) (overlapRelativeHomologyEquiv K x) =
      integralSingularHomologyMap 1 (overlapToTube K) x := by
  have h := congrArg (integralSingularHomologyMap 1) (relativeOverlap_tube_readback K)
  rw [integralSingularHomologyMap_comp] at h
  exact congrArg (fun L => L x) h

theorem overlapRelative_exterior (K : Representative) (x : H1 (Overlap K)) :
    integralSingularHomologyMap 1 (relativeIntersectionToExterior K) (overlapRelativeHomologyEquiv K x) =
      integralSingularHomologyMap 1 (overlapToExterior K) x := by
  have h := congrArg (integralSingularHomologyMap 1) (relativeOverlap_exterior_readback K)
  rw [integralSingularHomologyMap_comp] at h
  exact congrArg (fun L => L x) h

def tubeLiftToRelativeIntersection (K : Representative) : H1 (TubeOpen K) →ₗ[ℤ] H1 ↑(relativeIntersection K) :=
  (overlapRelativeHomologyEquiv K).toLinearMap.comp (tubeLiftToOverlap K)

theorem tubeLift_relative_tube (K : Representative) (anchor : Circle) (D : GG18Data K anchor)
    (x : H1 (TubeOpen K)) :
    integralSingularHomologyMap 1 (relativeIntersectionToTube K) (tubeLiftToRelativeIntersection K x) = x := by
  exact (overlapRelative_tube K (tubeLiftToOverlap K x)).trans (tubeLift_tube K anchor D x)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.tubeLift_tube
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.overlapRelative_exterior
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.tubeLift_relative_tube
