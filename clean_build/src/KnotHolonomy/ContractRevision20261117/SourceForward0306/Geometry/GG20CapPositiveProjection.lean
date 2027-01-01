import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20CapMeridianOverlap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20PositivePhase
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapNormalTubePair SourceActualCapBoundaryTube
open KnotHolonomy.Family KnotTubularNeighborhood KnotTubeMap KnotBoundaryTorus
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def actualCapPositivePhase (k : Circle) : Circle :=
  ⟨capBoundaryUnitaryScalar x d k,mem_sphere_zero_iff_norm.mpr (capBoundaryUnitaryScalar_norm x d k)⟩

theorem actualCapMeridian_normal_coordinate (k c : Circle) :
    capPositiveBoundaryNormal x d k (capMeridianCoordinates x d c) =
      capMeridianRadius x d • circleCoordinates (actualCapPositivePhase x d k * c) :=
  capPositiveMeridian_normal_circle x d k c

theorem actualCapMeridianOverlap_projection (k c : Circle) :
    overlapProjection d.representative (actualCapMeridianOverlap x d k c)=
      (k,actualCapPositivePhase x d k*c) := by
  apply Prod.ext
  · change (overlapCoordinates d.representative (actualCapMeridianOverlap x d k c)).1=k
    rw [actualCapMeridianOverlap_coordinates]
  · change normalDirection (overlapCoordinates d.representative (actualCapMeridianOverlap x d k c)).2
      (overlapCoordinates_nonzero d.representative (actualCapMeridianOverlap x d k c)) = _
    simp only [actualCapMeridianOverlap_coordinates,actualCapMeridian_normal_coordinate]
    exact normalDirection_positive_circle (capMeridianRadius x d) (capMeridianRadius_pos x d)
      (actualCapPositivePhase x d k*c)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualCapMeridianOverlap_projection
