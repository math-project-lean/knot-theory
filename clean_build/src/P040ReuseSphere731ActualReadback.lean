import KnotHolonomy.ContractRevision20261109.SourceSphereMembraneCycle001
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSpherePositiveGenerator
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC30SphereMVOriginalPositiveCoordinate
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere731
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open DG08

theorem original_sphere_northSquare_actual :
    SourceSphereMembraneCycle001.sphereNorthSquare = CurrentSphereCycle.sphereNorthSquare := rfl

theorem original_sphere_southSquare_actual :
    SourceSphereMembraneCycle001.sphereSouthSquare = CurrentSphereCycle.sphereSouthSquare := rfl

theorem original_sphere_membrane_cycle_actual :
    SourceSphereMembraneCycle001.sphereMembraneCycle = CurrentSphereCycle.sphereMembraneCycle := rfl

theorem original_sphere_membrane_class_actual :
    SourceSphereMembraneCycle001.sphereMembraneClass = CurrentSphereCycle.sphereMembraneClass := rfl

/-- The literal historical sphere cycle has exactly +1 in the actual
MV coordinate normalized by the ORIGINAL positive circle generator. -/
theorem original_sphere_class_positive_circle_coordinate :
    SourceSphereMembraneCycle001.sphereMembraneClass ≫ historicalCircleCoordinateOnSphere.hom =
      𝟙 rationalCoefficient := by
  rw [original_sphere_membrane_class_actual]
  exact historicalCircleCoordinateOnSphere_positive

theorem original_sphere_unit_actual_positive_generator :
    SourceSphereMembraneCycle001.sphereMembraneClass (ULift.up (1:ℚ)) =
      currentSpherePositiveRationalIso.hom (ULift.up (1:ℚ)) := rfl
#print axioms original_sphere_membrane_cycle_actual
#print axioms original_sphere_class_positive_circle_coordinate
#print axioms original_sphere_unit_actual_positive_generator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere731
