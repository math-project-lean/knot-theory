import MP05985SameOriginalCircleV2
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentClampSphereHomotopy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05985
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceIntrinsicCollarClamp
open SourceActualCapIntrinsicCollar DG08 DG08.CurrentSphereCycle
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
def originalOrderedCore_to_current (j : Fin n) (i : Fin 2) :
    (currentNumberedInteriorSphere x d n hn j
      (MP05982.currentCoreLoop x d (originalOrderedCoreCircle x d i))).Homotopy
      (currentOrderedInteriorSphere x d n hn j i) := by
  rw [originalOrderedCoreCircle_current]
  have hb : currentClampWidth x d < capCollarWidth x d := by
    unfold currentClampWidth; linarith [capCollarWidth_pos x d]
  have hb0 : 0 < currentClampWidth x d := by
    unfold currentClampWidth; positivity [capCollarWidth_pos x d]
  exact currentOrderedClampSphereHomotopy x d n hn (capClampThreshold x d) (currentClampWidth x d)
    (capClampThreshold_lt_collar x d) hb (capClampThreshold_pos x d) hb0 i j

theorem originalOrderedCore_adjacent_class (j : Fin n) (i : Fin 2) :
    currentInteriorAdjacentClass x d n hn
      (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j))
      (currentNumberedRadialSheet x d n hn j)
      (MP05982.currentCoreLoop x d (originalOrderedCoreCircle x d i)) =
    currentInteriorAdjacentClass x d n hn
      (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j))
      (currentNumberedRadialSheet x d n hn j) (originalInteriorCircle x d i) := by
  have h := MP05981.CurrentCylinder.sphereMembraneClass_eq_of_homotopy
    (originalOrderedCore_to_current x d n hn j i)
  rw [currentNumberedInteriorSphere_signed_class,currentOrderedInteriorSphere_signed_class] at h
  exact h
#print axioms originalOrderedCore_to_current
#print axioms originalOrderedCore_adjacent_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05985
