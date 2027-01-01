import MP05982ExactCylinderReadbackV4
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05982
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapNormalCharts SourceCapAngularNormalBox SourceActualCapSlitSheets
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapClockwiseDeck
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality
open MP05981 MP05981.CurrentCylinder DG08.CurrentSphereGeometry DG08.CurrentSphereCycle
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (L : C(Circle,CapInteriorCore x d)) (n : ℕ) (hn : 0<n)
variable (e : CapSlitCoverFiber x d n)
variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
def actualZeroToSwappedCurrentSphere :
    (actualAngularSphereAt x d n hn e a ha haw L 0).Homotopy
      (swappedCurrentSphere x d L n hn e (capClockwiseSlitIndex x d n e)) := by
  let H := removeActualPauseSphereHomotopy x d L n hn e (capClockwiseSlitIndex x d n e)
  apply H.cast
  · apply ContinuousMap.ext
    intro z
    obtain ⟨⟨t,w⟩,rfl⟩ := suspensionToSphere_surjective z
    rw [cylinderSphereMap_suspension]
    change pauseCylinderFamily x d L n hn e (capClockwiseSlitIndex x d n e) (0,(t,w)) = _
    rw [pauseCylinderFamily_start]
    unfold actualAngularSphereAt
    rw [cylinderSphereMap_suspension]
    exact (original_zero_cylinder_paused x d L n hn e a ha haw t w).symm
  · apply ContinuousMap.ext
    intro z
    obtain ⟨⟨t,w⟩,rfl⟩ := suspensionToSphere_surjective z
    rw [cylinderSphereMap_suspension]
    change pauseCylinderFamily x d L n hn e (capClockwiseSlitIndex x d n e) (1,(t,w)) = _
    rw [pauseCylinderFamily_end]
    exact (swappedCurrentSphere_suspension x d L n hn e (capClockwiseSlitIndex x d n e) t w).symm

def actualAngularToSwappedCurrentSphere :
    (actualAngularSphereAt x d n hn e a ha haw L 1).Homotopy
      (swappedCurrentSphere x d L n hn e (capClockwiseSlitIndex x d n e)) :=
  (actualAngularSphereHomotopy x d n hn e a ha haw L).symm.trans
    (actualZeroToSwappedCurrentSphere x d L n hn e a ha haw)
theorem actualAngular_currentSphere_class :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (actualAngularSphereAt x d n hn e a ha haw L 1)) 2 =
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (swappedCurrentSphere x d L n hn e (capClockwiseSlitIndex x d n e))) 2 :=
  sphereMembraneClass_eq_of_homotopy (actualAngularToSwappedCurrentSphere x d L n hn e a ha haw)
#print axioms actualAngularToSwappedCurrentSphere
#print axioms actualAngular_currentSphere_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05982
