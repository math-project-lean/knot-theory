import MP05982ActualAngularToCurrentSphereV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05982
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapAngularNormalBox
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapClockwiseDeck
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality
open MP05981 DG08.CurrentSphereCycle
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (L : C(Circle,CapInteriorCore x d)) (n : ℕ) (hn : 0<n)
variable (e : CapSlitCoverFiber x d n)
variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
theorem actualAngular_currentAdjacentClass :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (actualAngularSphereAt x d n hn e a ha haw L 1)) 2 =
    DG08.currentInteriorAdjacentClass x d n hn (capClockwiseSlitIndex x d n e) e
      (currentCoreLoop x d L) ≫ HomologicalComplex.homologyMap
        (chainMap (DG08.forgetActualInterior x d n hn)) 2 := by
  rw [actualAngular_currentSphere_class]
  unfold swappedCurrentSphere
  have hc : chainMap ((DG08.forgetActualInterior x d n hn).comp
      (DG08.currentInteriorRadialSphere x d n hn (capClockwiseSlitIndex x d n e) e
        (currentCoreLoop x d L))) =
      chainMap (DG08.currentInteriorRadialSphere x d n hn (capClockwiseSlitIndex x d n e) e
        (currentCoreLoop x d L)) ≫ chainMap (DG08.forgetActualInterior x d n hn) := by
    simp [chainMap, SSet.chainComplexMap]
  rw [hc,HomologicalComplex.homologyMap_comp,←Category.assoc,
    DG08.currentInteriorSphere_class_pushforward]
#print axioms actualAngular_currentAdjacentClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05982
