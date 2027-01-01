import MP05984ActualCylinderSwap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05984
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapAngularNormalBox
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapClockwiseDeck
open MP05981 MP05981.CurrentCylinder MP05982 MP05983 DG08.CurrentSphereGeometry DG08.CurrentSphereCycle
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (L : C(Circle,CapInteriorCore x d)) (n : ℕ) (hn : 0<n)
variable (e : CapSlitCoverFiber x d n) (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
def actualReorientedAngularSphere := (actualAngularSphereAt x d n hn e a ha haw L 1).comp poleSwap
def actualReorientedAngularHomotopy :
    (actualReorientedAngularSphere x d L n hn e a ha haw).Homotopy
      (swappedCurrentSphere x d L n hn (capClockwiseSlitIndex x d n e) e) where
  toFun q := actualAngularToSwappedCurrentSphere x d L n hn e a ha haw (q.1,poleSwap q.2)
  continuous_toFun := (actualAngularToSwappedCurrentSphere x d L n hn e a ha haw).continuous.comp
    (continuous_fst.prodMk (poleSwap.continuous.comp continuous_snd))
  map_zero_left := by
    intro q
    rw [ContinuousMap.Homotopy.apply_zero]
    rfl
  map_one_left := by
    intro q
    rw [ContinuousMap.Homotopy.apply_one]
    exact DFunLike.congr_fun (swappedCurrentSphere_poleSwap x d L n hn e (capClockwiseSlitIndex x d n e)) q
theorem actualReorientedAngular_currentSphere_class :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (actualReorientedAngularSphere x d L n hn e a ha haw)) 2 =
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (swappedCurrentSphere x d L n hn (capClockwiseSlitIndex x d n e) e)) 2 :=
  sphereMembraneClass_eq_of_homotopy (actualReorientedAngularHomotopy x d L n hn e a ha haw)
#print axioms actualReorientedAngularHomotopy
#print axioms actualReorientedAngular_currentSphere_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05984
