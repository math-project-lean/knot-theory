import MP05981CurrentAngularSphereFamily
noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05981
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapNormalCharts SourceCapAngularNormalBox SourceActualCapSlitSheets
open SourceCapBranchedCarrier SourceCapBranchedTopology
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopNaturality
open DG08.CurrentSphereGeometry DG08.CurrentSphereCycle CurrentCylinder CurrentAngularFamily
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
variable (L : C(Circle,CapInteriorCore x d))
theorem actual_family_strip_same_upstairs (t : I) (z : Circle) :
    capAngularFamilyStrip x d n hn e a ha haw L (t,(1,z)) =
      MP05976.actualFullUpstairsStrip x d a ha haw n e (t,L z) :=
  actual_same_strip_shrink_full x d a ha haw n e t (L z)
def actualAngularSphereAt (s : I) : C(Sphere2,CapFilledCarrier x d n) :=
  cylinderSphereMap (cylinderFamilySlice (capAngularCylinderFamily x d n hn e a ha haw L) s)
    (capCoverInclusion x d n e.val)
    (capCoverInclusion x d n (SourceCapClockwiseDeck.capClockwiseSlitIndex x d n e).val)
    (capAngularCylinderFamily_zero x d n hn e a ha haw L s)
    (capAngularCylinderFamily_one x d n hn e a ha haw L s)
def actualAngularSphereHomotopy :
    (actualAngularSphereAt x d n hn e a ha haw L 0).Homotopy
      (actualAngularSphereAt x d n hn e a ha haw L 1) :=
  capAngularSphereHomotopy x d n hn e a ha haw L
theorem actualAngularSphere_currentCycle_class :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (actualAngularSphereAt x d n hn e a ha haw L 0)) 2 =
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (actualAngularSphereAt x d n hn e a ha haw L 1)) 2 :=
  sphereMembraneClass_eq_of_homotopy (actualAngularSphereHomotopy x d n hn e a ha haw L)
#print axioms actual_family_strip_same_upstairs
#print axioms actualAngularSphere_currentCycle_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05981
