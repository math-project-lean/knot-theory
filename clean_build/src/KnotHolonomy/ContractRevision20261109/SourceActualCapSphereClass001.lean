import KnotHolonomy.ContractRevision20261109.SourceActualCapMembraneSphere001
import KnotHolonomy.ContractRevision20261109.SourceSphereMembraneCycle001

/-!
The actual sphere map sends the literal north-minus-south singular cycle
to the ORIGINAL membrane difference M_f-M_e, exactly at chain/cycle and
homology level. This is the same actual filled cap and original path.
The universal cycle's fundamental-generator qualification is separate;
no such qualification is silently assumed by these naturality identities.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology Metric
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapSphereClass001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceActualCapSlitSheets SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapRadialFilledExtension SourceActualCapMembraneCycle
open SourceFreeLoopMembrane SourceFreeLoopMembraneMap SourceLoopCircle001
open SourceActualCapMembraneSphere001 SourceSphereMembraneCycle001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capMembraneJoinedCylinder_northHalf (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p)
    (a : unitInterval) (z : Circle) :
    capMembraneJoinedCylinder x d n hn e f γ (northHalfTime a,z) =
      capRadialCircleMap x d n hn f γ (a,z) := by
  change ((capRadialCirclePath x d n hn f γ).trans
    (capRadialCirclePath x d n hn e γ).symm) (northHalfTime a) z = _
  rw [path_trans_northHalf]
  rfl

theorem capMembraneJoinedCylinder_southHalf (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p)
    (a : unitInterval) (z : Circle) :
    capMembraneJoinedCylinder x d n hn e f γ (southHalfTime a,z) =
      capRadialCircleMap x d n hn e γ (a,z) := by
  change ((capRadialCirclePath x d n hn f γ).trans
    (capRadialCirclePath x d n hn e γ).symm) (southHalfTime a) z = _
  rw [path_trans_symm_southHalf]
  rfl

theorem capMembraneSphereMap_northSquare (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p) :
    (capMembraneSphereMap x d n hn e f γ).comp sphereNorthSquare =
      capLoopRadialSquare x d n hn f γ := by
  ext q
  change capMembraneSphereMap x d n hn e f γ
    (TauCeti.suspensionToSphere (northHalfTime q.1,positiveCircleParam q.2)) = _
  rw [capMembraneSphereMap_suspension,capMembraneJoinedCylinder_northHalf,
    capRadialCircleMap_param]

theorem capMembraneSphereMap_southSquare (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p) :
    (capMembraneSphereMap x d n hn e f γ).comp sphereSouthSquare =
      capLoopRadialSquare x d n hn e γ := by
  ext q
  change capMembraneSphereMap x d n hn e f γ
    (TauCeti.suspensionToSphere (southHalfTime q.1,positiveCircleParam q.2)) = _
  rw [capMembraneSphereMap_suspension,capMembraneJoinedCylinder_southHalf,
    capRadialCircleMap_param]

theorem actualSphere_cycle_pushforward (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p) :
    sphereMembraneCycle ≫ HomologicalComplex.cyclesMap
      (chainMap (capMembraneSphereMap x d n hn e f γ)) 2 =
        capMembraneDifferenceCycle x d n hn e f γ := by
  apply (cancel_mono ((chainComplexQ (CapFilledCarrier x d n)).iCycles 2)).mp
  rw [Category.assoc,HomologicalComplex.cyclesMap_i,←Category.assoc,
    sphereMembraneCycle_iCycles,capMembraneDifferenceCycle_iCycles,
    Preadditive.sub_comp,freeLoopMembrane_map,freeLoopMembrane_map,
    capMembraneSphereMap_northSquare,capMembraneSphereMap_southSquare,
    capMembraneSphereMap_north,capMembraneSphereMap_south]
  rfl

theorem actualSphere_class_pushforward (n : ℕ) (hn : 0<n)
    (e f : CapSlitCoverFiber x d n) {p : CapSurface x} (γ : Path p p) :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (capMembraneSphereMap x d n hn e f γ)) 2 =
        capMembraneDifferenceClass x d n hn e f γ := by
  unfold sphereMembraneClass capMembraneDifferenceClass
  rw [Category.assoc,HomologicalComplex.homologyπ_naturality,←Category.assoc,
    actualSphere_cycle_pushforward]

#print axioms capMembraneSphereMap_northSquare
#print axioms capMembraneSphereMap_southSquare
#print axioms actualSphere_cycle_pushforward
#print axioms actualSphere_class_pushforward
end KnotHolonomy.ContractRevision20261109.SourceActualCapSphereClass001
