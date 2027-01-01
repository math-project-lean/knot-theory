import MP05982ActualRadialLiftEqualityV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05982
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapNormalCharts SourceCapAngularNormalBox SourceActualCapSlitSheets
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapRadialFilledExtension
open MP05981.CurrentAngularFamily
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (L : C(Circle,CapInteriorCore x d))
def currentCoreLoop : C(Circle,DG08.ActualInteriorMouthSource x d) where
  toFun z := ⟨(L z).val,((sourceCap x d).norm_lt_one_iff _).mpr
    (SourceCapInteriorMembrane.capClampCore_interior x d (L z).val (L z).property)⟩
  continuous_toFun := (continuous_subtype_val.comp L.continuous).subtype_mk _
variable (n : ℕ) (hn : 0<n) (e f : CapSlitCoverFiber x d n)
theorem currentCoreLoop_radial_original (t : I) (z : Circle) :
    DG08.currentRadialCircleMap x d n hn e (currentCoreLoop x d L) (t,z) =
      capRadialFilled x d n e ((L z).val,t) :=
  (actualRadialFilled_eq_current x d n e ((L z).val,t)).symm

def swappedCurrentSphere :
    C(DG08.CurrentSphereGeometry.Sphere2,CapFilledCarrier x d n) :=
  (DG08.forgetActualInterior x d n hn).comp
    (DG08.currentInteriorRadialSphere x d n hn f e (currentCoreLoop x d L))
theorem swappedCurrentSphere_north :
    swappedCurrentSphere x d L n hn e f DG08.CurrentSphereGeometry.Sphere2.north =
      capCoverInclusion x d n e.val := by
  change (DG08.currentInteriorRadialSphere x d n hn f e (currentCoreLoop x d L)
    DG08.CurrentSphereGeometry.Sphere2.north).val = _
  rw [DG08.currentInteriorRadialSphere_north]
  rfl
theorem swappedCurrentSphere_south :
    swappedCurrentSphere x d L n hn e f DG08.CurrentSphereGeometry.Sphere2.south =
      capCoverInclusion x d n f.val := by
  change (DG08.currentInteriorRadialSphere x d n hn f e (currentCoreLoop x d L)
    DG08.CurrentSphereGeometry.Sphere2.south).val = _
  rw [DG08.currentInteriorRadialSphere_south]
  rfl
#print axioms currentCoreLoop_radial_original
#print axioms swappedCurrentSphere_north
#print axioms swappedCurrentSphere_south
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05982
