import MP05982PauseSphereHomotopyV3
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
open SourceCapAngularBodyShrink SourceCapCircularStripShrink SourceCapClockwiseDeck
open MP05981.CurrentAngularFamily
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (L : C(Circle,CapInteriorCore x d)) (n : ℕ) (hn : 0<n)
variable (e f : CapSlitCoverFiber x d n)
theorem directRadialPath_current_cylinder (t : I) (z : Circle) :
    directRadialPath x d L n hn e f t z =
      (DG08.currentInteriorJoinedCylinder x d n hn f (currentCoreLoop x d L) e (t,z)).val := by
  change ((currentFullRadialPath x d L n hn e).trans
    (currentFullRadialPath x d L n hn f).symm t) z =
    (((DG08.currentInteriorRadialPath x d n hn e (currentCoreLoop x d L)).trans
      (DG08.currentInteriorRadialPath x d n hn f (currentCoreLoop x d L)).symm t) z).val
  simp only [Path.trans_apply]
  split <;> rfl

theorem swappedCurrentSphere_suspension (t : I) (z : Circle) :
    swappedCurrentSphere x d L n hn e f (DG08.CurrentSphereGeometry.suspensionToSphere (t,z)) =
      directRadialPath x d L n hn e f t z := by
  change (DG08.currentInteriorRadialSphere x d n hn f e (currentCoreLoop x d L)
    (DG08.CurrentSphereGeometry.suspensionToSphere (t,z))).val = _
  rw [DG08.currentInteriorRadialSphere_suspension]
  exact (directRadialPath_current_cylinder x d L n hn e f t z).symm
variable (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
theorem original_zero_cylinder_paused (t : I) (z : Circle) :
    capAngularCylinderFamily x d n hn e a ha haw L (0,(t,z)) =
      pausedRadialPath x d L n hn e (capClockwiseSlitIndex x d n e) t z := by
  simp only [capAngularCylinderFamily_apply,capAngularFamilyJoinedPath,pausedRadialPath,
    Path.trans_apply]
  split
  · exact (capAngularBodyShrink_original x d a _ n e (L z).val _).trans
      (currentCoreLoop_radial_original x d L n hn e _ z).symm
  · split
    · exact capCircularStripShrink_zero x d a ha haw n e _ (L z)
    · exact (capAngularBodyShrink_original x d (-a) _ n
        (capClockwiseSlitIndex x d n e) (L z).val _).trans
        (currentCoreLoop_radial_original x d L n hn (capClockwiseSlitIndex x d n e) _ z).symm
#print axioms original_zero_cylinder_paused
#print axioms swappedCurrentSphere_suspension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05982
