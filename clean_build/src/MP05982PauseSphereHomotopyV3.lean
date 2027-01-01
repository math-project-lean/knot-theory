import MP05982CurrentRadialPathsV2
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05982
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapAngularNormalBox
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapBranchedTopology
open MP05981.CurrentCylinder
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (L : C(Circle,CapInteriorCore x d)) (n : ℕ) (hn : 0<n)
variable (e f : CapSlitCoverFiber x d n)
def pauseCylinderFamily : C(I×(I×Circle),CapFilledCarrier x d n) :=
  (removeActualPause x d L n hn e f).toHomotopy.toContinuousMap.uncurry.comp
    ⟨fun q=>((q.1,q.2.1),q.2.2),
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)⟩
theorem pauseCylinderFamily_zero (s : I) (z : Circle) :
    pauseCylinderFamily x d L n hn e f (s,(0,z)) = capCoverInclusion x d n e.val := by
  change (removeActualPause x d L n hn e f) (s,0) z = _
  rw [Path.Homotopy.source]
  rfl
theorem pauseCylinderFamily_one (s : I) (z : Circle) :
    pauseCylinderFamily x d L n hn e f (s,(1,z)) = capCoverInclusion x d n f.val := by
  change (removeActualPause x d L n hn e f) (s,1) z = _
  rw [Path.Homotopy.target]
  rfl
def removeActualPauseSphereHomotopy :=
  cylinderSphereHomotopy (pauseCylinderFamily x d L n hn e f)
    (capCoverInclusion x d n e.val) (capCoverInclusion x d n f.val)
    (pauseCylinderFamily_zero x d L n hn e f) (pauseCylinderFamily_one x d L n hn e f)
theorem pauseCylinderFamily_start (t : I) (z : Circle) :
    pauseCylinderFamily x d L n hn e f (0,(t,z)) = pausedRadialPath x d L n hn e f t z := by
  change (removeActualPause x d L n hn e f).toHomotopy (0,t) z = _
  rw [ContinuousMap.Homotopy.apply_zero]
  rfl
theorem pauseCylinderFamily_end (t : I) (z : Circle) :
    pauseCylinderFamily x d L n hn e f (1,(t,z)) = directRadialPath x d L n hn e f t z := by
  change (removeActualPause x d L n hn e f).toHomotopy (1,t) z = _
  rw [ContinuousMap.Homotopy.apply_one]
  rfl
#print axioms removeActualPauseSphereHomotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05982
