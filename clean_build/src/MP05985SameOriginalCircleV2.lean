import MP05982CurrentCoreReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentOriginalLoopClamp
import KnotHolonomy.ContractRevision20261109.SourceCapAngularSphereClass
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05985
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceHomology
open SourceIntrinsicCollarClamp SourceCapInteriorMembrane SourceCapAngularSphereClass
open SourceCapAngularNormalBox
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
theorem old_current_loopCircle {X : Type} [TopologicalSpace X] {p : X} (gamma : Path p p) :
    SourceLoopCircle001.loopCircle gamma = DG08.CurrentLoopCircle.loopCircle gamma := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t,rfl⟩ := SourceLoopCircle001.positiveCircleParam_surjective z
  rw [SourceLoopCircle001.loopCircle_param]
  change gamma t = DG08.CurrentLoopCircle.loopCircle gamma (DG08.CurrentLoopCircle.positiveCircleParam t)
  rw [DG08.CurrentLoopCircle.loopCircle_param]
theorem originalClamp_current (s : I) (p : CapSurface x) :
    capClamp x d s p = DG08.currentIntrinsicCapClamp x d (capClampThreshold x d)
      (capClampThreshold_lt_collar x d) s p := by rfl

def originalOrderedCoreCircle (i : Fin 2) : C(Circle,CapInteriorCore x d) :=
  capInteriorCoreCircle x d (DG08.currentOriginalOrderedSurfaceLoop x i)
theorem originalOrderedCoreCircle_current (i : Fin 2) :
    MP05982.currentCoreLoop x d (originalOrderedCoreCircle x d i) =
      DG08.currentClampedOriginalCircle x d (capClampThreshold x d)
        (capClampThreshold_lt_collar x d) (capClampThreshold_pos x d) i := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t,rfl⟩ := DG08.CurrentLoopCircle.positiveCircleParam_surjective z
  apply Subtype.ext
  change capInteriorClamp x d (SourceLoopCircle001.loopCircle
    (DG08.currentOriginalOrderedSurfaceLoop x i) (DG08.CurrentLoopCircle.positiveCircleParam t)) = _
  rw [old_current_loopCircle,DG08.CurrentLoopCircle.loopCircle_param]
  change capClamp x d 1 (DG08.currentOriginalOrderedSurfaceLoop x i t) =
    (DG08.CurrentLoopCircle.loopCircle (DG08.currentClampedOriginalLoop x d
      (capClampThreshold x d) (capClampThreshold_lt_collar x d) (capClampThreshold_pos x d) i)
      (DG08.CurrentLoopCircle.positiveCircleParam t)).val
  rw [DG08.CurrentLoopCircle.loopCircle_param]
  exact originalClamp_current x d 1 (DG08.currentOriginalOrderedSurfaceLoop x i t)
#print axioms originalOrderedCoreCircle_current
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05985
