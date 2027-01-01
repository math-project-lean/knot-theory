import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereFamilyDescent
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentFamilyJoinedSlice
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08StrictClampInterpolation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentPositiveOrderedConsumer
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapIntrinsicCollar SourceCapBranchedCarrier
open CurrentSphereGeometry CurrentSphereCycle CurrentSphereInterpolation CurrentLoopCircle

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (n : ℕ) (hn : 0 < n) (e f : CurrentRadialOriginFiber x d n)
variable (L : C(I×Circle,ActualInteriorMouthSource x d))

private def rearrangedCylinder : C(I×(I×Circle),ActualCapInterior x d n hn) :=
  (currentFamilyInteriorJoinedCylinder x d n hn e L f).comp
    ⟨fun w => (w.2.1,(w.1,w.2.2)), continuous_snd.fst.prodMk
      (continuous_fst.prodMk continuous_snd.snd)⟩

def currentInteriorRadialSphereHomotopy :
    (currentInteriorRadialSphere x d n hn e f (currentMouthCircleSlice x d L 0)).Homotopy
      (currentInteriorRadialSphere x d n hn e f (currentMouthCircleSlice x d L 1)) where
  toFun := cylinderFamilySphereMap (rearrangedCylinder x d n hn e f L)
    (currentFamilyInteriorPole x d n hn f L) (currentFamilyInteriorPole x d n hn e L)
    (fun s z => currentFamilyInteriorJoinedCylinder_zero x d n hn e L f (s,z))
    (fun s z => currentFamilyInteriorJoinedCylinder_one x d n hn e L f (s,z))
  continuous_toFun := ContinuousMap.continuous _
  map_zero_left := by
    rintro z
    obtain ⟨⟨t,u⟩,rfl⟩ := suspensionToSphere_surjective z
    rw [cylinderFamilySphereMap_suspension,currentInteriorRadialSphere_suspension]
    exact currentFamilyJoinedCylinder_slice x d n hn e L f 0 t u
  map_one_left := by
    rintro z
    obtain ⟨⟨t,u⟩,rfl⟩ := suspensionToSphere_surjective z
    rw [cylinderFamilySphereMap_suspension,currentInteriorRadialSphere_suspension]
    exact currentFamilyJoinedCylinder_slice x d n hn e L f 1 t u

variable (a b : ℝ) (ha : a < capCollarWidth x d) (hb : b < capCollarWidth x d)
variable (ha₀ : 0 < a) (hb₀ : 0 < b) (i : Fin 2)

def originalMouthInterpolation : C(I×Circle,ActualInteriorMouthSource x d) :=
  (interpolatedStrictClamp x d a b ha hb ha₀ hb₀).comp
    ((ContinuousMap.id unitInterval).prodMap (loopCircle (currentOriginalOrderedSurfaceLoop x i)))

theorem originalMouthInterpolation_zero :
    currentMouthCircleSlice x d (originalMouthInterpolation x d a b ha hb ha₀ hb₀ i) 0 =
      currentClampedOriginalCircle x d a ha ha₀ i := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t,rfl⟩ := positiveCircleParam_surjective z
  change interpolatedStrictClamp x d a b ha hb ha₀ hb₀
    (0,loopCircle (currentOriginalOrderedSurfaceLoop x i) (positiveCircleParam t)) =
      loopCircle (currentClampedOriginalLoop x d a ha ha₀ i) (positiveCircleParam t)
  rw [loopCircle_param,loopCircle_param,interpolatedStrictClamp_zero]
  rfl

theorem originalMouthInterpolation_one :
    currentMouthCircleSlice x d (originalMouthInterpolation x d a b ha hb ha₀ hb₀ i) 1 =
      currentClampedOriginalCircle x d b hb hb₀ i := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t,rfl⟩ := positiveCircleParam_surjective z
  change interpolatedStrictClamp x d a b ha hb ha₀ hb₀
    (1,loopCircle (currentOriginalOrderedSurfaceLoop x i) (positiveCircleParam t)) =
      loopCircle (currentClampedOriginalLoop x d b hb hb₀ i) (positiveCircleParam t)
  rw [loopCircle_param,loopCircle_param,interpolatedStrictClamp_one]
  rfl

/-- Compare thresholds on the *same* current carrier and fixed ordered fibres,
with no passage through an unclamped boundary point. -/
def currentOrderedClampSphereHomotopy (j : Fin n) :
    (currentNumberedInteriorSphere x d n hn j (currentClampedOriginalCircle x d a ha ha₀ i)).Homotopy
    (currentNumberedInteriorSphere x d n hn j (currentClampedOriginalCircle x d b hb hb₀ i)) := by
  have H := currentInteriorRadialSphereHomotopy x d n hn
    (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j))
    (currentNumberedRadialSheet x d n hn j)
    (originalMouthInterpolation x d a b ha hb ha₀ hb₀ i)
  rwa [originalMouthInterpolation_zero,originalMouthInterpolation_one] at H

theorem currentOrderedClamp_positive_push_eq (j : Fin n) :
    (HomologicalComplex.homologyMap (chainMap (currentNumberedInteriorSphere x d n hn j
      (currentClampedOriginalCircle x d a ha ha₀ i))) 2).hom currentPositiveSphereGenerator =
    (HomologicalComplex.homologyMap (chainMap (currentNumberedInteriorSphere x d n hn j
      (currentClampedOriginalCircle x d b hb hb₀ i))) 2).hom currentPositiveSphereGenerator :=
  congrArg (fun k => k.hom (ULift.up (1:ℚ)))
    (sphereMembraneClass_eq_of_homotopy (currentOrderedClampSphereHomotopy x d n hn a b ha hb ha₀ hb₀ i j))

#print axioms currentOrderedClampSphereHomotopy
#print axioms currentOrderedClamp_positive_push_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
