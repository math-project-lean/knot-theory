import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentOriginalLoopClamp
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSheetDeckClock
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality
open SourceEndpointContracts SourceActualCapIntrinsicCollar SourceActualCapNormalCharts SourceCapBranchedCarrier
open CurrentSphereCycle CurrentLoopCircle

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def currentClampWidth : ℝ := capCollarWidth x d / 4

private theorem currentClampWidth_pos : 0 < currentClampWidth x d :=
  div_pos (capCollarWidth_pos x d) (by norm_num)

private theorem currentClampWidth_lt : currentClampWidth x d < capCollarWidth x d := by
  unfold currentClampWidth
  linarith [capCollarWidth_pos x d]

def originalInteriorCircle (i : Fin 2) : C(Circle,ActualInteriorMouthSource x d) :=
  currentClampedOriginalCircle x d (currentClampWidth x d)
    (currentClampWidth_lt x d) (currentClampWidth_pos x d) i

/-- No abstract loop, sphere, or numeric sheet-choice input. Both indices
are the current interpretations of the original labels. -/
def currentOrderedInteriorSphere (j : Fin n) (i : Fin 2) :
    C(CurrentSphereGeometry.Sphere2,ActualCapInterior x d n hn) :=
  currentNumberedInteriorSphere x d n hn j (originalInteriorCircle x d i)

theorem currentOrderedInteriorSphere_signed_class (j : Fin n) (i : Fin 2) :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (currentOrderedInteriorSphere x d n hn j i)) 2 =
    currentInteriorAdjacentClass x d n hn
      (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j))
      (currentNumberedRadialSheet x d n hn j) (originalInteriorCircle x d i) :=
  currentNumberedInteriorSphere_signed_class x d n hn j (originalInteriorCircle x d i)

theorem currentOrderedInteriorSphere_zero_slot (i : Fin 2) :
    sphereMembraneClass ≫ HomologicalComplex.homologyMap
      (chainMap (currentOrderedInteriorSphere x d n hn ⟨0,hn⟩ i)) 2 = 0 :=
  currentNumberedInteriorSphere_zero_slot x d n hn (originalInteriorCircle x d i)

theorem originalInteriorCircle_exact_path (i : Fin 2) (t : I) :
    (originalInteriorCircle x d i (positiveCircleParam t)).val =
      currentIntrinsicCapClamp x d (currentClampWidth x d) (currentClampWidth_lt x d)
        1 (currentOriginalOrderedSurfaceLoop x i t) := by
  change (loopCircle (currentClampedOriginalLoop x d (currentClampWidth x d)
    (currentClampWidth_lt x d) (currentClampWidth_pos x d) i) (positiveCircleParam t)).val = _
  rw [loopCircle_param]
  rfl

private def currentOriginalClampEnd : C(CapSurface x,CapSurface x) :=
  (⟨Subtype.val,continuous_subtype_val⟩ : C(ActualInteriorMouthSource x d,CapSurface x)).comp
    (currentIntrinsicCapClampIntoInterior x d (currentClampWidth x d)
      (currentClampWidth_lt x d) (currentClampWidth_pos x d))

private def currentOriginalClampHomotopy :
    (ContinuousMap.id (CapSurface x)).Homotopy (currentOriginalClampEnd x d) where
  toFun q := currentIntrinsicCapClamp x d (currentClampWidth x d) (currentClampWidth_lt x d) q.1 q.2
  continuous_toFun := currentIntrinsicCapClamp_continuous x d (currentClampWidth x d) (currentClampWidth_lt x d)
  map_zero_left := currentIntrinsicCapClamp_zero x d (currentClampWidth x d) (currentClampWidth_lt x d)
  map_one_left := fun _ => rfl

theorem currentOriginalClamp_H1 :
    H1Functor.map (TopCat.ofHom (currentOriginalClampEnd x d)) = 𝟙 (H1Object (CapSurface x)) :=
  (H1_map_eq_of_homotopy (currentOriginalClampHomotopy x d)).symm.trans
    (H1Functor.map_id (TopCat.of (CapSurface x)))

theorem currentOrderedClampedLoop_retains_H1 (i : Fin 2) :
    loopClassMap ((currentOriginalOrderedSurfaceLoop x i).map (currentOriginalClampEnd x d).continuous) =
      loopClassMap (currentOriginalOrderedSurfaceLoop x i) := by
  rw [←loopClassMap_map,currentOriginalClamp_H1,Category.comp_id]

#print axioms currentOrderedInteriorSphere_signed_class
#print axioms currentOrderedInteriorSphere_zero_slot
#print axioms originalInteriorCircle_exact_path
#print axioms currentOrderedClampedLoop_retains_H1
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
