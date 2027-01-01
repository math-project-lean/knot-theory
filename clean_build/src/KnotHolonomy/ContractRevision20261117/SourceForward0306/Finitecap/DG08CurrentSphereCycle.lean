import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentFreeMembrane
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereGeometry
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentLoopCircle
/-!
Literal north and south disk parametrizations of the standard geometric
sphere and their singular membrane cycle north minus south. Its actual
pushforward is used separately. The fundamental-class/generator and
smooth orientation identifications are not input assumptions and are
not claimed by this chain construction alone.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Topology Metric
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentSphereCycle
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open CurrentFreeMembrane CurrentFreeMembraneMap CurrentLoopCircle

def northHalfTime (a : unitInterval) : unitInterval :=
  ⟨(a : ℝ)/2, by constructor <;> linarith [a.2.1,a.2.2]⟩

def southHalfTime (a : unitInterval) : unitInterval :=
  ⟨1-(a : ℝ)/2, by constructor <;> linarith [a.2.1,a.2.2]⟩

theorem northHalfTime_continuous : Continuous northHalfTime := by
  exact (continuous_subtype_val.div_const 2).subtype_mk _

theorem southHalfTime_continuous : Continuous southHalfTime := by
  exact (continuous_const.sub (continuous_subtype_val.div_const 2)).subtype_mk _

theorem northHalfTime_zero : northHalfTime 0 = 0 := by
  apply Subtype.ext; norm_num [northHalfTime]

theorem southHalfTime_zero : southHalfTime 0 = 1 := by
  apply Subtype.ext; norm_num [southHalfTime]

theorem halfTime_one_eq : southHalfTime 1 = northHalfTime 1 := by
  apply Subtype.ext; norm_num [southHalfTime,northHalfTime]

def sphereEquatorBase : CurrentSphereGeometry.Sphere2 :=
  CurrentSphereGeometry.suspensionToSphere (northHalfTime 1,1)

def sphereEquatorLoop : Path sphereEquatorBase sphereEquatorBase where
  toFun t := CurrentSphereGeometry.suspensionToSphere (northHalfTime 1,positiveCircleParam t)
  continuous_toFun := CurrentSphereGeometry.suspensionToSphere.continuous.comp
    (continuous_const.prodMk positiveCircleParam.continuous)
  source' := by rw [positiveCircleParam_zero]; rfl
  target' := by rw [positiveCircleParam_one]; rfl

def sphereNorthSquare : C(unitInterval × unitInterval,CurrentSphereGeometry.Sphere2) :=
  CurrentSphereGeometry.suspensionToSphere.comp
    ⟨fun q => (northHalfTime q.1,positiveCircleParam q.2),
      (northHalfTime_continuous.comp continuous_fst).prodMk
        (positiveCircleParam.continuous.comp continuous_snd)⟩

def sphereSouthSquare : C(unitInterval × unitInterval,CurrentSphereGeometry.Sphere2) :=
  CurrentSphereGeometry.suspensionToSphere.comp
    ⟨fun q => (southHalfTime q.1,positiveCircleParam q.2),
      (southHalfTime_continuous.comp continuous_fst).prodMk
        (positiveCircleParam.continuous.comp continuous_snd)⟩

theorem sphereNorthSquare_zero (t : unitInterval) :
    sphereNorthSquare (0,t) = CurrentSphereGeometry.Sphere2.north := by
  exact (CurrentSphereGeometry.suspensionToSphere_eq_north_iff _).mpr northHalfTime_zero

theorem sphereSouthSquare_zero (t : unitInterval) :
    sphereSouthSquare (0,t) = CurrentSphereGeometry.Sphere2.south := by
  exact (CurrentSphereGeometry.suspensionToSphere_eq_south_iff _).mpr southHalfTime_zero

theorem sphereNorthSquare_one (t : unitInterval) :
    sphereNorthSquare (1,t) = sphereEquatorLoop t := rfl

theorem sphereSouthSquare_one (t : unitInterval) :
    sphereSouthSquare (1,t) = sphereEquatorLoop t := by
  change CurrentSphereGeometry.suspensionToSphere (southHalfTime 1,positiveCircleParam t)=
    CurrentSphereGeometry.suspensionToSphere (northHalfTime 1,positiveCircleParam t)
  rw [halfTime_one_eq]

theorem sphereNorthSquare_side (a : unitInterval) :
    sphereNorthSquare (a,0) = sphereNorthSquare (a,1) := by
  change CurrentSphereGeometry.suspensionToSphere (northHalfTime a,positiveCircleParam 0)=
    CurrentSphereGeometry.suspensionToSphere (northHalfTime a,positiveCircleParam 1)
  rw [positiveCircleParam_zero,positiveCircleParam_one]

theorem sphereSouthSquare_side (a : unitInterval) :
    sphereSouthSquare (a,0) = sphereSouthSquare (a,1) := by
  change CurrentSphereGeometry.suspensionToSphere (southHalfTime a,positiveCircleParam 0)=
    CurrentSphereGeometry.suspensionToSphere (southHalfTime a,positiveCircleParam 1)
  rw [positiveCircleParam_zero,positiveCircleParam_one]

def sphereMembraneCycle :
    rationalCoefficient ⟶ (chainComplexQ CurrentSphereGeometry.Sphere2).cycles 2 :=
  freeMembraneDifferenceCycle sphereSouthSquare sphereNorthSquare
    CurrentSphereGeometry.Sphere2.south CurrentSphereGeometry.Sphere2.north sphereEquatorLoop
    sphereSouthSquare_zero sphereSouthSquare_one sphereSouthSquare_side
    sphereNorthSquare_zero sphereNorthSquare_one sphereNorthSquare_side

theorem sphereMembraneCycle_iCycles :
    sphereMembraneCycle ≫ (chainComplexQ CurrentSphereGeometry.Sphere2).iCycles 2 =
      freeLoopMembrane sphereNorthSquare CurrentSphereGeometry.Sphere2.north -
        freeLoopMembrane sphereSouthSquare CurrentSphereGeometry.Sphere2.south := by
  exact freeMembraneDifferenceCycle_iCycles _ _ _ _ sphereEquatorLoop _ _ _ _ _ _

def sphereMembraneClass :
    rationalCoefficient ⟶ (chainComplexQ CurrentSphereGeometry.Sphere2).homology 2 :=
  sphereMembraneCycle ≫ (chainComplexQ CurrentSphereGeometry.Sphere2).homologyπ 2

theorem path_trans_northHalf {X : Type*} [TopologicalSpace X] {a b c : X}
    (α : Path a b) (β : Path b c) (t : unitInterval) :
    (α.trans β) (northHalfTime t) = α t := by
  have hle : (northHalfTime t : ℝ) ≤ 1/2 := by
    change (t : ℝ)/2 ≤ 1/2
    linarith [t.2.2]
  rw [← Path.extend_extends',Path.extend_trans_of_le_half α β hle]
  have he : 2*(northHalfTime t : ℝ) = (t : ℝ) := by
    dsimp [northHalfTime]; ring
  rw [he,Path.extend_extends']

theorem path_trans_symm_southHalf {X : Type*} [TopologicalSpace X] {a b c : X}
    (α : Path a c) (β : Path b c) (t : unitInterval) :
    (α.trans β.symm) (southHalfTime t) = β t := by
  have hle : 1/2 ≤ (southHalfTime t : ℝ) := by
    change 1/2 ≤ 1-(t : ℝ)/2
    linarith [t.2.2]
  rw [← Path.extend_extends',Path.extend_trans_of_half_le α β.symm hle,
    Path.extend_symm_apply]
  have he : 1-(2*(southHalfTime t : ℝ)-1) = (t : ℝ) := by
    dsimp [southHalfTime]; ring
  rw [he,Path.extend_extends']

#print axioms sphereMembraneCycle_iCycles
#print axioms path_trans_northHalf
#print axioms path_trans_symm_southHalf
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08.CurrentSphereCycle
