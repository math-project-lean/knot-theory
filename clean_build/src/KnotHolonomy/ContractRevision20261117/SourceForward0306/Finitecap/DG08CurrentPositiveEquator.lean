import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentSphereCycle
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentPositiveCircleClass
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function CategoryTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Topology.SingularLoopNaturality KnotHolonomy.Topology.CircleFundamentalGroup
open CurrentSphereGeometry CurrentSphereCycle CurrentLoopCircle CurrentPositiveCircleClass

def currentDoublePuncturedSphere : Set Sphere2 := {v | v ≠ Sphere2.north ∧ v ≠ Sphere2.south}

private theorem currentPositiveEquator_avoids_poles (z : Circle) :
    suspensionToSphere (northHalfTime 1,z) ∈ currentDoublePuncturedSphere := by
  constructor
  · intro h
    have ht := (suspensionToSphere_eq_north_iff _).mp h
    have hval := congrArg Subtype.val ht
    norm_num [northHalfTime] at hval
  · intro h
    have ht := (suspensionToSphere_eq_south_iff _).mp h
    have hval := congrArg Subtype.val ht
    norm_num [northHalfTime] at hval

def currentPositiveEquator : C(Circle,currentDoublePuncturedSphere) where
  toFun z := ⟨suspensionToSphere (northHalfTime 1,z),currentPositiveEquator_avoids_poles z⟩
  continuous_toFun := (suspensionToSphere.continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk currentPositiveEquator_avoids_poles

def currentPositiveEquatorLoop :
    Path (currentPositiveEquator 1) (currentPositiveEquator 1) :=
  positiveLoop.map currentPositiveEquator.continuous

theorem currentPositiveEquatorLoop_value (t : unitInterval) :
    (currentPositiveEquatorLoop t).val = sphereEquatorLoop t := by
  change suspensionToSphere (northHalfTime 1,positiveLoop t) = _
  rfl

/-- The actual positive circle generator, not its negative, gives the
current sphere's common equator in the literal two-puncture overlap. -/
theorem currentPositiveEquatorLoopClass :
    positiveCircleH1Iso.hom ≫ H1Functor.map (TopCat.ofHom currentPositiveEquator) =
      loopClassMap currentPositiveEquatorLoop := by
  rw [positiveCircleH1Iso_actual_loop,loopClassMap_map]
  rfl

#print axioms currentPositiveEquatorLoop_value
#print axioms currentPositiveEquatorLoopClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
