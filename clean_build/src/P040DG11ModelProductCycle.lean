import P040DG11SmallProductCycle
import P040ShuffleCubeClass

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open scoped Simplicial TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
open DG01 DG01.RationalCap TE03.PureAW PD04 P040DG03 P040DG05 P040DG06 P040DG11

theorem join44_left_supported (a : ({(0:V 4)}ᶜ : Set (V 4))) (y : V 4) :
    join44 (a.val,y) ∈ offBlock false := by
  change blockProj44 false (join44 (a.val,y)) ≠ 0
  have h := ConcreteCategory.congr_hom join44_fst (a.val,y)
  change blockProj44 false (join44 (a.val,y)) = a.val at h
  rw [h]
  exact a.property

theorem join44_right_supported (x : V 4) (b : ({(0:V 4)}ᶜ : Set (V 4))) :
    join44 (x,b.val) ∈ offBlock true := by
  change blockProj44 true (join44 (x,b.val)) ≠ 0
  have h := ConcreteCategory.congr_hom join44_snd (x,b.val)
  change blockProj44 true (join44 (x,b.val)) = b.val at h
  rw [h]
  exact b.property

/-- The actual (4,4) shuffle of the two fixed literal cubes is a cycle
in the original small off-normal/off-base support quotient. -/
theorem joinedShuffleCube44_closed :
    (modelSmallChain.d 8 7).hom
      (((modelSmallPair.chainComplexπ coeff).f 8).hom joinedShuffleCube44) = 0 :=
  shuffle_small_cycle_44 (TopCat.of (V 4)) (TopCat.of (V 4)) (TopCat.of (V 8))
    ({(0:V 4)}ᶜ) ({(0:V 4)}ᶜ) (offBlock false) (offBlock true)
    (TopCat.ofHom join44) join44_left_supported join44_right_supported
    (cubeQ 4) (cubeQ 4) modelFourCube_closed modelFourCube_closed

def joinedShuffleCube44Cycle : modelSmallChain.cycles 8 :=
  modelSmallChain.moduleCatCyclesMk
    (((modelSmallPair.chainComplexπ coeff).f 8).hom joinedShuffleCube44)
    7 (by simp) joinedShuffleCube44_closed

/-- The actual small shuffle cycle reads back to the original fixed mu8,
without an additional cycle or normalization assumption. -/
theorem joinedShuffleCube44_class :
    (HomologicalComplex.homologyMap modelFullToPuncture8 8).hom
      ((HomologicalComplex.homologyMap modelComparisonChain 8).hom
        ((modelSmallChain.homologyπ 8).hom joinedShuffleCube44Cycle)) =
      rationalLiteralEightClass := by
  apply joinedShuffleCube44_class_of_cycle
  simp only [joinedShuffleCube44Cycle,HomologicalComplex.iCycles_moduleCatCyclesMk]

#print axioms joinedShuffleCube44_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
