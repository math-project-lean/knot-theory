import P040DG11SmallProductCycle
import P040ShuffleSquareClass

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open scoped Simplicial TensorProduct BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
open DG01 DG01.RationalCap TE03.PureAW PD04 P040DG03 P040DG05 P040SigmaModel P040DG11

theorem join22_left_supported (a : ({(0:V 2)}ᶜ : Set (V 2))) (y : V 2) :
    join22 (a.val,y) ∈ offBlock false := by
  change blockProj false (join22 (a.val,y)) ≠ 0
  have h := ConcreteCategory.congr_hom join22_fst (a.val,y)
  change blockProj false (join22 (a.val,y)) = a.val at h
  rw [h]
  exact a.property

theorem join22_right_supported (x : V 2) (b : ({(0:V 2)}ᶜ : Set (V 2))) :
    join22 (x,b.val) ∈ offBlock true := by
  change blockProj true (join22 (x,b.val)) ≠ 0
  have h := ConcreteCategory.congr_hom join22_snd (x,b.val)
  change blockProj true (join22 (x,b.val)) = b.val at h
  rw [h]
  exact b.property

/-- The actual (2,2) shuffle of the two fixed literal squares is a cycle
in the original small off-normal/off-base support quotient. -/
theorem joinedShuffleCube22_closed :
    (modelSmallChain.d 4 3).hom
      (((modelSmallPair.chainComplexπ coeff).f 4).hom joinedShuffleCube22) = 0 :=
  shuffle_small_cycle_22 (TopCat.of (V 2)) (TopCat.of (V 2)) (TopCat.of (V 4))
    ({(0:V 2)}ᶜ) ({(0:V 2)}ᶜ) (offBlock false) (offBlock true)
    (TopCat.ofHom join22) join22_left_supported join22_right_supported
    (cubeQ 2) (cubeQ 2) modelTwoCube_closed modelTwoCube_closed

def joinedShuffleCube22Cycle : modelSmallChain.cycles 4 :=
  modelSmallChain.moduleCatCyclesMk
    (((modelSmallPair.chainComplexπ coeff).f 4).hom joinedShuffleCube22)
    3 (by simp) joinedShuffleCube22_closed

/-- The actual small shuffle cycle reads back to the original fixed mu4,
without an additional cycle or normalization assumption. -/
theorem joinedShuffleCube22_class :
    (HomologicalComplex.homologyMap modelFullToPuncture4 4).hom
      ((HomologicalComplex.homologyMap modelComparisonChain 4).hom
        ((modelSmallChain.homologyπ 4).hom joinedShuffleCube22Cycle)) =
      P040ProductCube.rationalLiteralFourClass := by
  apply joinedShuffleCube22_class_of_cycle
  simp only [joinedShuffleCube22Cycle,HomologicalComplex.iCycles_moduleCatCyclesMk]

#print axioms joinedShuffleCube22_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
