import P040DG11CrossCapBasis
import P040DG11ShuffleEnumeration

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap SC24 TE03.PureAW

/-- All non-front-compatible actual shuffle terms vanish for the explicit
normalized cocycles. The vanishing is proved in the original complex. -/
theorem rationalCross22_shuffle_vanish (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 2) (b : qCochain (TopCat.toSSet.obj Y) 2)
    (ha : TwoNormalized _ a) (hb : TwoNormalized _ b)
    (s : originalSimplex X 4) (t : originalSimplex Y 4) (i : Fin 70)
    (outside : ¬(9 ≤ i.val ∧ i.val < 15)) :
    qValue _ 4 (rationalCross22 X Y a b)
      (selectedSimplex (actualProduct X Y) (shuffleSimplex X Y s t (word44 i)) (DG01.awFront 4 4)) = 0 := by
  rw [rationalCross22_shuffle_front]
  rcases word44_non_survivor_repeated i outside with h | h
  · have hz := normalized_face_zero _ a ha s
      (DG01.awFront 2 2 ≫ DG01.awFront 4 4 ≫ shuffleLeft (word44 i)) h
    change qValue _ 2 a (selectedSimplex X s _) = 0 at hz
    rw [hz,zero_mul]
  · have hz := normalized_face_zero _ b hb t
      (DG01.awBack 2 2 ≫ DG01.awFront 4 4 ≫ shuffleRight (word44 i)) h
    change qValue _ 2 b (selectedSimplex Y t _) = 0 at hz
    rw [hz,mul_zero]

theorem rationalCross22_shuffle_surviving (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 2) (b : qCochain (TopCat.toSSet.obj Y) 2)
    (s : originalSimplex X 4) (t : originalSimplex Y 4) (j : Fin 6) :
    qValue _ 4 (rationalCross22 X Y a b)
      (selectedSimplex (actualProduct X Y)
        (shuffleSimplex X Y s t (word44 (surviving44 j))) (DG01.awFront 4 4)) =
      qValue _ 2 a (selectedSimplex X s (DG01.awFront 2 2)) *
      qValue _ 2 b (selectedSimplex Y t (DG01.awFront 2 2)) := by
  rw [rationalCross22_shuffle_front,surviving44_front_left,surviving44_front_right]

theorem shuffle_surviving_back (X Y : TopCat.{0})
    (s : originalSimplex X 4) (t : originalSimplex Y 4) (j : Fin 6) :
    selectedSimplex (actualProduct X Y)
      (shuffleSimplex X Y s t (word44 (surviving44 j))) (DG01.awBack 4 4) =
      shuffleSimplex X Y (selectedSimplex X s (DG01.awBack 2 2))
        (selectedSimplex Y t (DG01.awBack 2 2)) (word22 j) := by
  rw [shuffleSimplex_select,surviving44_back_left,surviving44_back_right]
  change pairOriginalSimplex X Y _ _ = pairOriginalSimplex X Y _ _
  rw [selectedSimplex_comp,selectedSimplex_comp]

/-- The genuine cap/shuffle square on original singular basis chains:
only the six surviving back-face shuffles remain, with exactly their
original signs. No normalized chain quotient or alternate cap is used. -/
theorem capCross_shuffle_units (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 2) (b : qCochain (TopCat.toSSet.obj Y) 2)
    (ha : TwoNormalized _ a) (hb : TwoNormalized _ b)
    (s : originalSimplex X 4) (t : originalSimplex Y 4) :
    (rationalAWChains (actualProduct X Y) 4 4 (rationalCross22 X Y a b)).hom
      (shuffleAtUnits X Y s t) =
      (qValue _ 2 a (selectedSimplex X s (DG01.awFront 2 2)) *
       qValue _ 2 b (selectedSimplex Y t (DG01.awFront 2 2))) •
        shuffleAtUnits X Y (selectedSimplex X s (DG01.awBack 2 2))
          (selectedSimplex Y t (DG01.awBack 2 2)) := by
  classical
  let c := rationalAWChains (actualProduct X Y) 4 4 (rationalCross22 X Y a b)
  let v : ℚ := qValue _ 2 a (selectedSimplex X s (DG01.awFront 2 2)) *
       qValue _ 2 b (selectedSimplex Y t (DG01.awFront 2 2))
  let f : Fin 70 → (KnotHolonomy.Topology.SingularLoopClass.chainComplexQ (actualProduct X Y)).X 4 :=
    fun i => shuffleSign (word44 i) • c.hom (originalUnit (actualProduct X Y)
      (shuffleSimplex X Y s t (word44 i)))
  have left : c.hom (shuffleAtUnits X Y s t) = ∑ i : Fin 70, f i := by
    unfold shuffleAtUnits
    rw [map_sum]
    simp only [map_zsmul]
    exact (Equiv.sum_comp word44Equiv _).symm
  have vanish : ∀ i, ¬(9 ≤ i.val ∧ i.val < 15) → f i = 0 := by
    intro i hi
    dsimp [f,c]
    rw [rationalAW_unit,rationalCross22_shuffle_vanish X Y a b ha hb s t i hi,zero_smul,smul_zero]
  have value : ∀ j : Fin 6, f (surviving44 j) = v •
      (shuffleSign (word22 j) • originalUnit (actualProduct X Y)
        (shuffleSimplex X Y (selectedSimplex X s (DG01.awBack 2 2))
          (selectedSimplex Y t (DG01.awBack 2 2)) (word22 j))) := by
    intro j
    dsimp only [f,c]
    rw [rationalAW_unit,rationalCross22_shuffle_surviving,shuffle_surviving_back,surviving44_sign]
    exact smul_comm _ _ _
  change c.hom (shuffleAtUnits X Y s t) = v • _
  rw [left,sum70_surviving_six f vanish]
  simp_rw [value]
  rw [←Finset.smul_sum]
  apply congrArg (fun z : (KnotHolonomy.Topology.SingularLoopClass.chainComplexQ (actualProduct X Y)).X 4 => v • z)
  exact Equiv.sum_comp word22Equiv (fun w : ShuffleWord 2 2 =>
    shuffleSign w • originalUnit (actualProduct X Y)
      (shuffleSimplex X Y (selectedSimplex X s (DG01.awBack 2 2))
        (selectedSimplex Y t (DG01.awBack 2 2)) w))

#print axioms capCross_shuffle_units
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
