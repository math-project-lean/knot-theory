import P040ShuffleCubeEvaluation
import P040DG05RankTwoNormalized

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
open Set CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
open DG01 DG01.RationalCap SC24 TE03.PureAW PD04 P040DG05 P040DG11

abbrev model2 : TopCat := TopCat.of (V 2)
def cubeSimplex2 (π : permN 2) : originalSimplex model2 2 :=
  (integralSingularSimplexEquiv 2 (V 2)).symm (vertexMap (cubeVertex 2 π))

theorem word22_front_left_zero :
    DG01.awFront 2 2 ≫ shuffleLeft (word22 0) = 𝟙 ⦋2⦌ := by
  apply SimplexCategory.Hom.ext
  ext j
  fin_cases j <;> rfl

theorem word22_back_right_zero :
    DG01.awBack 2 2 ≫ shuffleRight (word22 0) = 𝟙 ⦋2⦌ := by
  apply SimplexCategory.Hom.ext
  ext j
  fin_cases j <;> rfl

theorem word22_zero_sign : shuffleSign (word22 0) = 1 := by decide

theorem word22_front_left_misses (i : Fin 6) (hi : i ≠ 0) (j : Fin 3) :
    ((DG01.awFront 2 2 ≫ shuffleLeft (word22 i)).toOrderHom j).val ≤ 1 := by
  revert hi
  fin_cases i <;> fin_cases j <;> decide

theorem selected_cube_misses (π : permN 2) (f : ⦋2⦌ ⟶ ⦋2⦌)
    (miss : ∀ j, (f.toOrderHom j).val ≤ 1) (t : StdSimplex ℝ (Fin 3)) :
    (integralSingularSimplexEquiv 2 (V 2) (selectedSimplex model2 (cubeSimplex2 π) f)) t ≠ 0 := by
  have v (j : Fin 3) : cubeVertex 2 π (f.toOrderHom j) (π 1) = -1 := by
    change (if (π.symm (π 1)).val < (f.toOrderHom j).val then (1:ℝ) else -1) = -1
    rw [Equiv.symm_apply_apply]
    exact if_neg (by have h := miss j; change ¬ 1 < _; omega)
  have coords : (integralSingularSimplexEquiv 2 (V 2)
      (selectedSimplex model2 (cubeSimplex2 π) f)) t (π 1) = -1 := by
    change cubeSimplexValue 2 π (StdSimplex.map f.toOrderHom t) (π 1) = -1
    rw [←signed_cube_realization,vertexMap_reindex]
    have ht := t.total_of_fintype
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at ht
    change t.weights 0 + (t.weights 1 + t.weights 2) = 1 at ht
    simp [vertexMap,Fin.sum_univ_succ,Function.comp_def,v]
    linarith
  intro zero
  rw [zero] at coords
  change (0:ℝ) = -1 at coords
  norm_num at coords

def absoluteNormal2 (A : (punctureQ 2).X 2 ⟶ coeff) : qCochain (TopCat.toSSet.obj model2) 2 :=
  (qSubsetπ ({(0:V 2)}ᶜ)).f 2 ≫ A

theorem relative_value_outside (A : (punctureQ 2).X 2 ⟶ coeff)
    (s : originalSimplex model2 2)
    (outside : ∀ t, (integralSingularSimplexEquiv 2 (V 2) s) t ≠ 0) :
    qValue _ 2 (absoluteNormal2 A) s = 0 := by
  have h := normalProbe_outside 2 A (integralSingularSimplexEquiv 2 (V 2) s) outside
  unfold normalProbe at h
  rw [rawQ_on,Equiv.symm_apply_apply] at h
  exact h

theorem normal2_noninitial_zero (A : (punctureQ 2).X 2 ⟶ coeff)
    (π : permN 2) (i : Fin 6) (hi : i ≠ 0) :
    qValue _ 2 (absoluteNormal2 A)
      (selectedSimplex model2 (cubeSimplex2 π) (DG01.awFront 2 2 ≫ shuffleLeft (word22 i))) = 0 :=
  relative_value_outside A _ (selected_cube_misses π _ (word22_front_left_misses i hi))

#print axioms normal2_noninitial_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
