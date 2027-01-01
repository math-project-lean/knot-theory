import P040DG11CrossCapTensor

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
open Set CategoryTheory DifferentialGeometry.Topology Convexity
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
open DG01 DG01.RationalCap SC24 TE03.PureAW PD04 P040DG05 P040DG11

abbrev model4 : TopCat := TopCat.of (V 4)
def cubeSimplex4 (π : permN 4) : originalSimplex model4 4 :=
  (integralSingularSimplexEquiv 4 (V 4)).symm (fourOriginal π)

theorem word44_front_left_zero :
    DG01.awFront 4 4 ≫ shuffleLeft (word44 0) = 𝟙 ⦋4⦌ := by
  apply SimplexCategory.Hom.ext
  ext j
  fin_cases j <;> rfl

theorem word44_back_right_zero :
    DG01.awBack 4 4 ≫ shuffleRight (word44 0) = 𝟙 ⦋4⦌ := by
  apply SimplexCategory.Hom.ext
  ext j
  fin_cases j <;> rfl

theorem word44_zero_sign : shuffleSign (word44 0) = 1 := by decide

theorem word44_front_left_misses (i : Fin 70) (hi : i ≠ 0) (j : Fin 5) :
    ((DG01.awFront 4 4 ≫ shuffleLeft (word44 i)).toOrderHom j).val ≤ 3 := by
  revert hi
  fin_cases i <;> fin_cases j <;> decide

theorem selected_cube_misses (π : permN 4) (f : ⦋4⦌ ⟶ ⦋4⦌)
    (miss : ∀ j, (f.toOrderHom j).val ≤ 3) (t : StdSimplex ℝ (Fin 5)) :
    (integralSingularSimplexEquiv 4 (V 4) (selectedSimplex model4 (cubeSimplex4 π) f)) t ≠ 0 := by
  have v (j : Fin 5) : cubeVertex 4 π (f.toOrderHom j) (π 3) = -1 := by
    change (if (π.symm (π 3)).val < (f.toOrderHom j).val then (1:ℝ) else -1) = -1
    rw [Equiv.symm_apply_apply]
    exact if_neg (by have h := miss j; change ¬ 3 < _; omega)
  have coords : (integralSingularSimplexEquiv 4 (V 4)
      (selectedSimplex model4 (cubeSimplex4 π) f)) t (π 3) = -1 := by
    change cubeSimplexValue 4 π (StdSimplex.map f.toOrderHom t) (π 3) = -1
    rw [←signed_cube_realization,vertexMap_reindex]
    have ht := t.total_of_fintype
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at ht
    change t.weights 0 + (t.weights 1 + (t.weights 2 + (t.weights 3 + t.weights 4))) = 1 at ht
    simp [vertexMap,Fin.sum_univ_succ,Function.comp_def,v]
    linarith
  intro zero
  rw [zero] at coords
  change (0:ℝ) = -1 at coords
  norm_num at coords

def absoluteNormal4 (A : (punctureQ 4).X 4 ⟶ coeff) : qCochain (TopCat.toSSet.obj model4) 4 :=
  (qSubsetπ ({(0:V 4)}ᶜ)).f 4 ≫ A

theorem relative_value_outside (A : (punctureQ 4).X 4 ⟶ coeff)
    (s : originalSimplex model4 4)
    (outside : ∀ t, (integralSingularSimplexEquiv 4 (V 4) s) t ≠ 0) :
    qValue _ 4 (absoluteNormal4 A) s = 0 := by
  have h := normalProbe_outside 4 A (integralSingularSimplexEquiv 4 (V 4) s) outside
  unfold normalProbe at h
  rw [rawQ_on,Equiv.symm_apply_apply] at h
  exact h

theorem normal4_noninitial_zero (A : (punctureQ 4).X 4 ⟶ coeff)
    (π : permN 4) (i : Fin 70) (hi : i ≠ 0) :
    qValue _ 4 (absoluteNormal4 A)
      (selectedSimplex model4 (cubeSimplex4 π) (DG01.awFront 4 4 ≫ shuffleLeft (word44 i))) = 0 :=
  relative_value_outside A _ (selected_cube_misses π _ (word44_front_left_misses i hi))

#print axioms normal4_noninitial_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
