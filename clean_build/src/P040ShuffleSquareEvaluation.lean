import P040ShuffleSquareFaces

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

def crossScalar22 (A B : (punctureQ 2).X 2 ⟶ coeff) :
    (awQChains (actualProduct model2 model2)).X 4 →ₗ[ℚ] ℚ where
  toFun z := ((rationalCross22 model2 model2 (absoluteNormal2 A) (absoluteNormal2 B)).hom z).down
  map_add' := by intro z w; simp only [map_add]; rfl
  map_smul' := by intro c z; simp only [map_smul]; rfl

theorem crossScalar22_shuffle_term (A B : (punctureQ 2).X 2 ⟶ coeff)
    (π ρ : permN 2) (w : ShuffleWord 2 2) :
    crossScalar22 A B (originalUnit (actualProduct model2 model2)
      (shuffleSimplex model2 model2 (cubeSimplex2 π) (cubeSimplex2 ρ) w)) =
    qValue _ 2 (absoluteNormal2 A)
      (selectedSimplex model2 (cubeSimplex2 π) (DG01.awFront 2 2 ≫ shuffleLeft w)) *
    qValue _ 2 (absoluteNormal2 B)
      (selectedSimplex model2 (cubeSimplex2 ρ) (DG01.awBack 2 2 ≫ shuffleRight w)) := by
  change qValue _ 4 (rationalCross22 model2 model2 (absoluteNormal2 A) (absoluteNormal2 B)) _ = _
  rw [rationalCross22_value,shuffleSimplex,pairSimplex_fst,pairSimplex_snd,
    selectedSimplex_comp,selectedSimplex_comp]

theorem selectedSimplex_identity (X : TopCat.{0}) {k : ℕ} (s : originalSimplex X k) :
    selectedSimplex X s (𝟙 ⦋k⦌) = s := by
  change (TopCat.toSSet.obj X).map (𝟙 (Opposite.op ⦋k⦌)) s = s
  exact congrArg (fun f => f s) ((TopCat.toSSet.obj X).map_id (Opposite.op ⦋k⦌))

theorem normal2_cube_value (A : (punctureQ 2).X 2 ⟶ coeff) (π : permN 2) :
    qValue _ 2 (absoluteNormal2 A) (cubeSimplex2 π) =
      normalProbe 2 A (cubeSimplexValue 2 π) := by
  unfold normalProbe
  change _ = scalarCochain 2 A (rawQ 2 (vertexMap (cubeVertex 2 π)))
  rw [rawQ_on]
  rfl

/-- The actual signed 6-term shuffle has exactly one nonzero local
normal/base cup term, the original XXXXYYYY term with sign +1. -/
theorem crossScalar22_shuffle_units (A B : (punctureQ 2).X 2 ⟶ coeff) (π ρ : permN 2) :
    crossScalar22 A B (shuffleAtUnits model2 model2 (cubeSimplex2 π) (cubeSimplex2 ρ)) =
      normalProbe 2 A (cubeSimplexValue 2 π) * normalProbe 2 B (cubeSimplexValue 2 ρ) := by
  classical
  unfold shuffleAtUnits
  rw [map_sum]
  simp only [map_zsmul]
  rw [←Equiv.sum_comp word22Equiv]
  change (∑ i : Fin 6, shuffleSign (word22 i) • crossScalar22 A B
    (originalUnit (actualProduct model2 model2)
      (shuffleSimplex model2 model2 (cubeSimplex2 π) (cubeSimplex2 ρ) (word22 i)))) = _
  rw [Finset.sum_eq_single 0]
  · rw [word22_zero_sign,one_zsmul,crossScalar22_shuffle_term,
      word22_front_left_zero,word22_back_right_zero,selectedSimplex_identity,
      selectedSimplex_identity,normal2_cube_value,normal2_cube_value]
  · intro i _ hi
    rw [crossScalar22_shuffle_term,normal2_noninitial_zero A π i hi,zero_mul,smul_zero]
  · simp

/-- The original literal positive four-cubes have external AW cup
value equal to the product of their original local values. -/
theorem crossScalar22_shuffle_cubes (A B : (punctureQ 2).X 2 ⟶ coeff) :
    crossScalar22 A B ((actualShuffleBidegree model2 model2 2 2).hom
      (cubeQ 2 ⊗ₜ[ℚ] cubeQ 2)) =
        scalarCochain 2 A (cubeQ 2) * scalarCochain 2 B (cubeQ 2) := by
  classical
  have raw (π : permN 2) : rawQ 2 (cubeSimplexValue 2 π) = originalUnit model2 (cubeSimplex2 π) :=
    rawQ_on 2 (vertexMap (cubeVertex 2 π))
  have units (π ρ : permN 2) :
      (actualShuffleBidegree model2 model2 2 2).hom
        (originalUnit model2 (cubeSimplex2 π) ⊗ₜ[ℚ] originalUnit model2 (cubeSimplex2 ρ)) =
        shuffleAtUnits model2 model2 (cubeSimplex2 π) (cubeSimplex2 ρ) :=
    actualShuffleBidegree_original_units model2 model2 2 2 _ _
  rw [←normalProbe_cube_sum 2 A,←normalProbe_cube_sum 2 B]
  rw [cubeQ_sum,TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum,map_sum,TensorProduct.smul_tmul_smul,map_smul,raw,
    units,crossScalar22_shuffle_units]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro π _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  simp only [smul_eq_mul]
  ring

#print axioms crossScalar22_shuffle_cubes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
