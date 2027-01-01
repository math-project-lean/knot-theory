import P040ShuffleCubeFaces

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

def rationalCross44 (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 4) (b : qCochain (TopCat.toSSet.obj Y) 4) :
    qCochain (TopCat.toSSet.obj (actualProduct X Y)) 8 :=
  operatorOfValues _ 8 coeff (fun s => ULift.up
    (qValue _ 4 a (selectedSimplex X (mapOriginalSimplex (actualProductFst X Y) s) (DG01.awFront 4 4)) *
     qValue _ 4 b (selectedSimplex Y (mapOriginalSimplex (actualProductSnd X Y) s) (DG01.awBack 4 4))))

theorem rationalCross44_value (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 4) (b : qCochain (TopCat.toSSet.obj Y) 4)
    (s : originalSimplex (actualProduct X Y) 8) :
    qValue _ 8 (rationalCross44 X Y a b) s =
      qValue _ 4 a (selectedSimplex X (mapOriginalSimplex (actualProductFst X Y) s) (DG01.awFront 4 4)) *
      qValue _ 4 b (selectedSimplex Y (mapOriginalSimplex (actualProductSnd X Y) s) (DG01.awBack 4 4)) := by
  unfold qValue rationalCross44
  rw [operatorOfValues_generator]
  rfl

def crossScalar44 (A B : (punctureQ 4).X 4 ⟶ coeff) :
    (awQChains (actualProduct model4 model4)).X 8 →ₗ[ℚ] ℚ where
  toFun z := ((rationalCross44 model4 model4 (absoluteNormal4 A) (absoluteNormal4 B)).hom z).down
  map_add' := by intro z w; simp only [map_add]; rfl
  map_smul' := by intro c z; simp only [map_smul]; rfl

theorem crossScalar44_shuffle_term (A B : (punctureQ 4).X 4 ⟶ coeff)
    (π ρ : permN 4) (w : ShuffleWord 4 4) :
    crossScalar44 A B (originalUnit (actualProduct model4 model4)
      (shuffleSimplex model4 model4 (cubeSimplex4 π) (cubeSimplex4 ρ) w)) =
    qValue _ 4 (absoluteNormal4 A)
      (selectedSimplex model4 (cubeSimplex4 π) (DG01.awFront 4 4 ≫ shuffleLeft w)) *
    qValue _ 4 (absoluteNormal4 B)
      (selectedSimplex model4 (cubeSimplex4 ρ) (DG01.awBack 4 4 ≫ shuffleRight w)) := by
  change qValue _ 8 (rationalCross44 model4 model4 (absoluteNormal4 A) (absoluteNormal4 B)) _ = _
  rw [rationalCross44_value,shuffleSimplex,pairSimplex_fst,pairSimplex_snd,
    selectedSimplex_comp,selectedSimplex_comp]

theorem selectedSimplex_identity (X : TopCat.{0}) {k : ℕ} (s : originalSimplex X k) :
    selectedSimplex X s (𝟙 ⦋k⦌) = s := by
  change (TopCat.toSSet.obj X).map (𝟙 (Opposite.op ⦋k⦌)) s = s
  exact congrArg (fun f => f s) ((TopCat.toSSet.obj X).map_id (Opposite.op ⦋k⦌))

theorem normal4_cube_value (A : (punctureQ 4).X 4 ⟶ coeff) (π : permN 4) :
    qValue _ 4 (absoluteNormal4 A) (cubeSimplex4 π) =
      normalProbe 4 A (cubeSimplexValue 4 π) := by
  unfold normalProbe
  change _ = scalarCochain 4 A (rawQ 4 (fourOriginal π))
  rw [rawQ_on]
  rfl

/-- The actual signed 70-term shuffle has exactly one nonzero local
normal/base cup term, the original XXXXYYYY term with sign +1. -/
theorem crossScalar44_shuffle_units (A B : (punctureQ 4).X 4 ⟶ coeff) (π ρ : permN 4) :
    crossScalar44 A B (shuffleAtUnits model4 model4 (cubeSimplex4 π) (cubeSimplex4 ρ)) =
      normalProbe 4 A (cubeSimplexValue 4 π) * normalProbe 4 B (cubeSimplexValue 4 ρ) := by
  classical
  unfold shuffleAtUnits
  rw [map_sum]
  simp only [map_zsmul]
  rw [←Equiv.sum_comp word44Equiv]
  change (∑ i : Fin 70, shuffleSign (word44 i) • crossScalar44 A B
    (originalUnit (actualProduct model4 model4)
      (shuffleSimplex model4 model4 (cubeSimplex4 π) (cubeSimplex4 ρ) (word44 i)))) = _
  rw [Finset.sum_eq_single 0]
  · rw [word44_zero_sign,one_zsmul,crossScalar44_shuffle_term,
      word44_front_left_zero,word44_back_right_zero,selectedSimplex_identity,
      selectedSimplex_identity,normal4_cube_value,normal4_cube_value]
  · intro i _ hi
    rw [crossScalar44_shuffle_term,normal4_noninitial_zero A π i hi,zero_mul,smul_zero]
  · simp

/-- The original literal positive four-cubes have external AW cup
value equal to the product of their original local values. -/
theorem crossScalar44_shuffle_cubes (A B : (punctureQ 4).X 4 ⟶ coeff) :
    crossScalar44 A B ((actualShuffleBidegree model4 model4 4 4).hom
      (cubeQ 4 ⊗ₜ[ℚ] cubeQ 4)) =
        scalarCochain 4 A (cubeQ 4) * scalarCochain 4 B (cubeQ 4) := by
  classical
  have raw (π : permN 4) : rawQ 4 (cubeSimplexValue 4 π) = originalUnit model4 (cubeSimplex4 π) :=
    rawQ_on 4 (fourOriginal π)
  have units (π ρ : permN 4) :
      (actualShuffleBidegree model4 model4 4 4).hom
        (originalUnit model4 (cubeSimplex4 π) ⊗ₜ[ℚ] originalUnit model4 (cubeSimplex4 ρ)) =
        shuffleAtUnits model4 model4 (cubeSimplex4 π) (cubeSimplex4 ρ) :=
    actualShuffleBidegree_original_units model4 model4 4 4 _ _
  rw [←normalProbe_cube_sum 4 A,←normalProbe_cube_sum 4 B]
  rw [cubeQ_sum,TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum,map_sum,TensorProduct.smul_tmul_smul,map_smul,raw,
    units,crossScalar44_shuffle_units]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro π _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  simp only [smul_eq_mul]
  ring

#print axioms crossScalar44_shuffle_cubes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductCube
