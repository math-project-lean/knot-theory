import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalBadCuts
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductShAWReadback

/-! CP018 original AW/shuffle normalized computation at a single actual
cut and original word. Whole direct-sum aggregation is a separate seam. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Convexity
open scoped Simplicial TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
open TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

private theorem project_left_pair (X Y : TopCat.{0}) {n : ℕ}
    (a : originalSimplex X n) (b : originalSimplex Y n) :
    mapOriginalSimplex (actualProductFst X Y) (pairOriginalSimplex X Y a b) = a := by
  apply (TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro z
  rw [mapOriginalSimplex_coordinates_apply, pairOriginalSimplex_coordinates] <;> rfl

private theorem project_right_pair (X Y : TopCat.{0}) {n : ℕ}
    (a : originalSimplex X n) (b : originalSimplex Y n) :
    mapOriginalSimplex (actualProductSnd X Y) (pairOriginalSimplex X Y a b) = b := by
  apply (TopCat.toSSetObjEquiv Y (Opposite.op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro z
  rw [mapOriginalSimplex_coordinates_apply, pairOriginalSimplex_coordinates] <;> rfl

theorem actual_AW_staircase_cut_pair (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q) (w : ShuffleWord p q)
    (k l : ℕ) (h : k + l = p + q) :
    productFaceTensor X Y (shuffleSimplex X Y a b w)
        (awFrontInGrade k l h) (awBackInGrade k l h) =
      originalUnit X (selectedSimplex X a (awFrontInGrade k l h ≫ shuffleLeft w)) ⊗ₜ[ℚ]
        originalUnit Y (selectedSimplex Y b (awBackInGrade k l h ≫ shuffleRight w)) := by
  let x := selectedSimplex X a (shuffleLeft w)
  let y := selectedSimplex Y b (shuffleRight w)
  change originalUnit X (selectedSimplex X
    (mapOriginalSimplex (actualProductFst X Y) (pairOriginalSimplex X Y x y))
      (awFrontInGrade k l h)) ⊗ₜ[ℚ]
    originalUnit Y (selectedSimplex Y
      (mapOriginalSimplex (actualProductSnd X Y) (pairOriginalSimplex X Y x y))
        (awBackInGrade k l h)) = _
  rw [project_left_pair, project_right_pair]
  change originalUnit X (selectedSimplex X (selectedSimplex X a (shuffleLeft w)) (awFrontInGrade k l h))
    ⊗ₜ[ℚ] originalUnit Y
      (selectedSimplex Y (selectedSimplex Y b (shuffleRight w)) (awBackInGrade k l h)) = _
  simp only [selectedSimplex_comp]

theorem projected_cut_zero_of_earlyY (X Y : TopCat.{0}) {p q k l : ℕ} (h : k + l = p + q)
    (a : originalSimplex X p) (b : originalSimplex Y q) (w : ShuffleWord p q)
    (i : Fin (p + q)) (hi : i.val < k) (hw : i ∉ w.val) :
    originalTensorPBlock X Y k l (productFaceTensor X Y (shuffleSimplex X Y a b w)
      (awFrontInGrade k l h) (awBackInGrade k l h)) = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [actual_AW_staircase_cut_pair]
    change TensorProduct.map ((originalAD07P X).f (k + 1)).hom ((originalAD07P Y).f l).hom
      (_ ⊗ₜ[ℚ] _) = _
    rw [TensorProduct.map_tmul]
    have hp := actualAD07_projection_kills_repeated_selector X a
      (⟨i.val, hi⟩ : Fin (k + 1)) (awFrontInGrade (k + 1) l h ≫ shuffleLeft w)
      (bad_front_actual_repeat h w i hi hw)
    rw [hp, TensorProduct.zero_tmul]

theorem projected_cut_zero_of_lateX (X Y : TopCat.{0}) {p q k l : ℕ} (h : k + l = p + q)
    (a : originalSimplex X p) (b : originalSimplex Y q) (w : ShuffleWord p q)
    (i : Fin (p + q)) (hi : k ≤ i.val) (hw : i ∈ w.val) :
    originalTensorPBlock X Y k l (productFaceTensor X Y (shuffleSimplex X Y a b w)
      (awFrontInGrade k l h) (awBackInGrade k l h)) = 0 := by
  cases l with
  | zero =>
    have ha := i.isLt
    omega
  | succ l =>
    rw [actual_AW_staircase_cut_pair]
    change TensorProduct.map ((originalAD07P X).f k).hom ((originalAD07P Y).f (l + 1)).hom
      (_ ⊗ₜ[ℚ] _) = _
    rw [TensorProduct.map_tmul]
    let j : Fin (l + 1) := ⟨i.val - k, by have hh := i.isLt; omega⟩
    have hp := actualAD07_projection_kills_repeated_selector Y b j
      (awBackInGrade k (l + 1) h ≫ shuffleRight w) (bad_back_actual_repeat h w i hi hw)
    rw [hp, TensorProduct.tmul_zero]

theorem projected_positive_cut (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q) :
    shuffleSign (positiveCutWord p q) •
      originalTensorPBlock X Y p q
        (productFaceTensor X Y (shuffleSimplex X Y a b (positiveCutWord p q))
          (awFrontInGrade p q (rfl : p + q = p + q))
          (awBackInGrade p q (rfl : p + q = p + q))) =
      originalTensorPBlock X Y p q (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b) := by
  rw [positiveCutWord_sign, one_zsmul, actual_AW_staircase_cut_pair]
  change originalTensorPBlock X Y p q
      (originalUnit X (selectedSimplex X a (awFront p q ≫ shuffleLeft (positiveCutWord p q)))
        ⊗ₜ[ℚ] originalUnit Y (selectedSimplex Y b (awBack p q ≫ shuffleRight (positiveCutWord p q)))) = _
  rw [positiveCutWord_front, positiveCutWord_back]
  simp [selectedSimplex]

#print axioms projected_cut_zero_of_earlyY
#print axioms projected_cut_zero_of_lateX
#print axioms projected_positive_cut

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
