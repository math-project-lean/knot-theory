import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductLowerTerm

/-! Exact source-only readback of the finite formal cut/word chain
against the literal already accepted *uncut* AW/shuffle maps. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Convexity
open scoped Simplicial BigOperators DirectSum TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
open TE03.PureAW
open AD07.UniversalSingular
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

private theorem mapOriginalProductFst_pair (X Y : TopCat.{0}) {n : ℕ}
    (a : originalSimplex X n) (b : originalSimplex Y n) :
    mapOriginalSimplex (actualProductFst X Y) (pairOriginalSimplex X Y a b) = a := by
  apply (TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro z
  rw [mapOriginalSimplex_coordinates_apply, pairOriginalSimplex_coordinates] <;> rfl

private theorem mapOriginalProductSnd_pair (X Y : TopCat.{0}) {n : ℕ}
    (a : originalSimplex X n) (b : originalSimplex Y n) :
    mapOriginalSimplex (actualProductSnd X Y) (pairOriginalSimplex X Y a b) = b := by
  apply (TopCat.toSSetObjEquiv Y (Opposite.op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro z
  rw [mapOriginalSimplex_coordinates_apply, pairOriginalSimplex_coordinates] <;> rfl

theorem realizeUniversalIdentityPair (n : ℕ) :
    realizePair (universalIdentityPair n) =
      pairOriginalSimplex (standardTop n) (standardTop n)
        (identitySimplex n) (identitySimplex n) := by
  simp [realizePair, universalIdentityPair, selectedSimplex] <;> rfl

private theorem awTotalMap_unit_inclusion_sum (X Y : TopCat.{0}) (n : ℕ)
    (s : originalSimplex (actualProduct X Y) n) :
    awTotalMap X Y n (originalUnit (actualProduct X Y) s) =
      ∑ b : Bidegree n, awTotalInclusion X Y n b
        (productFaceTensor X Y s (awFrontInGrade b.1.1 b.1.2 b.property)
          (awBackInGrade b.1.1 b.1.2 b.property)) := by
  change ((∑ b : Bidegree n, (awTotalInclusion X Y n b).comp (awBidegreeAtGrade X Y n b).hom)
    (originalUnit (actualProduct X Y) s)) = _
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  change awTotalInclusion X Y n b (awBidegreeAtGrade X Y n b
    (originalUnit (actualProduct X Y) s)) = awTotalInclusion X Y n b _
  apply congrArg (awTotalInclusion X Y n b)
  have hB : awBidegreeAtGrade X Y n b =
      awBidegreeFrom X Y (awFrontInGrade b.1.1 b.1.2 b.property)
        (awBackInGrade b.1.1 b.1.2 b.property) :=
    awBidegreeFrom_eqToHom_grade X Y b.1.1 b.1.2 b.property
  change awBidegreeAtGrade X Y n b (originalUnit (actualProduct X Y) s) = _
  rw [hB]
  exact (congrArg (fun f : rationalCoefficient ⟶ awTarget X Y b.1.1 b.1.2 =>
      f (ULift.up (1 : ℚ))) (awBidegreeFrom_on_generator X Y _ _ s)).trans
    (fromCoefficient_one _)

private theorem formalCutWord_on_bidegree (n : ℕ) (b : Bidegree n) :
    formalRealize n n
      (∑ w : ShuffleWord b.1.1 b.1.2, shuffleSign w • formalUnit (universalCutWord b w)) =
      shuffleTotalMap (standardTop n) (standardTop n) n
        (awTotalInclusion (standardTop n) (standardTop n) n b
          (productFaceTensor (standardTop n) (standardTop n)
            (realizePair (universalIdentityPair n))
            (awFrontInGrade b.1.1 b.1.2 b.property)
            (awBackInGrade b.1.1 b.1.2 b.property))) := by
  rcases b with ⟨⟨p, q⟩, h⟩
  change p + q = n at h
  subst n
  let X := standardTop (p + q)
  let a := identitySimplex (p + q)
  let l := awFrontInGrade p q (rfl : p + q = p + q)
  let r := awBackInGrade p q (rfl : p + q = p + q)
  have ht : productFaceTensor X X (realizePair (universalIdentityPair (p + q))) l r =
      originalUnit X (selectedSimplex X a l) ⊗ₜ[ℚ]
        originalUnit X (selectedSimplex X a r) := by
    rw [realizeUniversalIdentityPair]
    change originalUnit X (selectedSimplex X
      (mapOriginalSimplex (actualProductFst X X) (pairOriginalSimplex X X a a)) l) ⊗ₜ[ℚ]
      originalUnit X (selectedSimplex X
        (mapOriginalSimplex (actualProductSnd X X) (pairOriginalSimplex X X a a)) r) = _
    rw [mapOriginalProductFst_pair, mapOriginalProductSnd_pair]
  change formalRealize (p + q) (p + q)
      (∑ w : ShuffleWord p q, shuffleSign w •
        formalUnit (universalCutWord (⟨(p, q), rfl⟩ : Bidegree (p + q)) w)) =
    shuffleTotalMap X X (p + q)
      (awTotalInclusion X X (p + q) ⟨(p, q), rfl⟩
        (productFaceTensor X X (realizePair (universalIdentityPair (p + q))) l r))
  rw [ht, shuffleTotalMap_original_units]
  simp only [map_sum, map_zsmul, formalRealize_unit, shuffleAtUnits]
  apply Finset.sum_congr rfl
  intro w _
  simp only [universalCutWord, simplexOrdinalGradeBack, eqToHom_refl,
    Category.id_comp, realizePair, shuffleSimplex, selectedSimplex_comp] <;> rfl

theorem universalShAW_realized_exact (n : ℕ) :
    formalRealize n n (formalUniversalShAW n) =
      (actualShuffleChainMap (standardTop n) (standardTop n)).f n
        ((actualAWChainMap (standardTop n) (standardTop n)).f n
          (originalUnit (universalTop n) (realizePair (universalIdentityPair n)))) := by
  rw [actualShuffleChainMap_f, actualAWChainMap_f]
  let X := standardTop n
  let s : originalSimplex (actualProduct X X) n := realizePair (universalIdentityPair n)
  let sh := shuffleTotalMap X X n
  let u (b : Bidegree n) : awTotal X X n :=
    awTotalInclusion X X n b
      (productFaceTensor X X s (awFrontInGrade b.1.1 b.1.2 b.property)
        (awBackInGrade b.1.1 b.1.2 b.property))
  have hAW : awTotalMap X X n (originalUnit (actualProduct X X) s) = ∑ b, u b :=
    awTotalMap_unit_inclusion_sum X X n s
  change formalRealize n n (formalUniversalShAW n) =
    sh (awTotalMap X X n (originalUnit (actualProduct X X) s))
  calc
    _ = ∑ b, sh (u b) := by
      rw [formalUniversalShAW]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun b _ => formalCutWord_on_bidegree n b)
    _ = sh (∑ b, u b) := (map_sum sh.hom u Finset.univ).symm
    _ = _ := congrArg (fun v : awTotal X X n => sh v) hAW.symm

#print axioms universalShAW_realized_exact

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
