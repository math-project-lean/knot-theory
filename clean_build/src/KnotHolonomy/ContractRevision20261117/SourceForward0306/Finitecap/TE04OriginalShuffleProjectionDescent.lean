import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalShuffleDegenerateUnits
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalEquivalenceAssembly

/-! Source-only CP028. Both actual factor-degeneracy kills, with the
literal AD07 p⊗p telescope and exact product normalization/shuffle diagram. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial TensorProduct DirectSum

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
open TE03.PureAW
open TE04.UniversalProduct
open KnotHolonomy.Topology.SingularLoopClass

def projectedShuffleBlock (X Y : TopCat.{0}) (p q : ℕ) :
    awTarget X Y p q ⟶ (chainComplexQ (actualProduct X Y)).X (p + q) :=
  actualShuffleBidegree X Y p q ≫ (originalAD07P (actualProduct X Y)).f (p + q)

theorem projected_shuffle_kills_left_degPart (X Y : TopCat.{0}) (p q : ℕ)
    (a : (chainComplexQ X).X p) (b : (chainComplexQ Y).X q)
    (ha : a ∈ AD07.Normalization.degeneratePart (TopCat.toSSet.obj X) p) :
    projectedShuffleBlock X Y p q (a ⊗ₜ[ℚ] b) = 0 := by
  cases p with
  | zero =>
    have h : a = 0 := ha
    simp [h]
  | succ p =>
    let U := TopCat.toSSet.obj X
    change a ∈ ⨆ j : Fin (p + 1), LinearMap.range (AD07.Normalization.degeneracy U p j).hom at ha
    refine Submodule.iSup_induction _
      (motive := fun z => projectedShuffleBlock X Y (p + 1) q (z ⊗ₜ[ℚ] b) = 0)
      ha ?_ ?_ ?_
    · intro j v hv
      rcases hv with ⟨u,rfl⟩
      let D := AD07.Normalization.degeneracy U p j
      let M : awTarget X Y p q ⟶ awTarget X Y (p + 1) q :=
        ModuleCat.ofHom (TensorProduct.map D.hom LinearMap.id)
      have he : M ≫ projectedShuffleBlock X Y (p + 1) q = 0 := by
        apply shuffleOriginalTensorHom_ext_units
        intro s t
        change (projectedShuffleBlock X Y (p + 1) q)
          (TensorProduct.map D.hom LinearMap.id (originalUnit X s ⊗ₜ[ℚ] originalUnit Y t)) = 0
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, D, U, originalDegeneracy_on_unit]
        change (originalAD07P (actualProduct X Y)).f ((p + 1) + q)
          (actualShuffleBidegree X Y (p + 1) q
            (originalUnit X (selectedSimplex X s (SimplexCategory.σ j)) ⊗ₜ[ℚ] originalUnit Y t)) = 0
        rw [actualShuffleBidegree_original_units]
        exact projected_shuffle_left_degenerate_unit X Y s t j
      have h := congrArg (fun F : awTarget X Y p q ⟶ (chainComplexQ (actualProduct X Y)).X
        ((p + 1) + q) => F (u ⊗ₜ[ℚ] b)) he
      change projectedShuffleBlock X Y (p + 1) q
        (TensorProduct.map D.hom LinearMap.id (u ⊗ₜ[ℚ] b)) = 0 at h
      simpa only [TensorProduct.map_tmul, LinearMap.id_apply, D] using h
    · simp
    · intro z w hz hw
      simp [TensorProduct.add_tmul, map_add, hz, hw]

theorem projected_shuffle_kills_right_degPart (X Y : TopCat.{0}) (p q : ℕ)
    (a : (chainComplexQ X).X p) (b : (chainComplexQ Y).X q)
    (hb : b ∈ AD07.Normalization.degeneratePart (TopCat.toSSet.obj Y) q) :
    projectedShuffleBlock X Y p q (a ⊗ₜ[ℚ] b) = 0 := by
  cases q with
  | zero =>
    have h : b = 0 := hb
    simp [h]
  | succ q =>
    let U := TopCat.toSSet.obj Y
    change b ∈ ⨆ j : Fin (q + 1), LinearMap.range (AD07.Normalization.degeneracy U q j).hom at hb
    refine Submodule.iSup_induction _
      (motive := fun z => projectedShuffleBlock X Y p (q + 1) (a ⊗ₜ[ℚ] z) = 0)
      hb ?_ ?_ ?_
    · intro j v hv
      rcases hv with ⟨u,rfl⟩
      let D := AD07.Normalization.degeneracy U q j
      let M : awTarget X Y p q ⟶ awTarget X Y p (q + 1) :=
        ModuleCat.ofHom (TensorProduct.map LinearMap.id D.hom)
      have he : M ≫ projectedShuffleBlock X Y p (q + 1) = 0 := by
        apply shuffleOriginalTensorHom_ext_units
        intro s t
        change (projectedShuffleBlock X Y p (q + 1))
          (TensorProduct.map LinearMap.id D.hom (originalUnit X s ⊗ₜ[ℚ] originalUnit Y t)) = 0
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, D, U, originalDegeneracy_on_unit]
        change (originalAD07P (actualProduct X Y)).f (p + (q + 1))
          (actualShuffleBidegree X Y p (q + 1)
            (originalUnit X s ⊗ₜ[ℚ] originalUnit Y (selectedSimplex Y t (SimplexCategory.σ j)))) = 0
        rw [actualShuffleBidegree_original_units]
        exact projected_shuffle_right_degenerate_unit X Y s t j
      have h := congrArg (fun F : awTarget X Y p q ⟶ (chainComplexQ (actualProduct X Y)).X
        (p + (q + 1)) => F (a ⊗ₜ[ℚ] u)) he
      change projectedShuffleBlock X Y p (q + 1)
        (TensorProduct.map LinearMap.id D.hom (a ⊗ₜ[ℚ] u)) = 0 at h
      simpa only [TensorProduct.map_tmul, LinearMap.id_apply, D] using h
    · simp
    · intro z w hz hw
      simp [TensorProduct.tmul_add, map_add, hz, hw]

/-- The exact telescoping identity in the literal product coefficient. -/
theorem projectedShuffleBlock_tensor_projection (X Y : TopCat.{0}) (p q : ℕ)
    (a : (chainComplexQ X).X p) (b : (chainComplexQ Y).X q) :
    projectedShuffleBlock X Y p q (((originalAD07P X).f p a) ⊗ₜ[ℚ] ((originalAD07P Y).f q b)) =
      projectedShuffleBlock X Y p q (a ⊗ₜ[ℚ] b) := by
  let P := (originalAD07P X).f p
  let Q := (originalAD07P Y).f q
  have hl := projected_shuffle_kills_left_degPart X Y p q (a - P a) b
    (actualAD07_diff_mem_degenerate X p a)
  have hr := projected_shuffle_kills_right_degPart X Y p q (P a) (b - Q b)
    (actualAD07_diff_mem_degenerate Y q b)
  simp only [TensorProduct.sub_tmul, map_sub] at hl
  simp only [TensorProduct.tmul_sub, map_sub] at hr
  exact (sub_eq_zero.mp hr).symm.trans (sub_eq_zero.mp hl).symm

theorem actual_shuffle_projection_ignores_tensorProjection (X Y : TopCat.{0}) :
    originalTensorP X Y ≫ actualShuffleChainMap X Y ≫ originalAD07P (actualProduct X Y) =
      actualShuffleChainMap X Y ≫ originalAD07P (actualProduct X Y) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext ℚ
  intro c
  apply TensorProduct.ext'
  intro a b
  rcases c with ⟨⟨p,q⟩,h⟩
  change p+q=n at h
  subst n
  let d : Bidegree (p + q) := ⟨(p,q),rfl⟩
  change (originalAD07P (actualProduct X Y)).f (p + q)
    (shuffleTotalMap X Y (p + q) (originalTensorPTotal X Y (p + q)
      (awTotalInclusion X Y (p + q) d (a ⊗ₜ[ℚ] b)))) =
    (originalAD07P (actualProduct X Y)).f (p + q)
      (shuffleTotalMap X Y (p + q) (awTotalInclusion X Y (p + q) d (a ⊗ₜ[ℚ] b)))
  rw [originalTensorPTotal_inclusion]
  simp only [originalTensorPBlock, TensorProduct.map_tmul]
  have hw (z : awTarget X Y p q) :
      shuffleTotalMap X Y (p + q) (awTotalInclusion X Y (p + q) d z) =
        actualShuffleBidegree X Y p q z := by
    erw [shuffleTotalMap_lof, shuffleBidegreeAtGrade_canonical]
  erw [hw, hw]
  exact projectedShuffleBlock_tensor_projection X Y p q a b

theorem actual_shuffle_corestriction_ignores_tensorProjection (X Y : TopCat.{0}) :
    originalTensorP X Y ≫ actualShuffleChainMap X Y ≫ productP X Y =
      actualShuffleChainMap X Y ≫ productP X Y := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  exact congrArg (fun F : awTotalComplex X Y ⟶ chainComplexQ (actualProduct X Y) => F.f n z)
    (actual_shuffle_projection_ignores_tensorProjection X Y)

/-- Direct transfer of the actual geometric K, now using both quotient
descent identities proved on the original maps. -/
def originalNormalizedProductHomotopy_direct (X Y : TopCat.{0}) :
    Homotopy (𝟙 (ProductN X Y)) (originalNormalizedAW X Y ≫ originalNormalizedShuffle X Y) := by
  let I := productI X Y
  let P := productP X Y
  let A := actualAWChainMap X Y
  let S := actualShuffleChainMap X Y
  have hi : I ≫ P = 𝟙 (ProductN X Y) :=
    splitInclusion_projection _ _ (AD07.actual.p_idempotent (TopCat.toSSet.obj (actualProduct X Y)))
  have ht : tensorP X Y ≫ tensorI X Y = originalTensorP X Y :=
    splitProjection_inclusion _ _
  have he : originalNormalizedAW X Y ≫ originalNormalizedShuffle X Y = I ≫ A ≫ S ≫ P := by
    calc
      _ = I ≫ A ≫ (tensorP X Y ≫ tensorI X Y) ≫ S ≫ P := by
        simp only [originalNormalizedAW, originalNormalizedShuffle, I, P, A, S, Category.assoc]
      _ = I ≫ A ≫ originalTensorP X Y ≫ S ≫ P := by rw [ht]
      _ = _ := by rw [actual_shuffle_corestriction_ignores_tensorProjection]
  have h : Homotopy (𝟙 (ProductN X Y)) (I ≫ A ≫ S ≫ P) := by
    have h' := ((originalProductHomotopy X Y).compLeft I).compRight P
    simpa only [originalShAWMap, Category.comp_id, hi, Category.assoc] using h'
  exact h.trans (Homotopy.ofEq he.symm)

#print axioms projected_shuffle_kills_left_degPart
#print axioms projected_shuffle_kills_right_degPart
#print axioms actual_shuffle_corestriction_ignores_tensorProjection
#print axioms originalNormalizedProductHomotopy_direct

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
