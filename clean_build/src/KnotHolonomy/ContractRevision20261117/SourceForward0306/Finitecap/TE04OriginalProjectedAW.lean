import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalProjectedComposite

/-! Source-only CP020: original AW attacks no abstract quotient.
Its actual projected map kills the actual product degeneracy span. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
open TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

theorem originalDegeneracy_on_unit (X : TopCat.{0}) (m : ℕ) (j : Fin (m + 1))
    (s : originalSimplex X m) :
    AD07.Normalization.degeneracy (TopCat.toSSet.obj X) m j (originalUnit X s) =
      originalUnit X (selectedSimplex X s (SimplexCategory.σ j)) :=
  congrArg (fun f : rationalCoefficient ⟶ (chainComplexQ X).X (m + 1) =>
    f (ULift.up (1 : ℚ))) (AD07.Normalization.degeneracy_on_generator _ m j s)

theorem originalOrdinalSigma_repeat {m : ℕ} (j : Fin (m + 1)) :
    (SimplexCategory.σ j).toOrderHom j.castSucc = (SimplexCategory.σ j).toOrderHom j.succ := by
  apply Fin.ext
  change (j.predAbove j.castSucc).val = (j.predAbove j.succ).val
  rw [Fin.predAbove_of_le_castSucc _ _ (le_refl _),
    Fin.predAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
  simp

private theorem actual_projected_AW_cut_of_degenerate (X Y : TopCat.{0}) {m k l : ℕ}
    (h : k + l = m + 1) (j : Fin (m + 1)) (s : originalSimplex (actualProduct X Y) m) :
    originalTensorPBlock X Y k l
      (productFaceTensor X Y (selectedSimplex (actualProduct X Y) s (SimplexCategory.σ j))
        (awFrontInGrade k l h) (awBackInGrade k l h)) = 0 := by
  rw [productFaceTensor_select]
  let sx := mapOriginalSimplex (actualProductFst X Y) s
  let sy := mapOriginalSimplex (actualProductSnd X Y) s
  let f := awFrontInGrade k l h ≫ SimplexCategory.σ j
  let g := awBackInGrade k l h ≫ SimplexCategory.σ j
  change originalTensorPBlock X Y k l
    (originalUnit X (selectedSimplex X sx f) ⊗ₜ[ℚ]
      originalUnit Y (selectedSimplex Y sy g)) = 0
  change TensorProduct.map ((originalAD07P X).f k).hom ((originalAD07P Y).f l).hom
    (_ ⊗ₜ[ℚ] _) = 0
  rw [TensorProduct.map_tmul]
  by_cases hj : j.val < k
  · cases k with
    | zero => omega
    | succ k =>
      let i : Fin (k + 1) := ⟨j.val, hj⟩
      have hrep : f.toOrderHom i.castSucc = f.toOrderHom i.succ := by
        change (SimplexCategory.σ j).toOrderHom ((awFrontInGrade (k + 1) l h).toOrderHom i.castSucc) =
          (SimplexCategory.σ j).toOrderHom ((awFrontInGrade (k + 1) l h).toOrderHom i.succ)
        have a : (awFrontInGrade (k + 1) l h).toOrderHom i.castSucc = j.castSucc := Fin.ext rfl
        have b : (awFrontInGrade (k + 1) l h).toOrderHom i.succ = j.succ := Fin.ext rfl
        rw [a, b]
        exact originalOrdinalSigma_repeat j
      have hz := actualAD07_projection_kills_repeated_selector X sx i f hrep
      rw [hz, TensorProduct.zero_tmul]
  · have hk : k ≤ j.val := Nat.le_of_not_gt hj
    cases l with
    | zero =>
      have hj' := j.isLt
      omega
    | succ l =>
      let i : Fin (l + 1) := ⟨j.val - k, by have hj' := j.isLt; omega⟩
      have hrep : g.toOrderHom i.castSucc = g.toOrderHom i.succ := by
        change (SimplexCategory.σ j).toOrderHom ((awBackInGrade k (l + 1) h).toOrderHom i.castSucc) =
          (SimplexCategory.σ j).toOrderHom ((awBackInGrade k (l + 1) h).toOrderHom i.succ)
        have a : (awBackInGrade k (l + 1) h).toOrderHom i.castSucc = j.castSucc := by
          apply Fin.ext
          change k + (j.val - k) = j.val
          omega
        have b : (awBackInGrade k (l + 1) h).toOrderHom i.succ = j.succ := by
          apply Fin.ext
          change k + (j.val - k + 1) = j.val + 1
          omega
        rw [a, b]
        exact originalOrdinalSigma_repeat j
      have hz := actualAD07_projection_kills_repeated_selector Y sy i g hrep
      rw [hz, TensorProduct.tmul_zero]

private theorem project_AW_kills_degenerate_generator (X Y : TopCat.{0})
    (m : ℕ) (j : Fin (m + 1)) (s : originalSimplex (actualProduct X Y) m) :
    originalTensorPTotal X Y (m + 1)
      (awTotalMap X Y (m + 1)
        (originalUnit (actualProduct X Y) (selectedSimplex (actualProduct X Y) s (SimplexCategory.σ j)))) = 0 := by
  apply DFinsupp.ext
  intro c
  change awTotalComponent X Y (m + 1) c
    (originalTensorPTotal X Y (m + 1) (awTotalMap X Y (m + 1) _)) = 0
  rw [originalTensorPTotal_component, awTotalMap_component, awBidegreeAtGrade_original_unit]
  exact actual_projected_AW_cut_of_degenerate X Y c.property j s

theorem actual_projected_AW_kills_degeneratePart (X Y : TopCat.{0}) (n : ℕ)
    (z : (chainComplexQ (actualProduct X Y)).X n)
    (hz : z ∈ AD07.Normalization.degeneratePart (TopCat.toSSet.obj (actualProduct X Y)) n) :
    originalTensorPTotal X Y n (awTotalMap X Y n z) = 0 := by
  cases n with
  | zero =>
    have h : z = 0 := hz
    simp [h]
  | succ m =>
    let W := actualProduct X Y
    let U := TopCat.toSSet.obj W
    change z ∈ ⨆ j : Fin (m + 1), LinearMap.range (AD07.Normalization.degeneracy U m j).hom at hz
    refine Submodule.iSup_induction _ (motive := fun v => originalTensorPTotal X Y (m + 1)
      (awTotalMap X Y (m + 1) v) = 0) hz ?_ ?_ ?_
    · intro j v hv
      rcases hv with ⟨u, rfl⟩
      let L : (chainComplexQ W).X m ⟶ awTotal X Y (m + 1) :=
        (AD07.Normalization.degeneracy U m j ≫ awTotalMap X Y (m + 1)) ≫
          originalTensorPTotal X Y (m + 1)
      have h : L = 0 := shuffleOriginalChainHom_ext_units W m (f := L) (g := 0) (by
        intro s
        change originalTensorPTotal X Y (m + 1) (awTotalMap X Y (m + 1)
          (AD07.Normalization.degeneracy U m j (originalUnit W s))) = 0
        rw [originalDegeneracy_on_unit W m j]
        exact project_AW_kills_degenerate_generator X Y m j s)
      exact congrArg (fun M : (chainComplexQ W).X m ⟶ awTotal X Y (m + 1) => M u) h
    · simp
    · intro a b ha hb
      simp [map_add, ha, hb]

#print axioms actual_projected_AW_kills_degeneratePart

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
