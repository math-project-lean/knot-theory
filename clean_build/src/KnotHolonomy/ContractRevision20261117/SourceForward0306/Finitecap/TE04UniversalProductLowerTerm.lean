import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductNaturality

/-! Exact source-only CP007: identify the lower universal recursion term
with the already constructed K on the genuine differential of a simplex. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
open TE03.PureAW
open AD07.UniversalSingular
open KnotHolonomy.Topology.SingularLoopClass

theorem actualTopologicalSelector_identity {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    mapOriginalSimplex (actualTopologicalSelector f) (identitySimplex m) =
      selectedSimplex (standardTop n) (identitySimplex n) f :=
  identitySimplex_realization _ _ _

theorem originalUniversalRealize_postcompose_unit {a b m : ℕ}
    (f g : ⦋a⦌ ⟶ ⦋b⦌) (t : OrdinalPair a m) :
    mapOriginalSimplex (actualProductMap (actualTopologicalSelector f) (actualTopologicalSelector g))
        (realizePair t) = realizePair (t.1 ≫ f, t.2 ≫ g) := by
  unfold realizePair
  simp only [pairOriginalSimplex_map, mapOriginalSimplex_select, actualTopologicalSelector_identity,
    selectedSimplex_comp]

theorem originalUniversalRealize_postcompose {a b m : ℕ}
    (f g : ⦋a⦌ ⟶ ⦋b⦌) (z : FormalChain a m) :
    formalRealize b m (formalPostcompose f g z) =
      (originalChainPush (actualProductMap
        (actualTopologicalSelector f) (actualTopologicalSelector g))).f m (formalRealize a m z) := by
  let V := (chainComplexQ (universalTop b)).X m
  let P := (originalChainPush (actualProductMap
    (actualTopologicalSelector f) (actualTopologicalSelector g))).f m
  have h : (formalRealize b m).comp (formalPostcompose f g) =
      P.hom.comp (formalRealize a m) := by
    apply (Finsupp.lift V ℚ (OrdinalPair a m)).symm.injective
    funext t
    change ((formalRealize b m).comp (formalPostcompose f g)) (Finsupp.single t 1) =
      (P.hom.comp (formalRealize a m)) (Finsupp.single t 1)
    change formalRealize b m (formalPostcompose f g (formalUnit t)) =
      P (formalRealize a m (formalUnit t))
    rw [formalPostcompose_unit, formalRealize_unit, formalRealize_unit]
    let F : universalTop a ⟶ universalTop b :=
      actualProductMap (actualTopologicalSelector f) (actualTopologicalSelector g)
    have hp : P (originalUnit (universalTop a) (realizePair t)) =
        originalUnit (universalTop b) (mapOriginalSimplex F (realizePair t)) :=
      originalChainPush_unit F (realizePair t)
    exact (hp.trans (congrArg (originalUnit (universalTop b))
      (originalUniversalRealize_postcompose_unit f g t))).symm
  exact congrArg (fun M : FormalChain a m →ₗ[ℚ] V => M z) h

theorem originalKAdj_on_actual_boundary (X Y : TopCat.{0}) (n : ℕ)
    (s : originalSimplex (actualProduct X Y) (n + 1)) :
    originalKAdj X Y n
        ((chainComplexQ (actualProduct X Y)).d (n + 1) n (originalUnit (actualProduct X Y) s)) =
      (originalChainPush (realizedCoordinatePair X Y (n + 1) s)).f (n + 1)
        (formalRealize (n + 1) (n + 1) (formalLowerFaceSum n (formalUniversalFiller n))) := by
  rw [originalUnitBoundary, formalLowerFaceSum]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [originalKAdj_unit, originalKOnUnit, realizedCoordinatePair_select,
    originalUniversalRealize_postcompose]
  let F : universalTop n ⟶ universalTop (n + 1) :=
    actualProductMap (actualTopologicalSelector (SimplexCategory.δ i))
      (actualTopologicalSelector (SimplexCategory.δ i))
  let G := realizedCoordinatePair X Y (n + 1) s
  exact congrArg (fun H : (chainComplexQ (universalTop n)).X (n + 1) ⟶
      (chainComplexQ (actualProduct X Y)).X (n + 1) =>
    ((-1 : ℤ)^i.val) • H (actualUniversalKChain n)) (originalChainPush_comp_f F G (n + 1))

#print axioms originalUniversalRealize_postcompose
#print axioms originalKAdj_on_actual_boundary

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
