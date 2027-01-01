import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductRecipe

/-! Source-only exact naturality of the universal original K operator,
plus the literal face square for the realize-and-push recurrence. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Convexity
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
open TE03.PureAW
open AD07.UniversalSingular
open KnotHolonomy.Topology.SingularLoopClass

def actualTopologicalSelector {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    standardTop m ⟶ standardTop n :=
  realization (standardTop n) m (selectedSimplex (standardTop n) (identitySimplex n) α)

theorem actualTopologicalSelector_apply {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (z : StdSimplex ℝ (Fin (m + 1))) :
    actualTopologicalSelector α z = (SimplexCategory.toTop.{0}.map α (ULift.up z)).down := by
  exact selectedSimplex_coordinates_apply (standardTop n) (identitySimplex n) α z

theorem realization_original_select (X : TopCat.{0}) {m n : ℕ} (s : originalSimplex X n)
    (α : ⦋m⦌ ⟶ ⦋n⦌) :
    realization X m (selectedSimplex X s α) = actualTopologicalSelector α ≫ realization X n s := by
  apply TopCat.ext
  intro z
  change (TopCat.toSSetObjEquiv X (Opposite.op ⦋m⦌) (selectedSimplex X s α)) z =
    (TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌) s) (actualTopologicalSelector α z)
  exact (selectedSimplex_coordinates_apply X s α z).trans
    (congrArg (fun y : StdSimplex ℝ (Fin (n + 1)) =>
      (TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌) s) y)
      (actualTopologicalSelector_apply α z).symm)

theorem realization_original_map {X Y : TopCat.{0}} (f : X ⟶ Y)
    {n : ℕ} (s : originalSimplex X n) :
    realization Y n (mapOriginalSimplex f s) = realization X n s ≫ f := by
  apply TopCat.ext
  intro z
  exact mapOriginalSimplex_coordinates_apply f s z

theorem actualProductMap_original_comp {X Y X' Y' X'' Y'' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    actualProductMap f g ≫ actualProductMap f' g' =
      actualProductMap (f ≫ f') (g ≫ g') := by
  apply TopCat.ext
  intro z
  rfl

theorem realizedCoordinatePair_select (X Y : TopCat.{0}) {m n : ℕ}
    (s : originalSimplex (actualProduct X Y) n) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    realizedCoordinatePair X Y m (selectedSimplex (actualProduct X Y) s α) =
      actualProductMap (actualTopologicalSelector α) (actualTopologicalSelector α) ≫
        realizedCoordinatePair X Y n s := by
  unfold realizedCoordinatePair
  simp only [productFst_select, productSnd_select, realization_original_select,
    actualProductMap_original_comp] <;> rfl

theorem realizedCoordinatePair_map {X Y X' Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) (s : originalSimplex (actualProduct X Y) n) :
    realizedCoordinatePair X' Y' n (mapOriginalSimplex (actualProductMap f g) s) =
      realizedCoordinatePair X Y n s ≫ actualProductMap f g := by
  change actualProductMap
      (realization X' n (mapOriginalSimplex (actualProductFst X' Y')
        (mapOriginalSimplex (actualProductMap f g) s)))
      (realization Y' n (mapOriginalSimplex (actualProductSnd X' Y')
        (mapOriginalSimplex (actualProductMap f g) s))) =
    realizedCoordinatePair X Y n s ≫ actualProductMap f g
  rw [← mapOriginalSimplex_comp (actualProductMap f g) (actualProductFst X' Y'),
    ← mapOriginalSimplex_comp (actualProductMap f g) (actualProductSnd X' Y'),
    actualProductMap_fst, actualProductMap_snd,
    mapOriginalSimplex_comp (actualProductFst X Y) f,
    mapOriginalSimplex_comp (actualProductSnd X Y) g]
  rw [realization_original_map f (mapOriginalSimplex (actualProductFst X Y) s),
    realization_original_map g (mapOriginalSimplex (actualProductSnd X Y) s)]
  exact (actualProductMap_original_comp _ _ f g).symm

theorem originalChainPush_comp_f {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (originalChainPush (f ≫ g)).f n = (originalChainPush f).f n ≫ (originalChainPush g).f n := by
  apply shuffleOriginalChainHom_ext_units
  intro a
  change (originalChainPush (f ≫ g)).f n (originalUnit X a) =
    (originalChainPush g).f n ((originalChainPush f).f n (originalUnit X a))
  simp only [originalChainPush_unit, ← mapOriginalSimplex_comp f g]

theorem originalKAdj_natural {X Y X' Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    (originalChainPush (actualProductMap f g)).f n ≫ originalKAdj X' Y' n =
      originalKAdj X Y n ≫ (originalChainPush (actualProductMap f g)).f (n + 1) := by
  apply shuffleOriginalChainHom_ext_units
  intro a
  change originalKAdj X' Y' n
      ((originalChainPush (actualProductMap f g)).f n (originalUnit (actualProduct X Y) a)) =
    (originalChainPush (actualProductMap f g)).f (n + 1)
      (originalKAdj X Y n (originalUnit (actualProduct X Y) a))
  rw [originalChainPush_unit, originalKAdj_unit, originalKAdj_unit]
  change (originalChainPush (realizedCoordinatePair X' Y' n
      (mapOriginalSimplex (actualProductMap f g) a))).f (n + 1) (actualUniversalKChain n) = _
  rw [realizedCoordinatePair_map, originalChainPush_comp_f] <;> rfl

#print axioms realizedCoordinatePair_select
#print axioms originalKAdj_natural

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
