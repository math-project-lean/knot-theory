import TE03PureShufflePairSelect
import TE03PureShuffleOriginalChainPush

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory Convexity
open scoped Simplicial TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- Apply the actual singular simplicial map in a fixed original degree. -/
abbrev mapOriginalSimplex {X X' : TopCat.{0}} (f : X ⟶ X') {n : ℕ}
    (s : originalSimplex X n) : originalSimplex X' n :=
  originalSimplexPush f s

theorem mapOriginalSimplex_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {n : ℕ} (s : originalSimplex X n) :
    mapOriginalSimplex (f ≫ g) s = mapOriginalSimplex g (mapOriginalSimplex f s) :=
  congrArg (fun u : TopCat.toSSet.obj X ⟶ TopCat.toSSet.obj Z =>
    u.app (Opposite.op ⦋n⦌) s) (TopCat.toSSet.map_comp f g)

theorem mapOriginalSimplex_id (X : TopCat.{0}) {n : ℕ} (s : originalSimplex X n) :
    mapOriginalSimplex (𝟙 X) s = s := by
  simp [mapOriginalSimplex, originalSimplexPush]

theorem mapOriginalSimplex_select {X X' : TopCat.{0}} (f : X ⟶ X')
    {r n : ℕ} (s : originalSimplex X n) (u : ⦋r⦌ ⟶ ⦋n⦌) :
    mapOriginalSimplex f (selectedSimplex X s u) =
      selectedSimplex X' (mapOriginalSimplex f s) u :=
  congrArg (fun k => k s) ((TopCat.toSSet.map f).naturality u.op)

/-- The actual continuous product map on the literal product carrier. -/
def actualProductMap {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') :
    actualProduct X Y ⟶ actualProduct X' Y' :=
  TopCat.ofHom ((actualProductFst X Y ≫ f).hom.prodMk (actualProductSnd X Y ≫ g).hom)

theorem actualProductMap_fst {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') :
    actualProductMap f g ≫ actualProductFst X' Y' = actualProductFst X Y ≫ f := by
  apply TopCat.ext
  intro z
  rfl

theorem actualProductMap_snd {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') :
    actualProductMap f g ≫ actualProductSnd X' Y' = actualProductSnd X Y ≫ g := by
  apply TopCat.ext
  intro z
  rfl

theorem actualProductMap_apply {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    (z : actualProduct X Y) :
    actualProductMap f g z = (f z.1, g z.2) :=
  rfl

theorem mapOriginalSimplex_coordinates_apply {X X' : TopCat.{0}} (f : X ⟶ X')
    {n : ℕ} (s : originalSimplex X n) (x : StdSimplex ℝ (Fin (n + 1))) :
    (TopCat.toSSetObjEquiv X' (Opposite.op ⦋n⦌) (mapOriginalSimplex f s)) x =
      f ((TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌) s) x) :=
  rfl

/-- Literal simplex pairing commutes with the actual factor maps. -/
theorem pairOriginalSimplex_map {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    {n : ℕ} (a : originalSimplex X n) (b : originalSimplex Y n) :
    mapOriginalSimplex (actualProductMap f g) (pairOriginalSimplex X Y a b) =
      pairOriginalSimplex X' Y' (mapOriginalSimplex f a) (mapOriginalSimplex g b) := by
  apply (TopCat.toSSetObjEquiv (actualProduct X' Y') (Opposite.op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro x
  have hx := mapOriginalSimplex_coordinates_apply f a x
  have hy := mapOriginalSimplex_coordinates_apply g b x
  have hPair := congrArg
    (fun k : ContinuousMap (StdSimplex ℝ (Fin (n + 1))) (actualProduct X Y) => k x)
    (pairOriginalSimplex_coordinates X Y a b)
  have hPair' := congrArg
    (fun k : ContinuousMap (StdSimplex ℝ (Fin (n + 1))) (actualProduct X' Y') => k x)
    (pairOriginalSimplex_coordinates X' Y' (mapOriginalSimplex f a) (mapOriginalSimplex g b))
  calc
    _ = actualProductMap f g
        ((TopCat.toSSetObjEquiv (actualProduct X Y) (Opposite.op ⦋n⦌)
          (pairOriginalSimplex X Y a b)) x) :=
      mapOriginalSimplex_coordinates_apply (actualProductMap f g) (pairOriginalSimplex X Y a b) x
    _ = actualProductMap f g
        ((TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌) a) x,
          (TopCat.toSSetObjEquiv Y (Opposite.op ⦋n⦌) b) x) :=
      congrArg (fun z : actualProduct X Y => actualProductMap f g z) hPair
    _ = (f ((TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌) a) x),
         g ((TopCat.toSSetObjEquiv Y (Opposite.op ⦋n⦌) b) x)) :=
      actualProductMap_apply f g _
    _ = ((TopCat.toSSetObjEquiv X' (Opposite.op ⦋n⦌) (mapOriginalSimplex f a)) x,
         (TopCat.toSSetObjEquiv Y' (Opposite.op ⦋n⦌) (mapOriginalSimplex g b)) x) :=
      congrArg₂ Prod.mk hx.symm hy.symm
    _ = _ := hPair'.symm

theorem productFst_selected_map {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    {r n : ℕ} (s : originalSimplex (actualProduct X Y) n) (u : ⦋r⦌ ⟶ ⦋n⦌) :
    selectedSimplex X'
        (mapOriginalSimplex (actualProductFst X' Y') (mapOriginalSimplex (actualProductMap f g) s)) u =
      mapOriginalSimplex f (selectedSimplex X (mapOriginalSimplex (actualProductFst X Y) s) u) := by
  rw [← mapOriginalSimplex_comp (actualProductMap f g) (actualProductFst X' Y') s,
    actualProductMap_fst, mapOriginalSimplex_comp, mapOriginalSimplex_select]

theorem productSnd_selected_map {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    {r n : ℕ} (s : originalSimplex (actualProduct X Y) n) (u : ⦋r⦌ ⟶ ⦋n⦌) :
    selectedSimplex Y'
        (mapOriginalSimplex (actualProductSnd X' Y') (mapOriginalSimplex (actualProductMap f g) s)) u =
      mapOriginalSimplex g (selectedSimplex Y (mapOriginalSimplex (actualProductSnd X Y) s) u) := by
  rw [← mapOriginalSimplex_comp (actualProductMap f g) (actualProductSnd X' Y') s,
    actualProductMap_snd, mapOriginalSimplex_comp, mapOriginalSimplex_select]

/-- The two AW factors on the mapped product simplex are actual units
on the two mapped factor restrictions. -/
theorem productFaceTensor_map_originalUnits {X X' Y Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') {r t n : ℕ}
    (s : originalSimplex (actualProduct X Y) n) (a : ⦋r⦌ ⟶ ⦋n⦌) (b : ⦋t⦌ ⟶ ⦋n⦌) :
    productFaceTensor X' Y' (mapOriginalSimplex (actualProductMap f g) s) a b =
      originalUnit X' (mapOriginalSimplex f
        (selectedSimplex X (mapOriginalSimplex (actualProductFst X Y) s) a)) ⊗ₜ[ℚ]
      originalUnit Y' (mapOriginalSimplex g
        (selectedSimplex Y (mapOriginalSimplex (actualProductSnd X Y) s) b)) := by
  change originalUnit X' (selectedSimplex X'
      (mapOriginalSimplex (actualProductFst X' Y') (mapOriginalSimplex (actualProductMap f g) s)) a) ⊗ₜ[ℚ]
    originalUnit Y' (selectedSimplex Y'
      (mapOriginalSimplex (actualProductSnd X' Y') (mapOriginalSimplex (actualProductMap f g) s)) b) = _
  rw [productFst_selected_map f g s a, productSnd_selected_map f g s b]

/-- Each actual shuffle word preserves the two factor maps, before
putting simplices into rational chains or summing with signs. -/
theorem shuffleSimplex_map {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    {p q : ℕ} (a : originalSimplex X p) (b : originalSimplex Y q) (w : ShuffleWord p q) :
    mapOriginalSimplex (actualProductMap f g) (shuffleSimplex X Y a b w) =
      shuffleSimplex X' Y' (mapOriginalSimplex f a) (mapOriginalSimplex g b) w := by
  simp only [shuffleSimplex, pairOriginalSimplex_map, mapOriginalSimplex_select]

abbrev actualSubspace (X : TopCat.{0}) (A : Set X) : TopCat.{0} :=
  originalSubspaceTop X A

abbrev actualSubspaceInclusion (X : TopCat.{0}) (A : Set X) : actualSubspace X A ⟶ X :=
  originalSubspaceInclusion X A

/-- Shuffle source in the actual left product piece A × Y. -/
theorem shuffleSimplex_leftSubspace (X Y : TopCat.{0}) (A : Set X)
    {p q : ℕ} (a : originalSimplex (actualSubspace X A) p)
    (b : originalSimplex Y q) (w : ShuffleWord p q) :
    shuffleSimplex X Y (mapOriginalSimplex (actualSubspaceInclusion X A) a) b w =
      mapOriginalSimplex (actualProductMap (actualSubspaceInclusion X A) (𝟙 Y))
        (shuffleSimplex (actualSubspace X A) Y a b w) := by
  rw [shuffleSimplex_map, mapOriginalSimplex_id]

/-- Shuffle source in the actual right product piece X × B. -/
theorem shuffleSimplex_rightSubspace (X Y : TopCat.{0}) (B : Set Y)
    {p q : ℕ} (a : originalSimplex X p)
    (b : originalSimplex (actualSubspace Y B) q) (w : ShuffleWord p q) :
    shuffleSimplex X Y a (mapOriginalSimplex (actualSubspaceInclusion Y B) b) w =
      mapOriginalSimplex (actualProductMap (𝟙 X) (actualSubspaceInclusion Y B))
        (shuffleSimplex X (actualSubspace Y B) a b w) := by
  rw [shuffleSimplex_map, mapOriginalSimplex_id]

#print axioms productFaceTensor_map_originalUnits
#print axioms shuffleSimplex_map
#print axioms shuffleSimplex_leftSubspace
#print axioms shuffleSimplex_rightSubspace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
