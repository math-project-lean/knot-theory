import TE03PureShuffleProductSupport
import TE03PureShuffleTensorUnitExt

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- Tensor the two actual original rational singular pushforwards. -/
def originalTensorPush {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    (p q : ℕ) : awTarget X Y p q ⟶ awTarget X' Y' p q :=
  ModuleCat.ofHom (TensorProduct.map ((originalChainPush f).f p).hom
    ((originalChainPush g).f q).hom)

theorem originalTensorPush_units {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    {p q : ℕ} (a : originalSimplex X p) (b : originalSimplex Y q) :
    originalTensorPush f g p q (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b) =
      originalUnit X' (originalSimplexPush f a) ⊗ₜ[ℚ] originalUnit Y' (originalSimplexPush g b) := by
  change TensorProduct.map ((originalChainPush f).f p).hom ((originalChainPush g).f q).hom
    (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b) = _
  rw [TensorProduct.map_tmul, originalChainPush_unit f a, originalChainPush_unit g b]

/-- Commutation for the two actual affine restrictions of an
original mapped product simplex, before selecting the AW split. -/
theorem productFaceTensor_push {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    {r t n : ℕ} (s : originalSimplex (actualProduct X Y) n)
    (a : ⦋r⦌ ⟶ ⦋n⦌) (b : ⦋t⦌ ⟶ ⦋n⦌) :
    productFaceTensor X' Y' (originalSimplexPush (actualProductMap f g) s) a b =
      originalTensorPush f g r t (productFaceTensor X Y s a b) := by
  exact (productFaceTensor_map_originalUnits f g s a b).trans
    (originalTensorPush_units f g
      (selectedSimplex X (originalSimplexPush (actualProductFst X Y) s) a)
      (selectedSimplex Y (originalSimplexPush (actualProductSnd X Y) s) b)).symm

/-- The genuine original bidegree AW map commutes with factorwise
pushforward on one original rational singular unit. -/
theorem actualAWBidegree_naturality_unit {X X' Y Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (p q : ℕ)
    (s : originalSimplex (actualProduct X Y) (p + q)) :
    actualAWBidegree X' Y' p q
        ((originalChainPush (actualProductMap f g)).f (p + q)
          (originalUnit (actualProduct X Y) s)) =
      originalTensorPush f g p q (actualAWBidegree X Y p q (originalUnit (actualProduct X Y) s)) := by
  let s' := originalSimplexPush (actualProductMap f g) s
  have hsource : actualAWBidegree X Y p q (originalUnit (actualProduct X Y) s) =
      productFaceTensor X Y s (awFront p q) (awBack p q) :=
    actualAWBidegree_original_unit X Y p q s
  have htarget : actualAWBidegree X' Y' p q (originalUnit (actualProduct X' Y') s') =
      productFaceTensor X' Y' s' (awFront p q) (awBack p q) :=
    actualAWBidegree_original_unit X' Y' p q s'
  rw [originalChainPush_unit (actualProductMap f g) s]
  change actualAWBidegree X' Y' p q (originalUnit (actualProduct X' Y') s') = _
  rw [hsource, htarget]
  exact productFaceTensor_push f g s (awFront p q) (awBack p q)

/-- Exact bidegree naturality on the complete original rational
chains, obtained from extensionality on their actual units. -/
theorem actualAWBidegree_naturality {X X' Y Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (p q : ℕ) :
    (originalChainPush (actualProductMap f g)).f (p + q) ≫ actualAWBidegree X' Y' p q =
      actualAWBidegree X Y p q ≫ originalTensorPush f g p q := by
  apply shuffleOriginalChainHom_ext_units (actualProduct X Y) (p + q)
  intro s
  exact actualAWBidegree_naturality_unit f g p q s

#print axioms originalTensorPush_units
#print axioms productFaceTensor_push
#print axioms actualAWBidegree_naturality
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
