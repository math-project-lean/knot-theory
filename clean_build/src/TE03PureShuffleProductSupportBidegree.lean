import TE03PureAWProductSupportBidegree

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- The complete original signed shuffle sum commutes with postcomposition;
the word set and the actual integer signs do not change. -/
theorem shuffleAtUnits_chainPush {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    {p q : ℕ} (a : originalSimplex X p) (b : originalSimplex Y q) :
    (originalChainPush (actualProductMap f g)).f (p+q) (shuffleAtUnits X Y a b) =
      shuffleAtUnits X' Y' (originalSimplexPush f a) (originalSimplexPush g b) := by
  classical
  let F := ((originalChainPush (actualProductMap f g)).f (p+q)).hom
  change F (∑ w : ShuffleWord p q,
    shuffleSign w • originalUnit (actualProduct X Y) (shuffleSimplex X Y a b w)) = _
  unfold shuffleAtUnits
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_zsmul]
  apply congrArg (fun z : (chainComplexQ (actualProduct X' Y')).X (p+q) => shuffleSign w • z)
  exact (originalChainPush_unit (actualProductMap f g) (shuffleSimplex X Y a b w)).trans
    (congrArg (originalUnit (actualProduct X' Y')) (shuffleSimplex_map f g a b w))

/-- Naturality of the checked original tensor map on all actual rational
tensors in a bidegree, retaining the same singular complex. -/
theorem actualShuffleBidegree_chainPush {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y')
    (p q : ℕ) :
    actualShuffleBidegree X Y p q ≫ (originalChainPush (actualProductMap f g)).f (p+q) =
      originalTensorPush f g p q ≫ actualShuffleBidegree X' Y' p q := by
  apply shuffleOriginalTensorHom_ext_units X Y p q
  intro a b
  change (originalChainPush (actualProductMap f g)).f (p+q)
    (actualShuffleBidegree X Y p q (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)) =
    actualShuffleBidegree X' Y' p q
      (originalTensorPush f g p q (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b))
  rw [actualShuffleBidegree_original_units, originalTensorPush_units,
    actualShuffleBidegree_original_units]
  exact shuffleAtUnits_chainPush f g a b

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
