import TE03PureAWBidegree

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

def originalUnit (X : TopCat.{0}) {n : ℕ} (s : originalSimplex X n) :
    (chainComplexQ X).X n :=
  ((TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient) s) (ULift.up (1:ℚ))

def selectedSimplex (X : TopCat.{0}) {r n : ℕ}
    (s : originalSimplex X n) (f : ⦋r⦌ ⟶ ⦋n⦌) : originalSimplex X r :=
  (TopCat.toSSet.obj X).map f.op s

theorem selectedSimplex_comp (X : TopCat.{0}) {r k n : ℕ}
    (s : originalSimplex X n) (a : ⦋r⦌ ⟶ ⦋k⦌) (b : ⦋k⦌ ⟶ ⦋n⦌) :
    selectedSimplex X (selectedSimplex X s b) a = selectedSimplex X s (a ≫ b) := by
  exact (congrArg (fun f => f s) ((TopCat.toSSet.obj X).map_comp b.op a.op)).symm

theorem originalFaceGenerator_select (X : TopCat.{0}) {r k n : ℕ}
    (s : originalSimplex X n) (a : ⦋r⦌ ⟶ ⦋k⦌) (b : ⦋k⦌ ⟶ ⦋n⦌) :
    originalFaceGenerator X (selectedSimplex X s b) a =
      originalFaceGenerator X s (a ≫ b) := by
  change originalUnit X (selectedSimplex X (selectedSimplex X s b) a) =
    originalUnit X (selectedSimplex X s (a ≫ b))
  rw [selectedSimplex_comp]

theorem productFst_select (X Y : TopCat.{0}) {r n : ℕ}
    (s : originalSimplex (actualProduct X Y) n) (f : ⦋r⦌ ⟶ ⦋n⦌) :
    (TopCat.toSSet.map (actualProductFst X Y)).app (Opposite.op ⦋r⦌)
        (selectedSimplex (actualProduct X Y) s f) =
      selectedSimplex X
        ((TopCat.toSSet.map (actualProductFst X Y)).app (Opposite.op ⦋n⦌) s) f :=
  congrArg (fun g => g s) ((TopCat.toSSet.map (actualProductFst X Y)).naturality f.op)

theorem productSnd_select (X Y : TopCat.{0}) {r n : ℕ}
    (s : originalSimplex (actualProduct X Y) n) (f : ⦋r⦌ ⟶ ⦋n⦌) :
    (TopCat.toSSet.map (actualProductSnd X Y)).app (Opposite.op ⦋r⦌)
        (selectedSimplex (actualProduct X Y) s f) =
      selectedSimplex Y
        ((TopCat.toSSet.map (actualProductSnd X Y)).app (Opposite.op ⦋n⦌) s) f :=
  congrArg (fun g => g s) ((TopCat.toSSet.map (actualProductSnd X Y)).naturality f.op)

theorem productFaceTensor_select (X Y : TopCat.{0}) {r t k n : ℕ}
    (s : originalSimplex (actualProduct X Y) n) (f : ⦋k⦌ ⟶ ⦋n⦌)
    (a : ⦋r⦌ ⟶ ⦋k⦌) (b : ⦋t⦌ ⟶ ⦋k⦌) :
    productFaceTensor X Y (selectedSimplex (actualProduct X Y) s f) a b =
      productFaceTensor X Y s (a ≫ f) (b ≫ f) := by
  simp only [productFaceTensor, originalFaceTensor, productFst_select, productSnd_select,
    originalFaceGenerator_select]

/-- The literal differential of the original unnormalized rational
chain complex, evaluated on its actual unit basis. -/
theorem originalUnitBoundary (X : TopCat.{0}) (k : ℕ) (s : originalSimplex X (k+1)) :
    (chainComplexQ X).d (k+1) k (originalUnit X s) =
      ∑ i : Fin (k+2), ((-1:ℤ)^i.val) • originalUnit X (selectedSimplex X s (SimplexCategory.δ i)) := by
  change (((TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient) s) ≫
    ((TopCat.toSSet.obj X).chainComplex rationalCoefficient).d (k+1) k) (ULift.up (1:ℚ)) = _
  rw [SSet.ιChainComplex_d]
  simp [originalUnit, selectedSimplex, SimplicialObject.δ]

#print axioms originalUnitBoundary
#print axioms productFaceTensor_select
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
