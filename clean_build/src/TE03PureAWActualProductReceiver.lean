import TE03PureAWOriginalGenerator

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

abbrev actualProduct (X Y : TopCat.{0}) : TopCat.{0} :=
  TopCat.of (Prod (X : Type) (Y : Type))

def actualProductFst (X Y : TopCat.{0}) : actualProduct X Y ⟶ X :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

def actualProductSnd (X Y : TopCat.{0}) : actualProduct X Y ⟶ Y :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

def productFaceTensor (X Y : TopCat.{0}) {r t n : ℕ}
    (s : originalSimplex (actualProduct X Y) n)
    (a : ⦋r⦌ ⟶ ⦋n⦌) (b : ⦋t⦌ ⟶ ⦋n⦌) :
    TensorProduct ℚ ((chainComplexQ X).X r) ((chainComplexQ Y).X t) :=
  originalFaceTensor X Y
    ((TopCat.toSSet.map (actualProductFst X Y)).app (Opposite.op ⦋n⦌) s)
    ((TopCat.toSSet.map (actualProductSnd X Y)).app (Opposite.op ⦋n⦌) s) a b

/-- Apply the bidegree AW splice to a single genuine (not normalized)
singular generator of the literal topological product. Each projected
restriction is inserted into the original rational chain complex. -/
theorem actualProductGeneratorSplice (X Y : TopCat.{0}) (p q : ℕ)
    (s : originalSimplex (actualProduct X Y) (p+q+1)) :
    (∑ i : Fin (p+q+2), ((-1:ℤ)^i.val) •
      productFaceTensor X Y s
        (awFront p q ≫ SimplexCategory.δ i) (awBack p q ≫ SimplexCategory.δ i)) =
    (∑ i : Fin (p+2), ((-1:ℤ)^i.val) •
      productFaceTensor X Y s
        (SimplexCategory.δ i ≫ raisedFront p q) (raisedBack p q)) +
    ((-1:ℤ)^p) • (∑ i : Fin (q+2), ((-1:ℤ)^i.val) •
      productFaceTensor X Y s
        (awFront p (q+1)) (SimplexCategory.δ i ≫ awBack p (q+1))) := by
  simpa only [productFaceTensor] using
    (originalGeneratorSplice X Y p q
      ((TopCat.toSSet.map (actualProductFst X Y)).app (Opposite.op ⦋p+q+1⦌) s)
      ((TopCat.toSSet.map (actualProductSnd X Y)).app (Opposite.op ⦋p+q+1⦌) s))

#print axioms actualProductGeneratorSplice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
