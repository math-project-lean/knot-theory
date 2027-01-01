import TE03PureShuffleTensor

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- Reindex the original staircase simplex by its proven total degree.
The simplex and its literal product carrier are otherwise unchanged. -/
def shuffleSimplexInGrade (X Y : TopCat.{0}) {p q m : ℕ}
    (e : p+q = m) (a : originalSimplex X p) (b : originalSimplex Y q)
    (w : ShuffleWord p q) : originalSimplex (actualProduct X Y) m :=
  cast (congrArg (originalSimplex (actualProduct X Y)) e)
    (shuffleSimplex X Y a b w)

theorem originalUnitBoundaryInGrade (Z : TopCat.{0}) {m k : ℕ}
    (e : m = k+1) (s : originalSimplex Z m) :
    (chainComplexQ Z).d (k+1) k
        ((eqToHom (congrArg (chainComplexQ Z).X e)) (originalUnit Z s)) =
      ∑ i : Fin (k+2), ((-1:ℤ)^i.val) •
        originalUnit Z
          (selectedSimplex Z (cast (congrArg (originalSimplex Z) e) s)
            (SimplexCategory.δ i)) := by
  subst m
  rw [eqToHom_refl]
  exact originalUnitBoundary Z k s

/-- Expand the ordinary boundary of the actual signed shuffle on the
two original unit generators, without identifying or canceling any
staircase terms. The only transport is the input grade p+q = k+1. -/
theorem actualShuffleBidegree_boundary_original_units (X Y : TopCat.{0})
    {p q k : ℕ} (e : p+q = k+1)
    (a : originalSimplex X p) (b : originalSimplex Y q) :
    (chainComplexQ (actualProduct X Y)).d (k+1) k
        ((eqToHom (congrArg (chainComplexQ (actualProduct X Y)).X e))
          (actualShuffleBidegree X Y p q (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b))) =
      ∑ w : ShuffleWord p q, shuffleSign w •
        ∑ i : Fin (k+2), ((-1:ℤ)^i.val) •
          originalUnit (actualProduct X Y)
            (selectedSimplex (actualProduct X Y) (shuffleSimplexInGrade X Y e a b w)
              (SimplexCategory.δ i)) := by
  classical
  rw [actualShuffleBidegree_original_units]
  unfold shuffleAtUnits
  change ((eqToHom (congrArg (chainComplexQ (actualProduct X Y)).X e)) ≫
    (chainComplexQ (actualProduct X Y)).d (k+1) k).hom _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_zsmul]
  exact congrArg
    (fun z : (chainComplexQ (actualProduct X Y)).X k => shuffleSign w • z)
    (originalUnitBoundaryInGrade (actualProduct X Y) e (shuffleSimplex X Y a b w))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
