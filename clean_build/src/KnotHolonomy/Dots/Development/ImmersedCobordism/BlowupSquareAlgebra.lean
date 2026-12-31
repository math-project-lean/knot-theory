import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupWedgeSquares

/-! # Literal oriented-frame algebra for the actual compact two-form square -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def complexPairStandardFrame : Fin 4 → ℂ × ℂ := ![(1,0),(Complex.I,0),(0,1),(0,Complex.I)]

theorem complexPairRealBasis_standard : (complexPairRealBasis : Fin 4 → ℂ × ℂ) = complexPairStandardFrame := by
  funext i
  apply complexFour.injective
  change complexFour (complexCoordinates ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i)) = complexFour (complexPairStandardFrame i)
  rw [complexFour_complexCoordinates]
  exact (congrFun complexFour_standard_basis i).symm

def complexPairHorizontalArea : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  exceptionalComplexArea.compContinuousLinearMap (ContinuousLinearMap.fst ℝ ℂ ℂ)

theorem complexPairHorizontalArea_apply (v : Fin 2 → ℂ × ℂ) :
    complexPairHorizontalArea v = (v 0).1.re * (v 1).1.im - (v 0).1.im * (v 1).1.re := by
  rw [complexPairHorizontalArea, ContinuousAlternatingMap.compContinuousLinearMap_apply, exceptionalComplexArea_apply]
  rfl

/-- The coefficient is the actual six-shuffle exterior product, including its factor two. -/
theorem realTwoFormWedge_horizontal_square (a b : (ℂ × ℂ) →L[ℝ] ℝ) (c : ℝ) :
    realTwoFormWedge (realCovectorWedge a b + c • complexPairHorizontalArea)
      (realCovectorWedge a b + c • complexPairHorizontalArea) complexPairRealBasis =
      2 * c * (a (0,1) * b (0,Complex.I) - b (0,1) * a (0,Complex.I)) := by
  rw [complexPairRealBasis_standard, realTwoFormWedge_self]
  simp [complexPairStandardFrame, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    realCovectorWedge_apply, complexPairHorizontalArea_apply]
  ring

end KnotHolonomy.Dots.Development.ImmersedCobordism
