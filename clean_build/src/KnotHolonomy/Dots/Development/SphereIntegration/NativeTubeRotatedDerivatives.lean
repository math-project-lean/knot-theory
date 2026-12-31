import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoveredLeibniz

/-! Actual derivatives of the rotated one-form coefficients, with every moving-frame term retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

/-- Actual derivative of the first Cartesian coefficient, including both scalar rotation derivatives. -/
theorem nativeTubeCoveredDerivative_cartesian_one (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (α : ConeSmoothOneForm K HilbertSU2) (x : nativeTubeSourceOpen K) (i : Fin 3) :
    nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 1) x i =
      nativeTubeRotation K 0 x • nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 1) x i -
      nativeTubeRotation K 1 x • nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 2) x i +
      mvfderiv sourceModel (nativeTubeRotation K 0) x (nativeTubeSourceConeFrame K 1 x i) • nativeTubeCoveredCoefficient K n α 1 x -
      mvfderiv sourceModel (nativeTubeRotation K 1) x (nativeTubeSourceConeFrame K 1 x i) • nativeTubeCoveredCoefficient K n α 2 x := by
  have hq (j : Fin 2) := (nativeTubeRotation_contMDiff K j).mdifferentiable (by simp) x
  have ha (j : Fin 3) := (nativeTubeCoveredCoefficient_contMDiff K hn α j).mdifferentiable (by simp) x
  have he : nativeTubeCoveredCartesianCoefficient K n α 1 =
      nativeTubeRotation K 0 • nativeTubeCoveredCoefficient K n α 1 -
      nativeTubeRotation K 1 • nativeTubeCoveredCoefficient K n α 2 := by
    funext y
    exact nativeTubeCoveredCartesianCoefficient_one K n α y
  rw [he, nativeTubeCoveredDerivative_sub K n A hA _ _ x ((hq 0).smul (ha 1)) ((hq 1).smul (ha 2)) i,
    nativeTubeCoveredDerivative_smul K n A hA _ _ x (hq 0) (ha 1),
    nativeTubeCoveredDerivative_smul K n A hA _ _ x (hq 1) (ha 2)]
  abel

/-- Actual derivative of the second Cartesian coefficient in the same positive orientation. -/
theorem nativeTubeCoveredDerivative_cartesian_two (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (α : ConeSmoothOneForm K HilbertSU2) (x : nativeTubeSourceOpen K) (i : Fin 3) :
    nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 2) x i =
      nativeTubeRotation K 1 x • nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 1) x i +
      nativeTubeRotation K 0 x • nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 2) x i +
      mvfderiv sourceModel (nativeTubeRotation K 1) x (nativeTubeSourceConeFrame K 1 x i) • nativeTubeCoveredCoefficient K n α 1 x +
      mvfderiv sourceModel (nativeTubeRotation K 0) x (nativeTubeSourceConeFrame K 1 x i) • nativeTubeCoveredCoefficient K n α 2 x := by
  have hq (j : Fin 2) := (nativeTubeRotation_contMDiff K j).mdifferentiable (by simp) x
  have ha (j : Fin 3) := (nativeTubeCoveredCoefficient_contMDiff K hn α j).mdifferentiable (by simp) x
  have he : nativeTubeCoveredCartesianCoefficient K n α 2 =
      nativeTubeRotation K 1 • nativeTubeCoveredCoefficient K n α 1 +
      nativeTubeRotation K 0 • nativeTubeCoveredCoefficient K n α 2 := by
    funext y
    exact nativeTubeCoveredCartesianCoefficient_two K n α y
  rw [he, nativeTubeCoveredDerivative_add K n A hA _ _ x ((hq 1).smul (ha 1)) ((hq 0).smul (ha 2)) i,
    nativeTubeCoveredDerivative_smul K n A hA _ _ x (hq 1) (ha 1),
    nativeTubeCoveredDerivative_smul K n A hA _ _ x (hq 0) (ha 2)]
  abel

end KnotHolonomy.Dots.Development.SphereIntegration
