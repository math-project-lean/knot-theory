import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCartesianCoefficients

/-! Differentiability-checked actual native connection rules for the moving coframe conversion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

theorem nativeTubeCoveredDerivative_add (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f g : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, HilbertSU2) f x)
    (hg : MDifferentiableAt sourceModel 𝓘(ℝ, HilbertSU2) g x) (i : Fin 3) :
    nativeTubeCoveredDerivative K n A hA (f + g) x i =
      nativeTubeCoveredDerivative K n A hA f x i + nativeTubeCoveredDerivative K n A hA g x i := by
  unfold nativeTubeCoveredDerivative
  simp only [hilbertNativeAdjointConnection_apply, mvfderiv_add hf hg, Pi.add_apply, add_apply, map_add]
  abel

theorem nativeTubeCoveredDerivative_sub (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f g : nativeTubeSourceOpen K → HilbertSU2) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, HilbertSU2) f x)
    (hg : MDifferentiableAt sourceModel 𝓘(ℝ, HilbertSU2) g x) (i : Fin 3) :
    nativeTubeCoveredDerivative K n A hA (f - g) x i =
      nativeTubeCoveredDerivative K n A hA f x i - nativeTubeCoveredDerivative K n A hA g x i := by
  unfold nativeTubeCoveredDerivative
  simp only [hilbertNativeAdjointConnection_apply, mvfderiv_sub hf hg, Pi.sub_apply, sub_apply, map_sub]
  abel

/-- The real coefficient derivative is explicit, and both differentiability premises are retained. -/
theorem nativeTubeCoveredDerivative_smul (K : Representative) (n : ℕ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f : nativeTubeSourceOpen K → ℝ) (g : nativeTubeSourceOpen K → HilbertSU2)
    (x : nativeTubeSourceOpen K) (hf : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt sourceModel 𝓘(ℝ, HilbertSU2) g x) (i : Fin 3) :
    nativeTubeCoveredDerivative K n A hA (f • g) x i =
      f x • nativeTubeCoveredDerivative K n A hA g x i +
      mvfderiv sourceModel f x (nativeTubeSourceConeFrame K 1 x i) • g x := by
  unfold nativeTubeCoveredDerivative
  simp only [hilbertNativeAdjointConnection_apply, mvfderiv_smul hf hg, Pi.smul_apply',
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_smul, smul_add]
  abel

end KnotHolonomy.Dots.Development.SphereIntegration
