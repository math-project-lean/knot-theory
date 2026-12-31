import KnotHolonomy.Dots.Development.SingularAnalysis.NativeFourCoefficientDerivative
import KnotHolonomy.Dots.Development.SingularAnalysis.CartesianRowRotation

/-! Actual arbitrary-test deck covariance of the original covered operator,
prior to conjugating by the genuine variable SU2 killing gauge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The literal covered positive-divergence/curl operator commutes with the
actual tensor pullback under every deck root, for every differentiable input.
The true longitudinal speed is retained in the proved native frame differential. -/
theorem nativeCartesianRows_covered_deck (K : Representative) (n : ℕ) (c : Circle) (hc : c^n=1)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ,RealForm) f (nativeDeckRotation K c x)) :
    nativeCartesianRows K (nativeTubeCoveredMatrix K n A) (nativeTubeCoveredMatrix_su2 K n A hA)
      (fun y => normalFormRotation c⁻¹ (f (nativeDeckRotation K c y))) x =
    normalFormRotation c⁻¹
      (nativeCartesianRows K (nativeTubeCoveredMatrix K n A) (nativeTubeCoveredMatrix_su2 K n A hA)
        f (nativeDeckRotation K c x)) := by
  let C := nativeTubeCoveredMatrix K n A
  let hC := nativeTubeCoveredMatrix_su2 K n A hA
  let y := nativeDeckRotation K c x
  let d : Fin 3 → RealForm := fun i => nativeFourDerivative K C hC f y (nativeTubeCartesianFrame K y i)
  have hg : MDifferentiableAt sourceModel 𝓘(ℝ,RealForm) (f ∘ nativeDeckRotation K c) x :=
    hf.comp x ((nativeDeckRotation_contMDiff K c).mdifferentiable (by simp) x)
  have hd (i : Fin 3) :
      nativeFourDerivative K C hC (fun z => normalFormRotation c⁻¹ (f (nativeDeckRotation K c z)))
        x (nativeTubeCartesianFrame K x i) =
      ![normalFormRotation c⁻¹ (d 0),
        normalFormRotation c⁻¹ ((c : ℂ).re • d 1 + (c : ℂ).im • d 2),
        normalFormRotation c⁻¹ (-(c : ℂ).im • d 1 + (c : ℂ).re • d 2)] i := by
    change nativeFourDerivative K C hC (fun z => normalFormRotation c⁻¹ ((f ∘ nativeDeckRotation K c) z))
      x (nativeTubeCartesianFrame K x i) = _
    rw [nativeFourDerivative_normalRotation K C hC c⁻¹ _ x hg,
      nativeFourDerivative_covered_deck K n c hc A hA f x hf]
    fin_cases i
    · erw [nativeDeckRotation_longitude K c x]
      rfl
    · erw [nativeDeckRotation_normal_one K c x,nativeFourDerivative_add_direction,
        nativeFourDerivative_smul_direction,nativeFourDerivative_smul_direction]
      rfl
    · erw [nativeDeckRotation_normal_two K c x,nativeFourDerivative_add_direction,
        nativeFourDerivative_smul_direction,nativeFourDerivative_smul_direction]
      rfl
  change cartesianRowVector (fun i j => nativeFourDerivative K C hC
      (fun z => normalFormRotation c⁻¹ (f (nativeDeckRotation K c z))) x
      (nativeTubeCartesianFrame K x i) j) = normalFormRotation c⁻¹ (cartesianRowVector (fun i j => d i j))
  simp_rw [hd]
  exact cartesianRowVector_normalRotation c d

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
