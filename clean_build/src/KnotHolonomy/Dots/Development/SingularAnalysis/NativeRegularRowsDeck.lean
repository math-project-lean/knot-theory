import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCoveredRowsDeck
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularGaugeFunctions

/-! Exact arbitrary-test full tensor/color deck commutation of the actual
covered and gauge-conjugated original native Cartesian Hessian rows. -/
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

/-- Genuine operator commutation with the actual full tensor/color test action.
The original connection is retained, and no regular collar or integer holonomy
compatibility is assumed for this punctured-source identity. -/
theorem nativeCartesianRows_regular_deck (K : Representative) (n ell : ℕ) (c : Circle) (hc : c^n=1)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (F : nativeTubeSourceOpen K → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) :
    nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA)
      (regularDeckTestAction K ell c F) =
    regularDeckTestAction K ell c
      (nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F) := by
  let f := regularUngaugeFunction K ell F
  have hf : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ f := regularUngaugeFunction_contMDiff K ell F hF
  have hmatch : regularGaugeFunction K ell f = F := regularGaugeFunction_ungauge K ell F
  have ht : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞
      (fun x => normalFormRotation c⁻¹ (f (nativeDeckRotation K c x))) :=
    (normalFormIsometry c⁻¹).toContinuousLinearEquiv.contDiff.contMDiff.comp
      (hf.comp (nativeDeckRotation_contMDiff K c))
  rw [← hmatch,regularDeckTestAction_gauge,
    nativeCartesianRows_regularGauge K n ell A hA _ ht,
    nativeCartesianRows_regularGauge K n ell A hA f hf,regularDeckTestAction_gauge]
  funext x
  exact congrArg (extendedGauge (nativeRegularGauge K ell x))
    (nativeCartesianRows_covered_deck K n c hc A hA f x (hf.mdifferentiable (by simp) _))

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
