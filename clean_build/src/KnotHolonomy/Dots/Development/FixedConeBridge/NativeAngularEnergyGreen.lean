import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularHardy
import KnotHolonomy.Dots.Development.SphereIntegration.ConeHessianGreen

/-!
# Genuine compact-core square pairing for the original native Hessian

The full original smooth block preserves compact support. Substituting its
actual output into the proved native Green identity gives this square pairing,
including finite integrability. The second-order covariant Laplacian formula
and the desired angular derivative energy estimate remain separate obligations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ReferenceConnection ManifoldConnections SingularAnalysis
open SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The actual original native block has the square pairing on its literal
smooth compact core, with both Bochner integrals genuinely integrable. -/
theorem nativeHessian_compact_squared_pairing (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : SmoothExtended K)
    (hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u))) :
    let B := nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg
    let C := fun v : SmoothExtended K => fieldCoordinates K nu z₀ (smoothNativeField K v)
    Integrable (fun p => ‖C (B u) p‖ ^ 2) (patchedConeMeasure K nu) ∧
      Integrable (fun p => ⟪C u p, C (B (B u)) p⟫_ℝ) (patchedConeMeasure K nu) ∧
      (∫ p, ‖C (B u) p‖ ^ 2 ∂patchedConeMeasure K nu) =
        ∫ p, ⟪C u p, C (B (B u)) p⟫_ℝ ∂patchedConeMeasure K nu := by
  let B := nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg
  have hBu := nativeConeExtendedHessian_hasCompactSupport K hnu.ne' z₀ A hA hreg u hu
  have h := nativeConeExtendedHessian_Green K hnu z₀ A hA hreg u (B u) hu hBu
  dsimp only at h ⊢
  simpa only [B, ← fiberCoordinates_inner K hnu.ne', real_inner_self_eq_norm_sq,
    fieldCoordinates, smoothNativeField] using h

end KnotHolonomy.Dots.Development.FixedConeBridge
