import KnotHolonomy.Dots.Development.FixedConeBridge.NativeHessianVariation
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeSpatialMultiplier

/-! Exact pointwise connection difference of the original native spatial Hessian. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing

variable (K : Representative) (nu : ℝ) (z₀ : Circle)
  (A A' : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2) (hA' : ∀ p v, A' p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2))

/-- The actual difference has zero gauge slot and literal physical connection slots. -/
theorem nativeDifferenceExtended_coordinates (p : Complement K) :
    fieldCoordinates K nu z₀
      (smoothNativeField K (nativeDifferenceExtended K A' A hA' hA hreg' hreg)) p =
      WithLp.toLp 2 ![0,
        nativeMatrixOneForm K A' hA' p (patchedConeFrame K nu z₀ p 0) -
          nativeMatrixOneForm K A hA p (patchedConeFrame K nu z₀ p 0),
        nativeMatrixOneForm K A' hA' p (patchedConeFrame K nu z₀ p 1) -
          nativeMatrixOneForm K A hA p (patchedConeFrame K nu z₀ p 1),
        nativeMatrixOneForm K A' hA' p (patchedConeFrame K nu z₀ p 2) -
          nativeMatrixOneForm K A hA p (patchedConeFrame K nu z₀ p 2)] := by
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  all_goals exact nativeMatrixOneForm_sub K A A' hA hA' p _

/-- All four genuine native Hessian rows agree with the actual spatial block.
This equality is proved on the original smooth field, before passing to L2. -/
theorem nativeHessian_connection_difference_coordinates (hnu : nu ≠ 0)
    (u : SmoothExtended K) (p : Complement K) :
    fieldCoordinates K nu z₀
        (smoothNativeField K (nativeConeExtendedHessian K hnu z₀ A' hA' hreg' u)) p -
      fieldCoordinates K nu z₀
        (smoothNativeField K (nativeConeExtendedHessian K hnu z₀ A hA hreg u)) p =
    spatialConnectionBlock
      (fieldCoordinates K nu z₀
        (smoothNativeField K (nativeDifferenceExtended K A' A hA' hA hreg' hreg)) p)
      (fieldCoordinates K nu z₀ (smoothNativeField K u) p) := by
  rw [nativeDifferenceExtended_coordinates K nu z₀ A A' hA hA' hreg hreg']
  apply PiLp.ext
  intro i
  fin_cases i
  · change (nativeConeExtendedHessian K hnu z₀ A' hA' hreg' u).1 p -
      (nativeConeExtendedHessian K hnu z₀ A hA hreg u).1 p = _
    rw [nativeHessian_connection_difference_gauge K hnu z₀ A A' hA hA' hreg hreg']
    simp [spatialConnectionBlock, connectionBlock, fieldCoordinates, fiberCoordinates,
      smoothNativeField, Fin.sum_univ_three]
    abel
  · change (nativeConeExtendedHessian K hnu z₀ A' hA' hreg' u).2 p
        (patchedConeFrame K nu z₀ p 0) -
      (nativeConeExtendedHessian K hnu z₀ A hA hreg u).2 p
        (patchedConeFrame K nu z₀ p 0) = _
    rw [nativeHessian_connection_difference_frame K hnu z₀ A A' hA hA' hreg hreg']
    simp [spatialConnectionBlock, connectionBlock, fieldCoordinates, fiberCoordinates,
      smoothNativeField, coneHodgeFirst, coneHodgeSecond]
  · change (nativeConeExtendedHessian K hnu z₀ A' hA' hreg' u).2 p
        (patchedConeFrame K nu z₀ p 1) -
      (nativeConeExtendedHessian K hnu z₀ A hA hreg u).2 p
        (patchedConeFrame K nu z₀ p 1) = _
    rw [nativeHessian_connection_difference_frame K hnu z₀ A A' hA hA' hreg hreg']
    simp [spatialConnectionBlock, connectionBlock, fieldCoordinates, fiberCoordinates,
      smoothNativeField, coneHodgeFirst, coneHodgeSecond]
  · change (nativeConeExtendedHessian K hnu z₀ A' hA' hreg' u).2 p
        (patchedConeFrame K nu z₀ p 2) -
      (nativeConeExtendedHessian K hnu z₀ A hA hreg u).2 p
        (patchedConeFrame K nu z₀ p 2) = _
    rw [nativeHessian_connection_difference_frame K hnu z₀ A A' hA hA' hreg hreg']
    simp [spatialConnectionBlock, connectionBlock, fieldCoordinates, fiberCoordinates,
      smoothNativeField, coneHodgeFirst, coneHodgeSecond]

end KnotHolonomy.Dots.Development.FixedConeBridge
