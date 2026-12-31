import KnotHolonomy.Dots.Development.SingularAnalysis.NativeDivergenceScalarProduct
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore

/-! The actual native Hessian scalar Leibniz identity and its exact physical
commutator norm, on the unchanged smooth native 0⊕1 carrier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Scalar multiplication of both actual native components by a genuine smooth function. -/
def smoothExtendedMultiply (K : Representative) (f : Complement K → ℝ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f) (u : SmoothExtended K) : SmoothExtended K :=
  (coneSmoothSectionMultiply K f hf u.1, smoothOneFormMultiply K f hf u.2)

theorem smoothExtendedMultiply_value (K : Representative) (f : Complement K → ℝ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f) (u : SmoothExtended K) (p : Complement K) :
    smoothNativeField K (smoothExtendedMultiply K f hf u) p = f p • smoothNativeField K u p := rfl

theorem smoothExtendedMultiply_coordinates (K : Representative) (nu : ℝ) (z₀ : Circle)
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (u : SmoothExtended K) (p : Complement K) :
    fieldCoordinates K nu z₀ (smoothNativeField K (smoothExtendedMultiply K f hf u)) p =
      f p • fieldCoordinates K nu z₀ (smoothNativeField K u) p := by
  ext i
  fin_cases i <;> rfl

/-- Compact scalar support produces a literal compact core field in the same physical coefficients. -/
theorem smoothExtendedMultiply_compact (K : Representative) (nu : ℝ) (z₀ : Circle)
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (hcompact : HasCompactSupport f) (u : SmoothExtended K) :
    HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K (smoothExtendedMultiply K f hf u))) := by
  apply HasCompactSupport.of_support_subset_isCompact hcompact
  intro p hp
  by_contra hn
  have hz : f p=0 := (notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds
  apply hp
  rw [smoothExtendedMultiply_coordinates,hz,zero_smul]

/-- Full genuine smooth native B Leibniz identity, including actual ordinary divergence. -/
theorem coneHessian_scalar_product (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (cov : CovariantDerivative (𝓡 3) HilbertSU2 (Bundle.Trivial (Complement K) HilbertSU2))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (u : SmoothExtended K) (p : Complement K) :
    smoothNativeField K (coneSmoothExtendedHessian K hnu z₀ cov hcov (smoothExtendedMultiply K f hf u)) p =
      f p • smoothNativeField K (coneSmoothExtendedHessian K hnu z₀ cov hcov u) p +
        nativeClifford K nu z₀ p (mvfderiv (𝓡 3) f p) (smoothNativeField K u p) := by
  apply Prod.ext
  · change coneSmoothCoordinateDivergence K hnu z₀ cov hcov (smoothOneFormMultiply K f hf u.2) p =
      f p • coneSmoothCoordinateDivergence K hnu z₀ cov hcov u.2 p + _
    exact nativeDivergence_scalar_product K hnu z₀ cov hcov f hf u.2 p
  · change -cov (coneSmoothSectionMultiply K f hf u.1) p +
        nativeSmoothHodgeD1 K hnu z₀ cov hcov (smoothOneFormMultiply K f hf u.2) p =
      f p • (-cov u.1 p + nativeSmoothHodgeD1 K hnu z₀ cov hcov u.2 p) +
        (-(mvfderiv (𝓡 3) f p).smulRight (u.1 p) +
          patchedConeHodgeTwo K nu z₀ p (scalarColoredWedge K p (mvfderiv (𝓡 3) f p) (u.2 p)))
    rw [nativeD0_scalar_product,nativeCurl_scalar_product]
    module

/-- Specialization to the literal original-A native Hilbert adjoint Hessian. -/
theorem nativeHessian_scalar_product (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (u : SmoothExtended K) (p : Complement K) :
    smoothNativeField K (nativeConeExtendedHessian K hnu z₀ A hA hreg (smoothExtendedMultiply K f hf u)) p =
      f p • smoothNativeField K (nativeConeExtendedHessian K hnu z₀ A hA hreg u) p +
        nativeClifford K nu z₀ p (mvfderiv (𝓡 3) f p) (smoothNativeField K u p) :=
  coneHessian_scalar_product K hnu z₀ _ _ f hf u p

/-- Exact linear arithmetic of the actual physical fiber coordinate map. -/
theorem fiberCoordinates_sub_smul (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (u v : ExtendedFiber K p) (c : ℝ) :
    fiberCoordinates K nu z₀ p (u-c • v) =
      fiberCoordinates K nu z₀ p u - c • fiberCoordinates K nu z₀ p v := by
  ext i
  fin_cases i <;> rfl

/-- Exact physical commutator norm; this is the actual B output, not an assumed principal symbol. -/
theorem nativeHessian_scalar_commutator_norm_sq (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (u : SmoothExtended K) (p : Complement K) :
    ‖fieldCoordinates K nu z₀
        (smoothNativeField K (nativeConeExtendedHessian K hnu z₀ A hA hreg (smoothExtendedMultiply K f hf u))) p -
      f p • fieldCoordinates K nu z₀
        (smoothNativeField K (nativeConeExtendedHessian K hnu z₀ A hA hreg u)) p‖^2 =
      patchedConeCometric K nu z₀ p (mvfderiv (𝓡 3) f p) (mvfderiv (𝓡 3) f p) *
        ‖fieldCoordinates K nu z₀ (smoothNativeField K u) p‖^2 := by
  change ‖fiberCoordinates K nu z₀ p _ - f p • fiberCoordinates K nu z₀ p _‖^2 = _
  rw [← fiberCoordinates_sub_smul,nativeHessian_scalar_product,add_sub_cancel_left,
    nativeClifford_norm_sq K hnu]
  rfl

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
