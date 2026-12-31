import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverPairing
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMaximalHessian
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCoveredCartesianRows

/-! Direct transfer of actual maximal native weak tests to the genuine covered
Cartesian operator. This first step tests against lifted native compact fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

variable (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ) (z₀ : Circle) (b : Complement K)
  {R : ℝ} (hR : R ≤ innerRadius K)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The actual B output of a genuine native compact test has exactly the
covered Cartesian rows as its L2 representative. -/
theorem regularCoverL2Map_hessian_ae (v : SmoothExtended K)
    (hv : HasCompactSupport (fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K v))) :
    (regularCoverL2Map K hn ell z₀ b hR
      (toH K (n : ℝ) z₀ (smoothNativeField K
        (nativeConeExtendedHessian K (nu := (n : ℝ)) (by exact_mod_cast hn) z₀ A hA hreg v))
        (compactHessian_output_memL2 K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg v hv)) :
      nativeTubeSourceOpen K → RealForm) =ᵐ[regularOpenSourceMeasure K R]
      (nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA)
        (regularCoverCoefficients K n ell (smoothNativeField K v))) := by
  filter_upwards [regularCoverL2Map_toH_ae K hn ell z₀ b hR
    (smoothNativeField K (nativeConeExtendedHessian K (nu := (n : ℝ)) (by exact_mod_cast hn) z₀ A hA hreg v))
    (compactHessian_output_memL2 K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg v hv),
    regularOpenSourceMeasure_ae_radius K hR] with x hx hr
  rw [hx]
  exact regularCoverCoefficients_hessian K hn ell z₀ A hA hreg v x (hr.trans_le hR)

/-- The exact original weak identity transports to the actual regular L2 carrier
for every native compact test supported in the true inner tube. -/
theorem regularCoverWeakHessian_nativeTest (u g : H K (n : ℝ))
    (hw : (u,g) ∈ nativeWeakHessianGraph K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg)
    (v : SmoothExtended K)
    (hv : HasCompactSupport (fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K v)))
    (hs : tsupport (fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K v)) ⊆ complementTubeBall K R) :
    ⟪regularCoverL2Map K hn ell z₀ b hR g,
      regularCoverL2Map K hn ell z₀ b hR (toH K (n : ℝ) z₀ (smoothNativeField K v)
        (smoothNativeField_memL2 K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ v hv))⟫_ℝ =
    ⟪regularCoverL2Map K hn ell z₀ b hR u,
      regularCoverL2Map K hn ell z₀ b hR (toH K (n : ℝ) z₀ (smoothNativeField K
        (nativeConeExtendedHessian K (nu := (n : ℝ)) (by exact_mod_cast hn) z₀ A hA hreg v))
        (compactHessian_output_memL2 K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg v hv))⟫_ℝ := by
  have hvs := toH_vanish_off K (n : ℝ) z₀ (smoothNativeField K v)
    (smoothNativeField_memL2 K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ v hv)
    (complementTubeBall K R) ((subset_tsupport _).trans hs)
  have hbs := toH_vanish_off K (n : ℝ) z₀
    (smoothNativeField K (nativeConeExtendedHessian K (nu := (n : ℝ)) (by exact_mod_cast hn) z₀ A hA hreg v))
    (compactHessian_output_memL2 K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg v hv)
    (complementTubeBall K R) ((subset_tsupport _).trans
      ((nativeConeExtendedHessian_tsupport K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀ A hA hreg v).trans hs))
  rw [regularCoverL2Map_inner_supported K hn ell z₀ b hR g _ hvs,
    regularCoverL2Map_inner_supported K hn ell z₀ b hR u _ hbs]
  exact congrArg (fun t : ℝ => (n : ℝ) * t) (hw v hv)

/-- The genuine maximal-domain hypothesis supplies those native tests exactly;
this theorem introduces no alternate weak realization. -/
theorem maximalHessian_regularCover_nativeTest (u g : H K (n : ℝ))
    (hw : (u,g) ∈ (maximalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph)
    (v : SmoothExtended K)
    (hv : HasCompactSupport (fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K v)))
    (hs : tsupport (fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K v)) ⊆ complementTubeBall K R) :
    ⟪regularCoverL2Map K hn ell z₀ b hR g,
      regularCoverL2Map K hn ell z₀ b hR (toH K (n : ℝ) z₀ (smoothNativeField K v)
        (smoothNativeField_memL2 K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ v hv))⟫_ℝ =
    ⟪regularCoverL2Map K hn ell z₀ b hR u,
      regularCoverL2Map K hn ell z₀ b hR (toH K (n : ℝ) z₀ (smoothNativeField K
        (nativeConeExtendedHessian K (nu := (n : ℝ)) (by exact_mod_cast hn) z₀ A hA hreg v))
        (compactHessian_output_memL2 K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg v hv))⟫_ℝ := by
  apply regularCoverWeakHessian_nativeTest K hn ell z₀ b hR A hA hreg u g _ v hv hs
  rwa [← maximalHessian_graph]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
