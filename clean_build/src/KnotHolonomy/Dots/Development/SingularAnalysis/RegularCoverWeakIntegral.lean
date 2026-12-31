import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverNativeWeakTest

/-! Genuine covered weak integral identities from the existing maximal native
Hessian, including integrability and the actual transformed connection rows. -/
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

/-- A pair in the actual maximal graph satisfies the literal regular-cover
Cartesian weak equation for each lifted native compact inner-tube test. Both
integrals are genuinely integrable in the proved regular source measure. -/
theorem maximalHessian_regularCover_integral (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u g : H K (n : ℝ))
    (hw : (u,g) ∈ (maximalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph)
    (v : SmoothExtended K)
    (hv : HasCompactSupport (fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K v)))
    (hs : tsupport (fieldCoordinates K (n : ℝ) z₀ (smoothNativeField K v)) ⊆ complementTubeBall K R) :
    Integrable (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR g x,
      regularCoverCoefficients K n ell (smoothNativeField K v) x⟫_ℝ) (regularOpenSourceMeasure K R) ∧
    Integrable (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR u x,
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA)
        (regularCoverCoefficients K n ell (smoothNativeField K v)) x⟫_ℝ) (regularOpenSourceMeasure K R) ∧
    (∫ x, ⟪regularCoverL2Map K hn ell z₀ b hR g x,
      regularCoverCoefficients K n ell (smoothNativeField K v) x⟫_ℝ ∂regularOpenSourceMeasure K R) =
    (∫ x, ⟪regularCoverL2Map K hn ell z₀ b hR u x,
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA)
        (regularCoverCoefficients K n ell (smoothNativeField K v)) x⟫_ℝ ∂regularOpenSourceMeasure K R) := by
  let v0 : H K (n : ℝ) := toH K (n : ℝ) z₀ (smoothNativeField K v)
    (smoothNativeField_memL2 K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ v hv)
  let v1 : H K (n : ℝ) := toH K (n : ℝ) z₀ (smoothNativeField K
    (nativeConeExtendedHessian K (nu := (n : ℝ)) (by exact_mod_cast hn) z₀ A hA hreg v))
    (compactHessian_output_memL2 K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg v hv)
  let T := regularCoverL2Map K hn ell z₀ b hR
  have h0 : (T v0 : nativeTubeSourceOpen K → RealForm) =ᵐ[regularOpenSourceMeasure K R]
      regularCoverCoefficients K n ell (smoothNativeField K v) :=
    regularCoverL2Map_toH_ae K hn ell z₀ b hR _ _
  have h1 : (T v1 : nativeTubeSourceOpen K → RealForm) =ᵐ[regularOpenSourceMeasure K R]
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA)
        (regularCoverCoefficients K n ell (smoothNativeField K v)) :=
    regularCoverL2Map_hessian_ae K hn ell z₀ b hR A hA hreg v hv
  have e0 : (fun x => ⟪T g x,T v0 x⟫_ℝ) =ᵐ[regularOpenSourceMeasure K R]
      (fun x => ⟪T g x,regularCoverCoefficients K n ell (smoothNativeField K v) x⟫_ℝ) :=
    h0.mono (fun x hx => congrArg (fun z => ⟪T g x,z⟫_ℝ) hx)
  have e1 : (fun x => ⟪T u x,T v1 x⟫_ℝ) =ᵐ[regularOpenSourceMeasure K R]
      (fun x => ⟪T u x,nativeCartesianRows K (nativeRegularMatrix K n ell A)
        (nativeRegularMatrix_su2 K n ell A hA)
        (regularCoverCoefficients K n ell (smoothNativeField K v)) x⟫_ℝ) :=
    h1.mono (fun x hx => congrArg (fun z => ⟪T u x,z⟫_ℝ) hx)
  refine ⟨(L2.integrable_inner (T g) (T v0)).congr e0,
    (L2.integrable_inner (T u) (T v1)).congr e1, ?_⟩
  rw [← integral_congr_ae e0, ← integral_congr_ae e1, ← L2.inner_def, ← L2.inner_def]
  exact maximalHessian_regularCover_nativeTest K hn ell z₀ b hR A hA hreg u g hw v hv hs

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
