import KnotHolonomy.Dots.Development.SingularAnalysis.NativeTensorCompactTest
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCartesianRowsGerm
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverWeakIntegral

/-! Actual maximal weak equations for every full tensor/color equivariant
compact regular-cover test, using constructed original native descent. -/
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

/-- A genuine maximal native graph pair satisfies the actual Cartesian weak
identity against every smooth compact deck-equivariant source test. The native
compact test, its smoothness and support are constructed in the proof. -/
theorem maximalHessian_regularCover_equivariant_integral (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u g : H K (n : ℝ))
    (hw : (u,g) ∈ (maximalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph)
    (F : nativeTubeSourceOpen K → RealForm) (hF : NativeTensorDeckEquivariant K n ell F)
    (hsm : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F)
    (hs : tsupport F ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R}) :
    Integrable (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR g x,F x⟫_ℝ)
      (regularOpenSourceMeasure K R) ∧
    Integrable (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR u x,
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F x⟫_ℝ)
      (regularOpenSourceMeasure K R) ∧
    (∫ x, ⟪regularCoverL2Map K hn ell z₀ b hR g x,F x⟫_ℝ ∂regularOpenSourceMeasure K R) =
    (∫ x, ⟪regularCoverL2Map K hn ell z₀ b hR u x,
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F x⟫_ℝ
      ∂regularOpenSourceMeasure K R) := by
  obtain ⟨v,hv,hvs,hmatch⟩ := exists_native_tensor_compact_test K hn ell z₀ hR F hF hsm hc hs
  obtain ⟨hl,hr,he⟩ := maximalHessian_regularCover_integral K hn ell z₀ b hR A hA hreg u g hw v hv hvs
  have hvF : (regularCoverCoefficients K n ell (smoothNativeField K v)) =ᵐ[regularOpenSourceMeasure K R] F := by
    filter_upwards [regularOpenSourceMeasure_ae_radius K hR] with x hx
    exact hmatch x (hx.le.trans hR)
  have hbF : (nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA)
      (regularCoverCoefficients K n ell (smoothNativeField K v))) =ᵐ[regularOpenSourceMeasure K R]
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F := by
    filter_upwards [regularOpenSourceMeasure_ae_radius K hR] with x hx
    apply nativeCartesianRows_congr_germ
    have hopen : IsOpen {y : nativeTubeSourceOpen K | ‖y.1.2‖ < innerRadius K} :=
      isOpen_lt (continuous_snd.comp continuous_subtype_val).norm continuous_const
    filter_upwards [hopen.mem_nhds (hx.trans_le hR)] with y hy
    exact hmatch y hy.le
  have e0 : (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR g x,
      regularCoverCoefficients K n ell (smoothNativeField K v) x⟫_ℝ) =ᵐ[regularOpenSourceMeasure K R]
      (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR g x,F x⟫_ℝ) :=
    hvF.mono (fun x hx => congrArg (fun z => ⟪regularCoverL2Map K hn ell z₀ b hR g x,z⟫_ℝ) hx)
  have e1 : (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR u x,
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA)
        (regularCoverCoefficients K n ell (smoothNativeField K v)) x⟫_ℝ) =ᵐ[regularOpenSourceMeasure K R]
      (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR u x,
        nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F x⟫_ℝ) :=
    hbF.mono (fun x hx => congrArg (fun z => ⟪regularCoverL2Map K hn ell z₀ b hR u x,z⟫_ℝ) hx)
  exact ⟨hl.congr e0,hr.congr e1,(integral_congr_ae e0).symm.trans (he.trans (integral_congr_ae e1))⟩

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
