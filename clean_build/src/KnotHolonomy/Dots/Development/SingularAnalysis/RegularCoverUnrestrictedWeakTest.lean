import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularRowsAverage
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCartesianTestRegularity
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverEquivariantWeakTest
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularDeckAveragePairing

/-! The actual maximal native graph satisfies the genuine covered Cartesian
weak equation against every smooth compact test on the punctured inner source.
No equivariance condition remains on the test. -/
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

/-- Every genuine compact punctured cover test is admitted: actual finite
averaging, operator commutation and physical pairing invariance discharge the
equivariance restriction. Both integrals are genuinely integrable. -/
theorem maximalHessian_regularCover_unrestricted_integral (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u g : H K (n : ℝ))
    (hw : (u,g) ∈ (maximalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph)
    (F : nativeTubeSourceOpen K → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ {x : nativeTubeSourceOpen K | ‖x.1.2‖ < R}) :
    Integrable (fun x => ⟪regularCoverFunction K n ell z₀ g x,F x⟫_ℝ) (regularOpenSourceMeasure K R) ∧
    Integrable (fun x => ⟪regularCoverFunction K n ell z₀ u x,
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F x⟫_ℝ)
      (regularOpenSourceMeasure K R) ∧
    (∫ x, ⟪regularCoverFunction K n ell z₀ g x,F x⟫_ℝ ∂regularOpenSourceMeasure K R) =
    (∫ x, ⟪regularCoverFunction K n ell z₀ u x,
      nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA) F x⟫_ℝ
      ∂regularOpenSourceMeasure K R) := by
  let D := nativeCartesianRows K (nativeRegularMatrix K n ell A) (nativeRegularMatrix_su2 K n ell A hA)
  let P := regularDeckAverage K hn ell
  let U := regularCoverFunction K n ell z₀ u
  let G := regularCoverFunction K n ell z₀ g
  have hFL2 := regularSourceCompactTest_memLp K hR F hF hc
  have hDFL2 := nativeRegularCartesianTest_output_memLp K n ell hR A hA hreg F hF hc
  have hpg := regularCoverFunction_average_integral K hn ell z₀ b hR g F hFL2
  have hpu := regularCoverFunction_average_integral K hn ell z₀ b hR u (D F) hDFL2
  have havg := maximalHessian_regularCover_equivariant_integral K hn ell z₀ b hR A hA hreg u g hw
    (P F) (regularDeckAverage_equivariant K hn ell F) (regularDeckAverage_contMDiff K hn ell F hF)
    (regularDeckAverage_hasCompactSupport K hn ell F hc) (regularDeckAverage_tsupport_radius K hn ell F hs)
  have eG : (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR g x,P F x⟫_ℝ) =ᵐ[regularOpenSourceMeasure K R]
      (fun x => ⟪G x,P F x⟫_ℝ) :=
    (regularCoverLift_ae K hn ell z₀ b hR g).mono (fun x hx => congrArg (fun v => ⟪v,P F x⟫_ℝ) hx)
  have eU : (fun x => ⟪regularCoverL2Map K hn ell z₀ b hR u x,D (P F) x⟫_ℝ) =ᵐ[regularOpenSourceMeasure K R]
      (fun x => ⟪U x,D (P F) x⟫_ℝ) :=
    (regularCoverLift_ae K hn ell z₀ b hR u).mono (fun x hx => congrArg (fun v => ⟪v,D (P F) x⟫_ℝ) hx)
  refine ⟨hpg.2.1,hpu.2.1,?_⟩
  calc
    (∫ x, ⟪G x,F x⟫_ℝ ∂regularOpenSourceMeasure K R) =
        ∫ x, ⟪G x,P F x⟫_ℝ ∂regularOpenSourceMeasure K R := hpg.2.2.symm
    _ = ∫ x, ⟪regularCoverL2Map K hn ell z₀ b hR g x,P F x⟫_ℝ ∂regularOpenSourceMeasure K R :=
      (integral_congr_ae eG).symm
    _ = ∫ x, ⟪regularCoverL2Map K hn ell z₀ b hR u x,D (P F) x⟫_ℝ ∂regularOpenSourceMeasure K R := havg.2.2
    _ = ∫ x, ⟪U x,D (P F) x⟫_ℝ ∂regularOpenSourceMeasure K R := integral_congr_ae eU
    _ = ∫ x, ⟪U x,P (D F) x⟫_ℝ ∂regularOpenSourceMeasure K R := by
      rw [show D (P F) = P (D F) from nativeCartesianRows_regular_average K hn ell A hA F hF]
    _ = ∫ x, ⟪U x,D F x⟫_ℝ ∂regularOpenSourceMeasure K R := hpu.2.2

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
