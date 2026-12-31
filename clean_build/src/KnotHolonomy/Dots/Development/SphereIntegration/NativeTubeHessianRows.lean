import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeDivergenceComponents
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCurlComponents
import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothHessian

/-! All four actual native spatial block rows in the signed true-speed inner tube frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

/-- Actual gauge row of the constructed spatial block, with its ordinary cone-volume sign. -/
theorem nativeConeExtendedHessian_tube_gauge_row (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (σ, α)).1 (nativeTubeParam K x) =
      cov (fun q => α q (nativeTubeConeVectorField K nu 0 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0) +
      cov (fun q => α q (nativeTubeConeVectorField K nu 1 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) +
      cov (fun q => α q (nativeTubeConeVectorField K nu 2 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) +
      ‖x.1.2‖⁻¹ • α (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) := by
  dsimp only
  exact coneSmoothCoordinateDivergence_nativeTubeParam K hnu z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA) (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) α x hx

/-- Actual longitude one-form row of the constructed native spatial block. -/
theorem nativeConeExtendedHessian_tube_longitude_row (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (σ, α)).2 (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0) =
      -cov σ (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0) +
      (cov (fun q => α q (nativeTubeConeVectorField K nu 2 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) -
        cov (fun q => α q (nativeTubeConeVectorField K nu 1 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) +
        ‖x.1.2‖⁻¹ • α (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2)) := by
  dsimp only
  change -(hilbertNativeAdjointConnection (𝓡 3) A hA) σ (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0) +
    nativeSmoothHodgeD1 K hnu.ne' z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA) (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) α (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0) = _
  rw [nativeSmoothHodgeD1_tube_longitude K hnu z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA) (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) α x hx.le]

/-- Actual radial one-form row of the constructed native spatial block. -/
theorem nativeConeExtendedHessian_tube_radial_row (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (σ, α)).2 (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) =
      -cov σ (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) +
      (cov (fun q => α q (nativeTubeConeVectorField K nu 0 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) -
        cov (fun q => α q (nativeTubeConeVectorField K nu 2 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0)) := by
  dsimp only
  change -(hilbertNativeAdjointConnection (𝓡 3) A hA) σ (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) +
    nativeSmoothHodgeD1 K hnu.ne' z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA) (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) α (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) = _
  rw [nativeSmoothHodgeD1_tube_radial K hnu z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA) (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) α x hx.le]

/-- Actual angular one-form row of the constructed native spatial block. -/
theorem nativeConeExtendedHessian_tube_angular_row (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (σ, α)).2 (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) =
      -cov σ (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) +
      (cov (fun q => α q (nativeTubeConeVectorField K nu 1 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0) -
        cov (fun q => α q (nativeTubeConeVectorField K nu 0 q)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1)) := by
  dsimp only
  change -(hilbertNativeAdjointConnection (𝓡 3) A hA) σ (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) +
    nativeSmoothHodgeD1 K hnu.ne' z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA) (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) α (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) = _
  rw [nativeSmoothHodgeD1_tube_angular K hnu z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA) (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) α x hx.le]

end KnotHolonomy.Dots.Development.SphereIntegration
