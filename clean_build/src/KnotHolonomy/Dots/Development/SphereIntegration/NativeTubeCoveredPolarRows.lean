import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoveredOneForm
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeHessianRows

/-! All four actual covered native block rows before the Cartesian moving-coframe conversion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

/-- Exact covered gauge row; all actual polar corrections remain. -/
theorem nativeConeExtendedHessian_covered_gauge_row (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    (nativeConeExtendedHessian K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀ A hA hreg (σ, α)).1 (nativeTubeCoveredParam K n x) =
      nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 0) x 0 +
      nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 1) x 1 +
      nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 2) x 2 +
      ‖x.1.2‖⁻¹ • nativeTubeCoveredCoefficient K n α 1 x := by
  have hnu : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hy : ‖(nativeTubeSourceCover K n x).1.2‖ < innerRadius K := by
    change ‖NormalCone.coverMap n x.1.2‖ < _
    rw [NormalCone.coverMap_norm]
    exact hx
  have h := nativeConeExtendedHessian_tube_gauge_row K hnu z₀ A hA hreg σ α (nativeTubeSourceCover K n x) hy
  simpa only [nativeTubeCoveredDerivative_oneForm K hn,
    nativeTubeCoveredCoefficient_apply K hn, nativeTubeCoveredParam, Function.comp_apply,
    nativeTubeSourceCover, tubeSourceCover, NormalCone.coverMap_norm] using h

/-- Exact covered longitude row; all actual polar corrections remain. -/
theorem nativeConeExtendedHessian_covered_longitude_row (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    nativeTubeCoveredCoefficient K n
      (nativeConeExtendedHessian K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀ A hA hreg (σ, α)).2 0 x =
      -nativeTubeCoveredDerivative K n A hA (σ ∘ nativeTubeCoveredParam K n) x 0 +
      (nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 2) x 1 -
        nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 1) x 2 + ‖x.1.2‖⁻¹ • nativeTubeCoveredCoefficient K n α 2 x) := by
  have hnu : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hy : ‖(nativeTubeSourceCover K n x).1.2‖ < innerRadius K := by
    change ‖NormalCone.coverMap n x.1.2‖ < _
    rw [NormalCone.coverMap_norm]
    exact hx
  rw [nativeTubeCoveredDerivative_section K hn A hA σ x 0]
  have h := nativeConeExtendedHessian_tube_longitude_row K hnu z₀ A hA hreg σ α (nativeTubeSourceCover K n x) hy
  simpa only [nativeTubeCoveredDerivative_oneForm K hn,
    nativeTubeCoveredCoefficient_apply K hn, nativeTubeCoveredParam, Function.comp_apply,
    nativeTubeSourceCover, tubeSourceCover, NormalCone.coverMap_norm] using h

/-- Exact covered radial row; all actual polar corrections remain. -/
theorem nativeConeExtendedHessian_covered_radial_row (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    nativeTubeCoveredCoefficient K n
      (nativeConeExtendedHessian K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀ A hA hreg (σ, α)).2 1 x =
      -nativeTubeCoveredDerivative K n A hA (σ ∘ nativeTubeCoveredParam K n) x 1 +
      (nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 0) x 2 -
        nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 2) x 0) := by
  have hnu : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hy : ‖(nativeTubeSourceCover K n x).1.2‖ < innerRadius K := by
    change ‖NormalCone.coverMap n x.1.2‖ < _
    rw [NormalCone.coverMap_norm]
    exact hx
  rw [nativeTubeCoveredDerivative_section K hn A hA σ x 1]
  have h := nativeConeExtendedHessian_tube_radial_row K hnu z₀ A hA hreg σ α (nativeTubeSourceCover K n x) hy
  simpa only [nativeTubeCoveredDerivative_oneForm K hn,
    nativeTubeCoveredCoefficient_apply K hn, nativeTubeCoveredParam, Function.comp_apply,
    nativeTubeSourceCover, tubeSourceCover, NormalCone.coverMap_norm] using h

/-- Exact covered angular row; all actual polar corrections remain. -/
theorem nativeConeExtendedHessian_covered_angular_row (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    nativeTubeCoveredCoefficient K n
      (nativeConeExtendedHessian K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀ A hA hreg (σ, α)).2 2 x =
      -nativeTubeCoveredDerivative K n A hA (σ ∘ nativeTubeCoveredParam K n) x 2 +
      (nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 1) x 0 -
        nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 0) x 1) := by
  have hnu : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hy : ‖(nativeTubeSourceCover K n x).1.2‖ < innerRadius K := by
    change ‖NormalCone.coverMap n x.1.2‖ < _
    rw [NormalCone.coverMap_norm]
    exact hx
  rw [nativeTubeCoveredDerivative_section K hn A hA σ x 2]
  have h := nativeConeExtendedHessian_tube_angular_row K hnu z₀ A hA hreg σ α (nativeTubeSourceCover K n x) hy
  simpa only [nativeTubeCoveredDerivative_oneForm K hn,
    nativeTubeCoveredCoefficient_apply K hn, nativeTubeCoveredParam, Function.comp_apply,
    nativeTubeSourceCover, tubeSourceCover, NormalCone.coverMap_norm] using h

end KnotHolonomy.Dots.Development.SphereIntegration
