import KnotHolonomy.Dots.Development.SphereIntegration.NativeConnectionLocality

/-! Genuine pointwise locality of the constructed original-A native smooth block. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

theorem coneSmoothCoordinateDivergence_eq_zero_of_eventually_zero (K : Representative)
    {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (α : ConeSmoothOneForm K HilbertSU2) {p : Complement K}
    (hα : ∀ᶠ q in 𝓝 p, α q = 0) :
    coneSmoothCoordinateDivergence K hnu z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA)
      (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) α p = 0 := by
  have hi (i : Fin 3) :
      (fun q => nativeConeCoordinateDensity K nu z₀ q • α q (nativeConeRaisedCoordinate K nu z₀ q i))
        =ᶠ[𝓝 p] (0 : Complement K → HilbertSU2) := by
    filter_upwards [hα] with q hq
    simp [hq]
  rw [coneSmoothCoordinateDivergence_apply]
  simp only [hilbertNativeConnection_eq_zero_of_eventually_zero K A hA (hi _),
    zero_apply, Finset.sum_const_zero, smul_zero]

/-- Vanishing of both native inputs on a neighborhood forces both output fields to vanish. -/
theorem nativeConeExtendedHessian_locality (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : ConeSmoothSection K HilbertSU2 × ConeSmoothOneForm K HilbertSU2) {p : Complement K}
    (hσ : ∀ᶠ q in 𝓝 p, u.1 q = 0) (hα : ∀ᶠ q in 𝓝 p, u.2 q = 0) :
    (nativeConeExtendedHessian K hnu z₀ A hA hreg u).1 p = 0 ∧
      (nativeConeExtendedHessian K hnu z₀ A hA hreg u).2 p = 0 := by
  constructor
  · exact coneSmoothCoordinateDivergence_eq_zero_of_eventually_zero K hnu z₀ A hA hreg u.2 hα
  · change -(hilbertNativeAdjointConnection (𝓡 3) A hA u.1 p) +
      patchedConeHodgeTwo K nu z₀ p
        (nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) u.2 p) = 0
    rw [hilbertNativeConnection_eq_zero_of_eventually_zero K A hA hσ,
      nativeSmoothD1_eq_zero_of_eventually_zero K A hA u.2 hα]
    simp [patchedConeHodgeTwo]

end KnotHolonomy.Dots.Development.SphereIntegration
