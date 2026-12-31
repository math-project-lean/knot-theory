import KnotHolonomy.Dots.Development.SphereIntegration.ConeOneFormPairing
import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothHessian
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeMetric
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrientedIntegral

/-! Pointwise ordinary cone-volume Green identity for the genuine original-A gauge block. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Metric Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Dots.Development.ChernSimonsFunctional

/-- Actual density-weighted current in the true raised coordinate direction. -/
def coneGaugeFlux (K : Representative) (nu : ℝ) (z₀ : Circle)
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (i : Fin 3) (p : Complement K) : ℝ :=
  ⟪σ p, nativeConeCoordinateDensity K nu z₀ p • α p (nativeConeRaisedCoordinate K nu z₀ p i)⟫_ℝ

theorem coneGaugeFlux_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (coneGaugeFlux K nu z₀ σ α i) := by
  let γ := coneSmoothSectionMultiply K (nativeConeCoordinateDensity K nu z₀)
    (nativeConeCoordinateDensity_contMDiff K hnu z₀)
    (coneSmoothOneFormEvaluate K (fun p => nativeConeRaisedCoordinate K nu z₀ p i)
      (nativeConeRaisedCoordinate_contMDiff K hnu z₀ i) α)
  exact σ.contMDiff.inner_bundle γ.contMDiff

/-- The true metric-connection Leibniz law, including every density and inverse-metric derivative. -/
theorem coneGaugeGreen_pointwise (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2) (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2) (p : Complement K) :
    nativeConeOneFormInner K nu z₀ p
        (nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
          (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) σ p) (α p) +
      ⟪σ p, coneSmoothCoordinateDivergence K hnu z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) α p⟫_ℝ =
      (nativeConeCoordinateDensity K nu z₀ p)⁻¹ * ∑ i : Fin 3,
        complementDirectionalDerivative z₀ (coneGaugeFlux K nu z₀ σ α i) (Pi.single i 1) p := by
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  have hm (i : Fin 3) :
      complementDirectionalDerivative z₀ (coneGaugeFlux K nu z₀ σ α i) (Pi.single i 1) p =
      nativeConeCoordinateDensity K nu z₀ p *
        ⟪cov σ p (complementCoordinateFrame K z₀ p (Pi.single i 1)),
          α p (nativeConeRaisedCoordinate K nu z₀ p i)⟫_ℝ +
      ⟪σ p, cov (fun q => nativeConeCoordinateDensity K nu z₀ q •
        α q (nativeConeRaisedCoordinate K nu z₀ q i)) p
        (complementCoordinateFrame K z₀ p (Pi.single i 1))⟫_ℝ := by
    let γ := coneSmoothSectionMultiply K (nativeConeCoordinateDensity K nu z₀)
      (nativeConeCoordinateDensity_contMDiff K hnu z₀)
      (coneSmoothOneFormEvaluate K (fun q => nativeConeRaisedCoordinate K nu z₀ q i)
        (nativeConeRaisedCoordinate_contMDiff K hnu z₀ i) α)
    have hs := ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp σ.contMDiff).mdifferentiable (by simp)
    have hg := ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp γ.contMDiff).mdifferentiable (by simp)
    have h := hilbertNativeAdjointConnection_inner_derivative (𝓡 3) A hA σ γ p
      (complementCoordinateFrame K z₀ p (Pi.single i 1)) (hs p) (hg p)
    change complementDirectionalDerivative z₀ (coneGaugeFlux K nu z₀ σ α i) (Pi.single i 1) p =
      ⟪cov σ p (complementCoordinateFrame K z₀ p (Pi.single i 1)),
        nativeConeCoordinateDensity K nu z₀ p • α p (nativeConeRaisedCoordinate K nu z₀ p i)⟫_ℝ +
      ⟪σ p, cov (fun q => nativeConeCoordinateDensity K nu z₀ q •
        α q (nativeConeRaisedCoordinate K nu z₀ q i)) p
        (complementCoordinateFrame K z₀ p (Pi.single i 1))⟫_ℝ at h
    rw [real_inner_smul_right] at h
    exact h
  rw [nativeConeOneFormInner_coordinate K hnu]
  simp only [nativeSmoothD0_apply, coneSmoothCoordinateDivergence_apply,
    real_inner_smul_right, inner_sum, hm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hD := (nativeConeCoordinateDensity_pos K hnu z₀ p).ne'
  have halg (d x y : ℝ) (hd : d ≠ 0) : x + d⁻¹ * y = d⁻¹ * (d * x + y) := by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  exact halg _ _ _ hD

end KnotHolonomy.Dots.Development.SphereIntegration
