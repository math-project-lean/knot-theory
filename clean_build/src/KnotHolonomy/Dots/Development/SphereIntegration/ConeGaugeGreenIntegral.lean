import KnotHolonomy.Dots.Development.SphereIntegration.ConeGaugeGreenIdentity
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeFiniteVolume

/-! Genuine ordinary cone-volume integration by parts for the original-A gauge block. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Metric Manifold Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Dots.Development.ChernSimonsFunctional

/-- A compact gauge section gives a compact actual flux, for an arbitrary smooth native one-form. -/
theorem coneGaugeFlux_hasCompactSupport (K : Representative) (nu : ℝ) (z₀ : Circle)
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (hs : HasCompactSupport (fun p => σ p)) (i : Fin 3) :
    HasCompactSupport (coneGaugeFlux K nu z₀ σ α i) := by
  apply hs.mono
  intro p hp
  contrapose! hp
  simp only [mem_support, not_not] at hp ⊢
  simp [coneGaugeFlux, hp]

/-- Ordinary cone-volume adjoint identity, with genuine integrability of both sides.
Only the gauge section needs compact support. The codifferential is minus this divergence. -/
theorem nativeConeGaugeGreen_integral (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (hs : HasCompactSupport (fun p => σ p)) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
    let f := fun p => nativeConeOneFormInner K nu z₀ p (nativeSmoothD0 cov hcov σ p) (α p)
    let g := fun p => ⟪σ p, coneSmoothCoordinateDivergence K hnu.ne' z₀ cov hcov α p⟫_ℝ
    Integrable f (patchedConeMeasure K nu) ∧ Integrable g (patchedConeMeasure K nu) ∧
      (∫ p, f p ∂patchedConeMeasure K nu) = -(∫ p, g p ∂patchedConeMeasure K nu) := by
  dsimp only
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let f := fun p => nativeConeOneFormInner K nu z₀ p (nativeSmoothD0 cov hcov σ p) (α p)
  let g := fun p => ⟪σ p, coneSmoothCoordinateDivergence K hnu.ne' z₀ cov hcov α p⟫_ℝ
  let μ := patchedConeMeasure K nu
  let : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hnu
  have hgcont : Continuous g :=
    (σ.contMDiff.inner_bundle (coneSmoothCoordinateDivergence K hnu.ne' z₀ cov hcov α).contMDiff).continuous
  have hgcompact : HasCompactSupport g := by
    apply hs.mono
    intro p hp
    contrapose! hp
    simp only [mem_support, not_not] at hp ⊢
    simp [g, hp]
  have hgi : Integrable g μ := hgcont.integrable_of_hasCompactSupport hgcompact
  let F (i : Fin 3) := patchedConeOrientedCoefficient K nu z₀
    (complementDirectionalDerivative z₀ (coneGaugeFlux K nu z₀ σ α i) (Pi.single i 1))
  have hF (i : Fin 3) : Integrable (F i) μ ∧ (∫ p, F i p ∂μ) = 0 :=
    patchedCone_integral_coordinateDerivative_eq_zero K hnu.ne' z₀
      (coneGaugeFlux_contMDiff K hnu.ne' z₀ σ α i)
      (coneGaugeFlux_hasCompactSupport K nu z₀ σ α hs i) (Pi.single i 1)
  have hid : (fun p => f p + g p) = (fun p => ∑ i : Fin 3, F i p) := by
    funext p
    rw [show f p + g p = _ from coneGaugeGreen_pointwise K hnu.ne' z₀ A hA hreg σ α p]
    simp only [F, patchedConeOrientedCoefficient, nativeConeCoordinateDensity,
      smul_eq_mul, Finset.mul_sum]
  have hsi : Integrable (fun p => ∑ i : Fin 3, F i p) μ :=
    integrable_finsetSum _ (fun i _ => (hF i).1)
  have hboth : Integrable (fun p => f p + g p) μ := hid ▸ hsi
  have hfi : Integrable f μ := by
    have h := hboth.sub hgi
    exact h.congr (Filter.Eventually.of_forall (fun p => by simp))
  have hz : (∫ p, f p + g p ∂μ) = 0 := by
    rw [hid, integral_finsetSum _ (fun i _ => (hF i).1)]
    simp only [(hF _).2, Finset.sum_const_zero]
  rw [integral_add hfi hgi] at hz
  exact ⟨hfi, hgi, eq_neg_of_add_eq_zero_left hz⟩

end KnotHolonomy.Dots.Development.SphereIntegration
