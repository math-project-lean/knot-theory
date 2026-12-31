import KnotHolonomy.Dots.Development.SphereIntegration.ConeDivergenceGeometry
import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothSectionOperations

/-! Ordinary native covariant divergence for the actual cone metric volume.
The density is the proved coordinate sqrt(det g), with no end weight inserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold Bundle
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def coneSmoothCoordinateDivergence (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    ConeSmoothOneForm K V →ₗ[ℝ] ConeSmoothSection K V :=
  (coneSmoothSectionMultiply K (fun p => (nativeConeCoordinateDensity K nu z₀ p)⁻¹)
    (nativeConeCoordinateDensity_inv_contMDiff K hnu z₀)).comp
    (∑ i : Fin 3,
      (coneSmoothOneFormEvaluate K (fun p => complementCoordinateFrame K z₀ p (Pi.single i 1))
        (complementCoordinateFrame_contMDiff K z₀ (Pi.single i 1))).comp
        ((nativeSmoothD0 cov hcov).comp
          ((coneSmoothSectionMultiply K (nativeConeCoordinateDensity K nu z₀)
            (nativeConeCoordinateDensity_contMDiff K hnu z₀)).comp
            (coneSmoothOneFormEvaluate K (fun p => nativeConeRaisedCoordinate K nu z₀ p i)
              (nativeConeRaisedCoordinate_contMDiff K hnu z₀ i)))))

/-- Literal coordinate divergence, with true inverse-metric vectors and actual volume density. -/
theorem coneSmoothCoordinateDivergence_apply (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ConeSmoothOneForm K V) (p : Complement K) :
    coneSmoothCoordinateDivergence K hnu z₀ cov hcov α p =
      (nativeConeCoordinateDensity K nu z₀ p)⁻¹ • ∑ i : Fin 3,
        cov (fun q => nativeConeCoordinateDensity K nu z₀ q • α q (nativeConeRaisedCoordinate K nu z₀ q i))
          p (complementCoordinateFrame K z₀ p (Pi.single i 1)) := by
  simp only [coneSmoothCoordinateDivergence, LinearMap.comp_apply, LinearMap.sum_apply,
    coneSmoothSectionMultiply_apply, coneSmoothSection_sum_apply,
    coneSmoothOneFormEvaluate_apply, nativeSmoothD0_apply]
  rfl

end KnotHolonomy.Dots.Development.SphereIntegration
