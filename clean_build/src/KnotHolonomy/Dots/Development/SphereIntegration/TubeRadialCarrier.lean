import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubePolarMeasure
import KnotHolonomy.Dots.Development.SingularAnalysis.WeightedTube

/-! The proved native round integral on the existing positive-radius subtype
used in SingularAnalysis. No replacement of that carrier or its measure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.SingularAnalysis

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Actual punctured tube point, using the previously fixed Fourier cylinder. -/
def tubePolarPoint (K : Representative) (s : TubeAngle) (r : TubeRadial K) (z : TubeAngle) :
    Complement K := (fourierPolarCylinder K ((0, (s, r)), z)).2

@[simp] theorem tubePolarPoint_coe (K : Representative) (s : TubeAngle)
    (r : TubeRadial K) (z : TubeAngle) :
    (tubePolarPoint K s r z : S3) = tubeMap K (AddCircle.homeomorphCircle' s,
      (r : ℝ) • circleCoordinates (AddCircle.homeomorphCircle' z)) := rfl

theorem tubePolarPoint_continuous (K : Representative) :
    Continuous (fun p : TubeAngle × (TubeRadial K × TubeAngle) => tubePolarPoint K p.1 p.2.1 p.2.2) := by
  exact continuous_snd.comp ((fourierPolarCylinder_continuous K).comp (by fun_prop))

/-- The native round sphere measure expressed on the unchanged radial subtype. -/
theorem toSphere_lintegral_tube_radialCarrier (K : Representative)
    (f : S3 → ENNReal) (hf : Measurable f) :
    (∫⁻ p in tubeBallImage K (tubeRadius K), f p ∂(volume : Measure E4).toSphere) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) * ∫⁻ s : TubeAngle,
        (∫⁻ r : TubeRadial K, ENNReal.ofReal (r : ℝ) *
          (∫⁻ z : TubeAngle, ENNReal.ofReal (tubeCartesianJacobian K
            (AddCircle.homeomorphCircle' s, (r : ℝ) • circleCoordinates (AddCircle.homeomorphCircle' z))) *
              f (tubePolarPoint K s r z) ∂AddCircle.haarAddCircle) ∂tubeRadialMeasure K)
          ∂AddCircle.haarAddCircle := by
  rw [toSphere_lintegral_tube_haarPolar K le_rfl f hf]
  congr 1
  apply lintegral_congr
  intro s
  exact (lintegral_subtype_comap measurableSet_Ioo _).symm

end KnotHolonomy.Dots.Development.SphereIntegration
