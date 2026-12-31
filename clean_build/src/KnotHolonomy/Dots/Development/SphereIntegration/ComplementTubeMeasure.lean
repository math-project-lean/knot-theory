import KnotHolonomy.Dots.Development.SphereIntegration.ComplementExtension
import KnotHolonomy.Dots.Development.SphereIntegration.TubeRadialCarrier

/-! Actual native punctured-complement measure on the already fixed weighted
analysis carriers. Zero extension makes no knot-nullness assumption necessary. -/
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

/-- The actual open tube subset of the literal knot complement. -/
def complementTube (K : Representative) : Set (Complement K) :=
  (fun p : Complement K => (p : S3)) ⁻¹' tubeBallImage K (tubeRadius K)

theorem complementTube_isOpen (K : Representative) : IsOpen (complementTube K) :=
  (tubeBallImage_isOpen K le_rfl).preimage continuous_subtype_val

/-- Native complement tube integral on the fixed longitudinal, radial and
meridional carriers, with both Haar normalizations and the true Jacobian. -/
theorem complementMeasure_lintegral_tube_haarPolar (K : Representative)
    (f : Complement K → ENNReal) (hf : Measurable f) :
    (∫⁻ p in complementTube K, f p ∂complementMeasure K) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) * ∫⁻ s : TubeAngle,
        (∫⁻ r : TubeRadial K, ENNReal.ofReal (r : ℝ) *
          (∫⁻ z : TubeAngle, ENNReal.ofReal (tubeCartesianJacobian K
            (AddCircle.homeomorphCircle' s, (r : ℝ) • circleCoordinates (AddCircle.homeomorphCircle' z))) *
              f (tubePolarPoint K s r z) ∂AddCircle.haarAddCircle) ∂tubeRadialMeasure K)
          ∂AddCircle.haarAddCircle := by
  rw [complementTube, complementMeasure_setLIntegral_extendZero K _
    (tubeBallImage_isOpen K le_rfl).measurableSet f hf,
    toSphere_lintegral_tube_radialCarrier K _ (complementExtendZero_measurable K f hf)]
  simp only [complementExtendZero_coe]

end KnotHolonomy.Dots.Development.SphereIntegration
