import KnotHolonomy.Dots.Development.SphereIntegration.TubeNormalMeasurable

/-! A measurable full source-coordinate extension, using only the genuine punctured tube inverse. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric MeasureTheory
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- The canonical Borel measurable structure of the unchanged actual tube source. -/
abbrev nativeTubeSourceBorel : MeasurableSpace Source := borel Source
attribute [local instance] nativeTubeSourceBorel

/-- The chosen internal measurable structure is literally the Borel structure. -/
theorem nativeTubeSourceBorelSpace : BorelSpace Source := ⟨rfl⟩
attribute [local instance] nativeTubeSourceBorelSpace

/-- Full actual source coordinate on the punctured tube, with a fixed harmless value elsewhere. -/
def nativeTubeSourceCoordinates (K : Representative) : Complement K → Source := by
  classical
  exact (puncturedTube K).piecewise (tubeInverse K) (fun _ => (1, 0))

theorem nativeTubeSourceCoordinates_measurable (K : Representative) : Measurable (nativeTubeSourceCoordinates K) := by
  classical
  exact (tubeInverse_contMDiffOn K).continuousOn.measurable_piecewise
    continuousOn_const (puncturedTube_isOpen K).measurableSet

theorem nativeTubeSourceCoordinates_eq (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) : nativeTubeSourceCoordinates K p = tubeInverse K p := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hp

theorem nativeTubeSourceCoordinates_polar (K : Representative) (s : TubeAngle)
    (r : TubeRadial K) (z : TubeAngle) :
    nativeTubeSourceCoordinates K (tubePolarPoint K s r z) =
      (AddCircle.homeomorphCircle' s, (r : ℝ) • circleCoordinates (AddCircle.homeomorphCircle' z)) := by
  rw [nativeTubeSourceCoordinates_eq K (tubePolarPoint_mem_tube K s r z), tubeInverse_tubePolarPoint]

end KnotHolonomy.Dots.Development.SphereIntegration
