import KnotHolonomy.Dots.Development.SphereIntegration.ComplementTubeBall

/-! A measurable normal-coordinate extension, without any assertion that the
totalized tube inverse is globally continuous or measurable. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric MeasureTheory
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- Actual normal coordinate on the true punctured tube, zero elsewhere. -/
def nativeTubeNormal (K : Representative) : Complement K → E2 := by
  classical
  exact (puncturedTube K).piecewise (fun p => (tubeInverse K p).2) (fun _ => 0)

theorem nativeTubeNormal_measurable (K : Representative) : Measurable (nativeTubeNormal K) := by
  classical
  exact ((tubeInverse_contMDiffOn K).continuousOn.snd).measurable_piecewise
    continuousOn_const (puncturedTube_isOpen K).measurableSet

theorem nativeTubeNormal_eq (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) : nativeTubeNormal K p = (tubeInverse K p).2 := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hp

theorem nativeTubeNormal_polar (K : Representative) (s : TubeAngle)
    (r : TubeRadial K) (z : TubeAngle) :
    nativeTubeNormal K (tubePolarPoint K s r z) =
      (r : ℝ) • circleCoordinates (AddCircle.homeomorphCircle' z) := by
  rw [nativeTubeNormal_eq K (tubePolarPoint_mem_tube K s r z), tubeInverse_tubePolarPoint]

end KnotHolonomy.Dots.Development.SphereIntegration
