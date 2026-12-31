import KnotHolonomy.Dots.Development.ReferenceConnection.GlobalForm
import KnotHolonomy.Dots.Development.ManifoldConnections.ComplementRegularity

/-!
# The constructed reference form in the actual complement chart-curvature API

No second local curvature definition is introduced. Smoothness and overlap are
specializations of the proved canonical API. Vanishing is proved outside the
smaller cutoff region by an actual germ argument. A global curvature tensor or
compact-annulus support theorem is not asserted by this module.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections

/-- The constructed actual reference has smooth coefficients in every genuine chart domain. -/
theorem referenceChart_contDiffOn (K : Representative) (omega : ℝ) (a : Complement K) :
    ContDiffOn ℝ ∞ (complementChartForm K (referenceConnection K omega) a)
      (extChartAt (𝓡 3) a).target :=
  complementChartForm_contDiffOn K _ (referenceConnection_contMDiff K omega) a

/-- The existing coordinate curvature has its proved genuine chart overlap law
for this actual constructed reference, with no regularity certificate supplied. -/
theorem referenceChart_curvature_overlap (K : Representative) (omega : ℝ) (a b : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (complementTransition K a b).source)
    (u w : ComplementCoordinates) :
    matrixFormCurvature (complementChartForm K (referenceConnection K omega) a) x u w =
      matrixFormCurvature (complementChartForm K (referenceConnection K omega) b)
        (complementTransition K a b x)
        (fderiv ℝ (complementTransition K a b) x u)
        (fderiv ℝ (complementTransition K a b) x w) :=
  matrixFormCurvature_complementChartForm_overlap_of_smooth K _
    (referenceConnection_contMDiff K omega) a b hx u w

/-- Outside the closed cutoff region, actual coordinate coefficients vanish as a germ. -/
theorem referenceChart_eventually_zero_outside (K : Representative) (omega : ℝ) (a : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (hc : (extChartAt (𝓡 3) a).symm x ∉ cutoffRegion K) :
    complementChartForm K (referenceConnection K omega) a =ᶠ[𝓝 x] 0 := by
  have hinv := (complementChartInverse_contMDiffAt K a hx).continuousAt
  have hn := hinv.preimage_mem_nhds ((cutoffRegion_isClosed K).isOpen_compl.mem_nhds hc)
  filter_upwards [hn] with y hy
  apply ContinuousLinearMap.ext
  intro u
  change referenceConnection K omega ((extChartAt (𝓡 3) a).symm y)
    (mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)) = 0
  rw [referenceConnection_eq_zero_outside_cutoff K omega hy, zero_apply]

/-- Actual existing chart curvature vanishes off the cutoff region by differentiating its zero germ. -/
theorem referenceChart_curvature_zero_outside (K : Representative) (omega : ℝ) (a : Complement K)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (hc : (extChartAt (𝓡 3) a).symm x ∉ cutoffRegion K) (u w : ComplementCoordinates) :
    matrixFormCurvature (complementChartForm K (referenceConnection K omega) a) x u w = 0 := by
  rw [matrixFormCurvature_congr_of_eventuallyEq (referenceChart_eventually_zero_outside K omega a hx hc) u w]
  simp [matrixFormCurvature]

/-- In particular, the actual centered-chart curvature is zero outside the cutoff region. -/
theorem referenceCenteredChart_curvature_zero_outside (K : Representative) (omega : ℝ)
    (p : Complement K) (hp : p ∉ cutoffRegion K) (u w : ComplementCoordinates) :
    matrixFormCurvature (complementChartForm K (referenceConnection K omega) p)
      (extChartAt (𝓡 3) p p) u w = 0 := by
  apply referenceChart_curvature_zero_outside K omega p (mem_extChartAt_target p) _ u w
  simpa only [extChartAt_to_inv] using hp

end KnotHolonomy.Dots.Development.ReferenceConnection
