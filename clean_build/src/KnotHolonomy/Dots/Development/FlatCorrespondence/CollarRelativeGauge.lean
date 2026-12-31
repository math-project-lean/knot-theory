import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarPhaseDifference
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarDeckFibers
import KnotHolonomy.Dots.Development.FlatCorrespondence.PhaseComparisonGauge

/-! Constructed relative full-SU2 collar gauges preserve the initial frame
and its unrestricted longitude phase. The actual two deck laws suffice for
genuine descent and joint smoothness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotTubeMap
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {S : Type*} [TopologicalSpace S] (t0 : S) (θ α : S → ℝ) (U : CollarLogCoordinates × S → SU2)

/-- The actual comparison is U_initial exp(phase difference H) U_current⁻¹. -/
def collarRelativeCoverGauge (z : CollarLogCoordinates × S) : SU2 :=
  phaseComparisonGauge (fun z => U (z.1, t0)) U (collarPhaseDifference t0 θ α) z

@[simp] theorem collarRelativeCoverGauge_initial (w : CollarLogCoordinates) :
    collarRelativeCoverGauge t0 θ α U (w, t0) = 1 :=
  phaseComparisonGauge_initial _ _ _ (collarPhaseDifference_initial t0 θ α w) rfl

variable
  (hL : ∀ w t, U (w + (2 * Real.pi, (0, 0)), t) = U (w, t) * Family.SU2Characters.meridian (α t))
  (hM : ∀ w t, U (w + (0, (0, 2 * Real.pi)), t) = U (w, t) * Family.SU2Characters.meridian (θ t))

include hL in
theorem collarRelativeCoverGauge_longitude (w : CollarLogCoordinates) (t : S) :
    collarRelativeCoverGauge t0 θ α U (w + (2 * Real.pi, (0, 0)), t) =
      collarRelativeCoverGauge t0 θ α U (w, t) :=
  phaseComparisonGauge_deck (fun z : CollarLogCoordinates × S => U (z.1, t0)) U
    (collarPhaseDifference t0 θ α) (fun z => (z.1 + (2 * Real.pi, (0, 0)), z.2))
    (α t0) (α t) (x := (w, t)) (hL w t0) (hL w t) (collarPhaseDifference_longitude t0 θ α w t)

include hM in
theorem collarRelativeCoverGauge_meridian (w : CollarLogCoordinates) (t : S) :
    collarRelativeCoverGauge t0 θ α U (w + (0, (0, 2 * Real.pi)), t) =
      collarRelativeCoverGauge t0 θ α U (w, t) :=
  phaseComparisonGauge_deck (fun z : CollarLogCoordinates × S => U (z.1, t0)) U
    (collarPhaseDifference t0 θ α) (fun z => (z.1 + (0, (0, 2 * Real.pi)), z.2))
    (θ t0) (θ t) (x := (w, t)) (hM w t0) (hM w t) (collarPhaseDifference_meridian t0 θ α w t)

/-- A concrete gauge on the genuine punctured collar, using the existing
descent construction. No globally smooth argument is selected. -/
def collarRelativeGauge (R : ℝ) : collarSourceOpen R × S → SU2 :=
  collarDescendedSU2Family R (collarRelativeCoverGauge t0 θ α U)

@[simp] theorem collarRelativeGauge_initial (R : ℝ) (x : collarSourceOpen R) :
    collarRelativeGauge t0 θ α U R (x, t0) = 1 :=
  collarRelativeCoverGauge_initial t0 θ α U _

include hL hM in
theorem collarRelativeGauge_cover (R : ℝ) (hR : 0 < R) (w : CollarLogCoordinates) (t : S) :
    collarRelativeGauge t0 θ α U R (collarOpenCover R hR w, t) =
      collarRelativeCoverGauge t0 θ α U (w, t) :=
  collarDescendedSU2Family_cover R hR _
    (collarSU2Family_fiber_invariant_of_periods R hR _
      (collarRelativeCoverGauge_longitude t0 θ α U hL)
      (collarRelativeCoverGauge_meridian t0 θ α U hM)) w t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E H')
  [ChartedSpace H' S]

theorem collarRelativeCoverGauge_contMDiff
    (hθ : ContMDiff J 𝓘(ℝ, ℝ) ∞ θ) (hα : ContMDiff J 𝓘(ℝ, ℝ) ∞ α)
    (hU : ContMDiff ((𝓘(ℝ, CollarLogCoordinates)).prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z => (U z : Matrix2))) :
    ContMDiff ((𝓘(ℝ, CollarLogCoordinates)).prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z => (collarRelativeCoverGauge t0 θ α U z : Matrix2)) :=
  phaseComparisonGauge_contMDiff _ _ _ _ (hU.comp (contMDiff_fst.prodMk contMDiff_const)) hU
    (collarPhaseDifference_contMDiff t0 θ α J hθ hα)

include hL hM in
/-- Genuine joint smoothness on the actual collar, with the initial gauge
literally one. The full deck factors remain hypotheses until identified with
the actual family representation by the preceding construction. -/
theorem collarRelativeGauge_contMDiff (R : ℝ) (hR : 0 < R)
    (hθ : ContMDiff J 𝓘(ℝ, ℝ) ∞ θ) (hα : ContMDiff J 𝓘(ℝ, ℝ) ∞ α)
    (hU : ContMDiff ((𝓘(ℝ, CollarLogCoordinates)).prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z => (U z : Matrix2))) :
    ContMDiff (sourceModel.prod J) 𝓘(ℝ, Matrix2) ∞
      (fun z => (collarRelativeGauge t0 θ α U R z : Matrix2)) :=
  collarDescendedSU2Family_contMDiff_of_periods R hR J _
    (collarRelativeCoverGauge_longitude t0 θ α U hL)
    (collarRelativeCoverGauge_meridian t0 θ α U hM)
    (collarRelativeCoverGauge_contMDiff t0 θ α U J hθ hα hU)

end KnotHolonomy.Dots.Development.FlatCorrespondence
