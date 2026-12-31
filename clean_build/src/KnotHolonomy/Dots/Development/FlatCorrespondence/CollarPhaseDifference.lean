import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarNativeDomain

/-! A literal real phase difference relative to the initial parameter. Both
angular increments are retained; the initial longitude phase is unrestricted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Manifold
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {S : Type*} (t0 : S) (θ α : S → ℝ)

/-- Longitude is the first coordinate and normal angle the final coordinate
of the unchanged log-polar collar. -/
def collarPhaseDifference (z : CollarLogCoordinates × S) : ℝ :=
  (α z.2 - α t0) / (2 * Real.pi) * z.1.1 +
    (θ z.2 - θ t0) / (2 * Real.pi) * z.1.2.2

@[simp] theorem collarPhaseDifference_initial (w : CollarLogCoordinates) :
    collarPhaseDifference t0 θ α (w, t0) = 0 := by
  simp [collarPhaseDifference]

/-- The longitude increment is the exact real difference, without quotienting
by an integer or imposing a zero initial longitude. -/
theorem collarPhaseDifference_longitude (w : CollarLogCoordinates) (t : S) :
    collarPhaseDifference t0 θ α (w + (2 * Real.pi, (0, 0)), t) =
      collarPhaseDifference t0 θ α (w, t) + α t - α t0 := by
  dsimp [collarPhaseDifference]
  field_simp
  ring

/-- The normal increment keeps the positive normal-circle orientation. -/
theorem collarPhaseDifference_meridian (w : CollarLogCoordinates) (t : S) :
    collarPhaseDifference t0 θ α (w + (0, (0, 2 * Real.pi)), t) =
      collarPhaseDifference t0 θ α (w, t) + θ t - θ t0 := by
  dsimp [collarPhaseDifference]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E H')
  [TopologicalSpace S] [ChartedSpace H' S]

/-- Genuine joint smoothness of the constructed phase on the universal
log-polar collar and the actual parameter manifold. -/
theorem collarPhaseDifference_contMDiff
    (hθ : ContMDiff J 𝓘(ℝ, ℝ) ∞ θ) (hα : ContMDiff J 𝓘(ℝ, ℝ) ∞ α) :
    ContMDiff ((𝓘(ℝ, CollarLogCoordinates)).prod J) 𝓘(ℝ, ℝ) ∞
      (collarPhaseDifference t0 θ α) := by
  have hL : ContMDiff ((𝓘(ℝ, CollarLogCoordinates)).prod J) 𝓘(ℝ, ℝ) ∞
      (fun z : CollarLogCoordinates × S => z.1.1) :=
    (show ContDiff ℝ ∞ (fun w : CollarLogCoordinates => w.1) from contDiff_fst).contMDiff.comp contMDiff_fst
  have hN : ContMDiff ((𝓘(ℝ, CollarLogCoordinates)).prod J) 𝓘(ℝ, ℝ) ∞
      (fun z : CollarLogCoordinates × S => z.1.2.2) :=
    (show ContDiff ℝ ∞ (fun w : CollarLogCoordinates => w.2.2) from
      contDiff_snd.comp contDiff_snd).contMDiff.comp contMDiff_fst
  exact (((hα.comp contMDiff_snd).sub contMDiff_const).div_const _).mul hL |>.add
    ((((hθ.comp contMDiff_snd).sub contMDiff_const).div_const _).mul hN)

end KnotHolonomy.Dots.Development.FlatCorrespondence
