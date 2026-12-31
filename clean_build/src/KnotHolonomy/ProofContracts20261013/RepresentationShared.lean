import KnotHolonomy.Handoff20261011.ActualTargetFullSelection
import KnotHolonomy.Handoff20261011.ActualTargetFullDomain
import KnotHolonomy.Handoff20261011.ActualTargetBirthPeripheralCocycle

/-! One public dictionary for the existing actual target choices. No new choice is made. -/
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace KnotHolonomy.ProofContracts20261013.Representation.Shared
open KnotHolonomy.Family KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Dots.Development.FlatCorrespondence

abbrev target := @TargetConvention.targetRepresentative
abbrev basepoint := @targetBasepoint
abbrev referencePaths := @targetReferencePaths
abbrev positivePresentation := @targetPresentation
abbrev periodBaseline := @targetPeriodBaseline
abbrev baseline := @targetBaseline
abbrev fullParameter := @fullBirthParameterOpen
abbrev residueInterval := @birthTargetResidueInterval
abbrev fullRepresentation := @targetFullRepresentation
abbrev fullOriginalForm := @targetFullOriginalForm
abbrev fullBeta := @targetFullNativeBeta
abbrev fullGauge := @targetFullNativeGauge
abbrev fullRadius := @targetFullNativeRadius
abbrev fullNativeForm := @targetFullNativeForm
abbrev residueParameter := @targetFullResidueParameter
abbrev residueForm := @targetFullResidueForm
abbrev basedMeridian := @targetBasedMeridian
abbrev framedRadialLongitude := @targetBasedRadialLongitude
abbrev framedRadialPhase := @targetFullLongitudePhase

abbrev radialRadius (m : ℕ) : ℝ := collarBaseRadius (target m)
abbrev radialRadius_pos (m : ℕ) : 0 < radialRadius m := collarBaseRadius_pos (target m)
abbrev radialRadius_lt_tube (m : ℕ) := collarBaseRadius_lt_tube (target m)
abbrev radialWhisker (m : ℕ) :=
  collarRadialWhisker (target m) (basepoint m) (referencePaths m)

/-- A definitional identity of the existing constants, with no second baseline choice. -/
theorem baseline_is_period_toBaseline (m : ℕ) (hm : 2 ≤ m) :
    baseline m hm = (periodBaseline m hm).toBaseline := rfl

abbrev fullBeta_birth := @targetFullNativeBeta_birth
abbrev fullGauge_based := @targetFullNativeGauge_based
abbrev fullGauge_birth := @targetFullNativeGauge_birth
abbrev fullForm_birth := @targetFullNativeForm_birth
abbrev fullForm_holonomy := @targetFullNativeForm_holonomy
abbrev fullForm_collar := @targetFullNativeForm_collar
abbrev positiveMeridian_image := @targetBasedMeridian_image
abbrev actualSource_comparison_keeps_J := @targetFullRepresentation_comp_actualGroupEquiv

end KnotHolonomy.ProofContracts20261013.Representation.Shared
