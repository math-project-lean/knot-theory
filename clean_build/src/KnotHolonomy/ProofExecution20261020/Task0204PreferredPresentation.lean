import KnotHolonomy.ProofExecution20261018.Task0204PreferredIdentification
import KnotHolonomy.Family.DoubleTwistSpatialLongitudeWord
import KnotHolonomy.Handoff20261011.ActualTargetPresentation

/-!
Original 02.04 preferred-presentation consumer. The existing actual spatial
word supplier and separately owned preferred identification are consumed directly.
This source has not been natively verified or adopted in this package.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261020.Task0204.PreferredPresentation
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.ProofContracts20261013.Representation.Preferred

/-- The fixed actual target preferred longitude has the original meridian-flipped model word. -/
theorem preferredPresentationGoal (m : ℕ) (hm : 2 ≤ m) :
    KnotHolonomy.ProofContracts20261013.Representation.Preferred.PreferredPresentationGoal m hm := by
  have htransport :=
    KnotHolonomy.ProofExecution20261018.Task0204.PreferredIdentification.preferredLongitudeTransportGoal m hm
  change TargetActualMeridian.canonicalActualTargetGroupEquiv m hm
      (DoubleTwistCanonicalPeripheral.preferredLongitude m) =
    targetPreferredLongitude m hm at htransport
  change targetPresentation m hm (targetPreferredLongitude m hm) =
    presentedMeridianFlip m (CPresentation.longitude m)
  rw [← htransport, targetPresentation_actualGroupEquiv_apply,
    DoubleTwistSpatialLongitudeWord.actual_preferredLongitude_presentation m hm]

#check @DoubleTwistSpatialLongitudeWord.actual_preferredLongitude_presentation
#print axioms DoubleTwistSpatialLongitudeWord.actual_preferredLongitude_presentation
#check @preferredPresentationGoal
#print axioms preferredPresentationGoal
#print preferredPresentationGoal

end KnotHolonomy.ProofExecution20261020.Task0204.PreferredPresentation
