import KnotHolonomy.ProofExecution20261018.Task0204PreferredBoundaryTransport

/-!
Direct source-only consumer for original 02.04's fixed preferred-longitude equality.
Its preferred boundary transport supplier is a separate verification dependency;
this file supplies no replacement boundary premise and asserts no standalone acceptance.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261018.Task0204.PreferredIdentification
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofContracts20261013.Representation.Preferred

/-- The actual transported source longitude is identified inside the fixed target boundary torus. -/
theorem preferredLongitudeTransportGoal (m : ℕ) (hm : 2 ≤ m) :
    KnotHolonomy.ProofContracts20261013.Representation.Preferred.PreferredLongitudeTransportGoal m hm := by
  obtain ⟨q, hcore, hboundary⟩ :=
    KnotHolonomy.ProofExecution20261018.Task0204.PreferredBoundaryTransport.preferredBoundaryTransportGoal m hm
  have himageZero : Abelianization.of
      (TargetActualMeridian.canonicalActualTargetGroupEquiv m hm
        (DoubleTwistCanonicalPeripheral.preferredLongitude m)) = 1 := by
    have hmap := congrArg
      (Abelianization.map
        (TargetActualMeridian.canonicalActualTargetGroupEquiv m hm).toMonoidHom)
      (DoubleTwistCanonicalPeripheral.preferredLongitude_abelianization_zero m)
    simpa only [Abelianization.map_of, map_one, MulEquiv.coe_toMonoidHom] using hmap
  have hqzero : Abelianization.of
      (boundaryComplementHom (targetRepresentative m) q) = 1 := by
    rw [hboundary]
    exact himageZero
  have hq : q = targetPreferredBoundaryClass m hm :=
    targetPreferredBoundaryClass_unique m hm q hcore hqzero
  change TargetActualMeridian.canonicalActualTargetGroupEquiv m hm
      (DoubleTwistCanonicalPeripheral.preferredLongitude m) = targetPreferredLongitude m hm
  calc
    TargetActualMeridian.canonicalActualTargetGroupEquiv m hm
        (DoubleTwistCanonicalPeripheral.preferredLongitude m) =
      boundaryComplementHom (targetRepresentative m) q := hboundary.symm
    _ = boundaryComplementHom (targetRepresentative m)
        (targetPreferredBoundaryClass m hm) :=
      congrArg (boundaryComplementHom (targetRepresentative m)) hq
    _ = targetPreferredLongitude m hm := rfl

#check preferredLongitudeTransportGoal
#print axioms preferredLongitudeTransportGoal
#print preferredLongitudeTransportGoal

end KnotHolonomy.ProofExecution20261018.Task0204.PreferredIdentification
