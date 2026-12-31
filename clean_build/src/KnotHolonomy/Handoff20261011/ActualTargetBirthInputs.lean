import KnotHolonomy.Handoff20261011.ActualTargetPresentation
import KnotHolonomy.Handoff20261011.CanonicalCollarMeridian

/-!
# Native birth inputs on the literal target knot

The target knot, boundary basepoint, annular reference paths and positive
presentation are the previously constructed geometric objects.  In particular,
the positive collar-meridian condition is an output depending only on `m` and
`2 ≤ m`.  The actual-to-target comparison retains the presented meridian flip;
it does not identify the pulled-back target representation with the old
unflipped source representation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs

open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open TargetConvention CanonicalCollarMeridian

/-- The actual target's unchanged canonical boundary basepoint. -/
abbrev targetBasepoint (m : ℕ) : Complement (targetRepresentative m) :=
  canonicalBasepoint (targetRepresentative m)

/-- The fixed native annular path family, including its distinguished collar path. -/
abbrev targetReferencePaths (m : ℕ) :
    (x : Complement (targetRepresentative m)) →
      Path.Homotopic.Quotient (targetBasepoint m) x :=
  canonicalCollarReferencePaths (targetRepresentative m)

/-- The previously constructed positive presentation at this same basepoint. -/
abbrev targetPresentation (m : ℕ) (hm : 2 ≤ m) :
    FundamentalGroup (Complement (targetRepresentative m)) (targetBasepoint m) ≃*
      CPresentation.Presented m :=
  ActualTargetPresentation.canonicalTargetPresentation m hm

/-- The exact positive-meridian input of the normalized birth factories is
constructed from the canonical annulus and the actual positive presentation. -/
theorem targetCollarMeridian (m : ℕ) (hm : 2 ≤ m) :
    targetPresentation m hm
      (basedRadialMeridian (targetRepresentative m) (targetBasepoint m)
        (collarBaseRadius (targetRepresentative m))
        (collarBaseRadius_pos (targetRepresentative m))
        (collarBaseRadius_lt_tube (targetRepresentative m)) 1
        (collarRadialWhisker (targetRepresentative m) (targetBasepoint m)
          (targetReferencePaths m))) = CPresentation.meridian m := by
  exact (congrArg (targetPresentation m hm)
    (canonicalCollarMeridian_eq_complementMeridian (targetRepresentative m))).trans
      (ActualTargetPresentation.canonicalTargetPresentation_meridian m hm)

/-- Keep the composite equivalence folded until its inverse cancellation is
proved.  This generic identity does not reduce the geometric equivalence's
construction when it is later specialized to the actual complement. -/
theorem foldedPresentation_apply
    {G T C Q : Type*} [Group G] [Group T] [Group C] [Group Q]
    (F : G ≃* T) (P : G ≃* C) (J : C ≃* Q) (g : G) :
    ((F.symm.trans P).trans J) (F g) = J (P g) := by
  simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- The same folded cancellation as literal full group maps. -/
theorem foldedPresentation_comp
    {G T C Q : Type*} [Group G] [Group T] [Group C] [Group Q]
    (F : G ≃* T) (P : G ≃* C) (J : C ≃* Q) :
    ((F.symm.trans P).trans J).toMonoidHom.comp F.toMonoidHom =
      J.toMonoidHom.comp P.toMonoidHom := by
  ext g
  exact foldedPresentation_apply F P J g

/-- The target presentation pulled back to the actual source group contains
the proved meridian flip `J`, after the old positive source presentation. -/
theorem targetPresentation_actualGroupEquiv_apply (m : ℕ) (hm : 2 ≤ m)
    (γ : ComplementGroup (OrientedDoubleTwistEmbedding.actualRepresentative m)) :
    targetPresentation m hm (TargetActualMeridian.canonicalActualTargetGroupEquiv m hm γ) =
      presentedMeridianFlip m
        (DoubleTwistPresentationComparison.positiveComplementPi1EquivCPresentation m γ) :=
  foldedPresentation_apply (TargetActualMeridian.canonicalActualTargetGroupEquiv m hm)
    (DoubleTwistPresentationComparison.positiveComplementPi1EquivCPresentation m)
    (presentedMeridianFlip m) γ

/-- The same comparison holds as literal full group maps, without suppressing `J`. -/
theorem targetPresentation_comp_actualGroupEquiv (m : ℕ) (hm : 2 ≤ m) :
    (targetPresentation m hm).toMonoidHom.comp
      (TargetActualMeridian.canonicalActualTargetGroupEquiv m hm).toMonoidHom =
      (presentedMeridianFlip m).toMonoidHom.comp
        (DoubleTwistPresentationComparison.positiveComplementPi1EquivCPresentation m).toMonoidHom :=
  foldedPresentation_comp (TargetActualMeridian.canonicalActualTargetGroupEquiv m hm)
    (DoubleTwistPresentationComparison.positiveComplementPi1EquivCPresentation m)
    (presentedMeridianFlip m)

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
