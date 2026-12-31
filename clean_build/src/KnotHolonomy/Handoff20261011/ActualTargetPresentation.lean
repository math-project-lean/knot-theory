import KnotHolonomy.Handoff20261011.TargetActualMeridian
import KnotHolonomy.Family.DoubleTwistPresentationComparison
import KnotHolonomy.Handoff20261011.PresentedMeridianFlip

/-!
# Positive presentation of the literal canonical target group

The canonical actual-to-target map reverses the positive meridian. Its inverse,
followed by the existing positive actual presentation and the proved presented
meridian flip, gives a positive presentation of the target group. The target
basepoint is the existing canonical boundary basepoint. No longitude or
arbitrary basepoint identification is asserted here.
-/

noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.Handoff20261011.ActualTargetPresentation

open KnotHolonomy.Family
open TargetConvention KnotExteriorPeripheralLoops

/-- The inverse of the fixed actual-to-target map sends the target meridian
    to the inverse of the actual positive meridian. -/
theorem canonicalActualTargetGroupEquiv_symm_meridian (m : ℕ) (hm : 2 ≤ m) :
    (TargetActualMeridian.canonicalActualTargetGroupEquiv m hm).symm
      (complementMeridian (targetRepresentative m)) =
        (complementMeridian (OrientedDoubleTwistEmbedding.actualRepresentative m))⁻¹ := by
  let F := TargetActualMeridian.canonicalActualTargetGroupEquiv m hm
  have h : F
      ((complementMeridian (OrientedDoubleTwistEmbedding.actualRepresentative m))⁻¹) =
        complementMeridian (targetRepresentative m) := by
    rw [map_inv, TargetActualMeridian.canonicalActualTargetGroupEquiv_meridian, inv_inv]
  have hs := congrArg F.symm h
  simpa only [MulEquiv.symm_apply_apply] using hs.symm

/-- The canonical target group presentation before correcting meridian orientation. -/
def canonicalTargetPresentationMinus (m : ℕ) (hm : 2 ≤ m) :
    ComplementGroup (targetRepresentative m) ≃* CPresentation.Presented m :=
  (TargetActualMeridian.canonicalActualTargetGroupEquiv m hm).symm.trans
    (DoubleTwistPresentationComparison.positiveComplementPi1EquivCPresentation m)

/-- This specific intermediate presentation sends the target positive meridian
    to the inverse of the presentation meridian. -/
theorem canonicalTargetPresentationMinus_meridian (m : ℕ) (hm : 2 ≤ m) :
    canonicalTargetPresentationMinus m hm (complementMeridian (targetRepresentative m)) =
      (CPresentation.meridian m)⁻¹ := by
  change DoubleTwistPresentationComparison.positiveComplementPi1EquivCPresentation m
    ((TargetActualMeridian.canonicalActualTargetGroupEquiv m hm).symm
      (complementMeridian (targetRepresentative m))) = _
  rw [canonicalActualTargetGroupEquiv_symm_meridian, map_inv,
    DoubleTwistPresentationComparison.positiveComplementPi1EquivCPresentation_meridian]

/-- The literal canonical target group has a positive presentation, using only
    the parameter and its range assumption. -/
def canonicalTargetPresentation (m : ℕ) (hm : 2 ≤ m) :
    ComplementGroup (targetRepresentative m) ≃* CPresentation.Presented m :=
  (canonicalTargetPresentationMinus m hm).trans (presentedMeridianFlip m)

/-- The new target presentation sends its canonical positive meridian to the
    positive presentation meridian. -/
theorem canonicalTargetPresentation_meridian (m : ℕ) (hm : 2 ≤ m) :
    canonicalTargetPresentation m hm (complementMeridian (targetRepresentative m)) =
      CPresentation.meridian m := by
  change presentedMeridianFlip m
    (canonicalTargetPresentationMinus m hm
      (complementMeridian (targetRepresentative m))) = _
  rw [canonicalTargetPresentationMinus_meridian, presentedMeridianFlip_inverse_meridian]

end KnotHolonomy.Handoff20261011.ActualTargetPresentation
