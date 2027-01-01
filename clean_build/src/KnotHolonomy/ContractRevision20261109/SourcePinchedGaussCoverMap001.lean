import KnotHolonomy.ContractRevision20261109.SourceComplexOverlapEquiv001
import KnotHolonomy.ContractRevision20261109.SourceAmbientFourCover001

/-! The actual pinched normal difference respects the two actual open
covers. On their overlap the displayed oriented spatial projection is
EXACTLY the original B-minus-A Gauss map on the same ordered two circles.
Positive radial factors cancel; no orientation class is redefined. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ContractRevision20261109.SourcePinchedGaussCoverMap001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open SourceOrientedAffineSphereHomotopy SourcePinchedAffineDifference SourceCapPinchedGaussPair
open SourceComplexProductCover001 SourceAmbientFourCover001 SourceOriginalCircleTorus001
open SourcePuncturedComplexRadial

theorem orientedSpatialPart_pinched (A B : C(Circle,RawSpace)) (z w : ℂ)
    (hz : z≠0) (hw : w≠0) :
    orientedSpatialPart (pinchedAffineDifference A B (z,w))=
      (‖z‖*‖w‖) • circleGaussDifference A B
        (puncturedRadial ⟨z,hz⟩,puncturedRadial ⟨w,hw⟩) := by
  rw [pinchedAffineDifference_literal A B z w hz hw]
  ext i
  fin_cases i <;> simp [orientedSpatialPart,circleGaussDifference,
    r3ToE3_apply,PiLp.smul_apply,PiLp.sub_apply] <;> ring

theorem orientedSpatialPart_pinched_ne_zero (A B : C(Circle,RawSpace))
    (h : ∀c e,A c≠B e) (z w : ℂ) (hz : z≠0) (hw : w≠0) :
    orientedSpatialPart (pinchedAffineDifference A B (z,w))≠0 := by
  rw [orientedSpatialPart_pinched A B z w hz hw]
  exact smul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw))
    (circleGaussDifference_ne_zero A B h _)

def pinchedPunctureMap (A B : C(Circle,RawSpace)) (h : ∀c e,A c≠B e) :
    C(ComplexProductPuncture,AmbientFourPuncture) :=
  (TopPair.Hom.snd (pinchedAffinePair A B h)).hom

theorem pinchedPunctureMap_value (A B : C(Circle,RawSpace)) (h : ∀c e,A c≠B e)
    (z : ComplexProductPuncture) :
    (pinchedPunctureMap A B h z).val=pinchedAffineDifference A B z.val := rfl

theorem pinchedMapsToPositive (A B : C(Circle,RawSpace)) (h : ∀c e,A c≠B e) :
    MapsTo (pinchedPunctureMap A B h) complexLeftOpen ambientPositiveOpen := by
  intro z hz
  change z.val.1≠0 at hz
  change 0<pinchedAffineDifference A B z.val 0 ∨
    orientedSpatialPart (pinchedAffineDifference A B z.val)≠0
  rw [pinchedAffineDifference_first]
  by_cases hw:z.val.2=0
  · left
    simpa [hw] using norm_pos_iff.mpr hz
  · exact Or.inr (orientedSpatialPart_pinched_ne_zero A B h z.val.1 z.val.2 hz hw)

theorem pinchedMapsToNegative (A B : C(Circle,RawSpace)) (h : ∀c e,A c≠B e) :
    MapsTo (pinchedPunctureMap A B h) complexRightOpen ambientNegativeOpen := by
  intro z hw
  change z.val.2≠0 at hw
  change pinchedAffineDifference A B z.val 0<0 ∨
    orientedSpatialPart (pinchedAffineDifference A B z.val)≠0
  rw [pinchedAffineDifference_first]
  by_cases hz:z.val.1=0
  · left
    exact sub_neg.mpr (by simpa [hz] using norm_pos_iff.mpr hw)
  · exact Or.inr (orientedSpatialPart_pinched_ne_zero A B h z.val.1 z.val.2 hz hw)

def pinchedOverlapMap (A B : C(Circle,RawSpace)) (h : ∀c e,A c≠B e) :
    C(complexOverlapOpen,ambientEquatorOpen) :=
  ⟨((pinchedMapsToPositive A B h).inter_inter (pinchedMapsToNegative A B h)).restrict,
    (pinchedPunctureMap A B h).continuous.restrict
      ((pinchedMapsToPositive A B h).inter_inter (pinchedMapsToNegative A B h))⟩

theorem pinchedOverlapMap_value (A B : C(Circle,RawSpace)) (h : ∀c e,A c≠B e)
    (z : complexOverlapOpen) :
    (pinchedOverlapMap A B h z).val.val=pinchedAffineDifference A B z.val.val := rfl

theorem normalized_positive_smul (r : ℝ) (hr : 0<r) (v : E3) :
    ‖r • v‖⁻¹ • (r • v)=‖v‖⁻¹ • v := by
  rw [norm_smul,Real.norm_of_nonneg hr.le,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]

theorem pinchedOverlap_original_Gauss (A B : C(Circle,RawSpace)) (h : ∀c e,A c≠B e) :
    ambientEquatorProjection.comp (pinchedOverlapMap A B h)=
      (circleGaussMap A B h).comp complexOverlapTorus := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change (ambientEquatorProjection (pinchedOverlapMap A B h z):E3)=
    (circleGaussMap A B h (complexOverlapTorus z):E3)
  rw [ambientEquatorProjection_value,circleGaussMap_spec,pinchedOverlapMap_value,
    orientedSpatialPart_pinched A B z.val.val.1 z.val.val.2 z.property.1 z.property.2]
  exact normalized_positive_smul (‖z.val.val.1‖*‖z.val.val.2‖)
    (mul_pos (norm_pos_iff.mpr z.property.1) (norm_pos_iff.mpr z.property.2)) _

#print axioms pinchedMapsToPositive
#print axioms pinchedMapsToNegative
#print axioms pinchedOverlap_original_Gauss
end KnotHolonomy.ContractRevision20261109.SourcePinchedGaussCoverMap001
