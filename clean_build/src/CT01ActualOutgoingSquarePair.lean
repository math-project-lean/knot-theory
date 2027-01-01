import CT01ActualOutgoingPointExcision
import CT01NativeSquareRadial
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingSquarePair
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031047 GP031049 GP031050 GP031055 GP031058
open CT01CurrentOutgoingPhysicalProductCollar CT01CurrentOutgoingClosedMembership
open CT01CurrentLiteralSourceCircleHomeomorph CT01CurrentSurfaceCompactCoverPullback
open CT01OutgoingCutSignedClosure
attribute [local instance] quotientTopology
open CT01ActualRetainedClockAngleSquare CT01CurrentOutgoingPhysicalProductCollar
open CategoryTheory
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

open CT01ActualOutgoingOpenSquare CT01OriginalOutgoingPointedProduct
open DifferentialGeometry.Topology
open CategoryTheory
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "J" => (Ioo (0:ℝ) 1)

open CT01ActualOutgoingPointExcision CT01NativeSquareRadial
local notation "Q" => unitInterval × unitInterval

def exactNativeSquarePosting (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) : C(Q,Y) :=
  (CT01OutgoingCutSignedClosure.retainedMap x d G).comp
    (outgoingRetainedSquare x d G t η hη hlt)

def nativeSquareInterior : Set Q := {w | w.1.val ∈ J ∧ w.2.val ∈ J}

private def nativeSquareInteriorCoords : (↑nativeSquareInterior) ≃ₜ J × J where
  toFun w := (⟨w.val.1.val,w.property.1⟩,⟨w.val.2.val,w.property.2⟩)
  invFun w := ⟨(toClosedInterval w.1,toClosedInterval w.2),w.1.property,w.2.property⟩
  left_inv w := by apply Subtype.ext; exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  right_inv w := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  continuous_toFun :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun :=
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _

theorem nativeSquareInterior_open : IsOpen nativeSquareInterior := by
  exact (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))

theorem exact_native_square_posts_center
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    exactNativeSquarePosting x d G t η hη hlt CT01NativeSquareRadial.center = sameOutgoingPoint x d G t η hη hlt := by
  change ((CT01OutgoingCutSignedClosure.retainedMap x d G).comp
    (outgoingRetainedSquare x d G t η hη hlt)) (bandMidClock,bandMidClock) = _
  rw [←outwardAngularArc_post x d G t η hη hlt]
  change outwardBand x d G t η hη hlt (outwardAngularArc (bandMidClock,bandMidClock)) =
    sameOutgoingPoint x d G t η hη hlt
  rw [outwardAngularArc_midpoint]
  rfl

theorem exact_native_square_posts_puncture
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    (exactNativeSquarePosting x d G t η hη hlt) ⁻¹'
      (({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ) = puncture := by
  ext w
  change exactNativeSquarePosting x d G t η hη hlt w ≠ sameOutgoingPoint x d G t η hη hlt ↔ w ≠ CT01NativeSquareRadial.center
  apply not_congr
  constructor
  · intro h
    exact (outgoingRetainedSquare_post_injective x d G t η hη hlt)
      (h.trans (exact_native_square_posts_center x d G t η hη hlt).symm)
  · intro h
    exact (congrArg (exactNativeSquarePosting x d G t η hη hlt) h).trans
      (exact_native_square_posts_center x d G t η hη hlt)

theorem exact_native_square_interior_posts_open
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    IsOpenEmbedding (fun w : nativeSquareInterior => exactNativeSquarePosting x d G t η hη hlt w.val) := by
  let F := exactNativeSquarePosting x d G t η hη hlt
  let g : J × J → Y := fun w => F (toClosedInterval w.1,toClosedInterval w.2)
  have hg : IsOpenEmbedding g := actual_outgoing_squareInterior_open x d G t η hη hlt
  have hc : IsOpenEmbedding (g ∘ nativeSquareInteriorCoords) := hg.comp nativeSquareInteriorCoords.isOpenEmbedding
  have he : g ∘ nativeSquareInteriorCoords = (fun w : nativeSquareInterior => F w.val) := by
    funext w
    exact congrArg F (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
  exact he ▸ hc

/-- Open partial homeomorphism induced by the SAME posted rectangle. Its
outside extension is never used for local homology. -/
def sameNativeSquareOpenPartialHomeomorph
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) : OpenPartialHomeomorph Q Y := by
  let f := exactNativeSquarePosting x d G t η hη hlt
  have hf : Function.Injective f := outgoingRetainedSquare_post_injective x d G t η hη hlt
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hf.injOn.toPartialEquiv f nativeSquareInterior)
    f.continuous.continuousOn (exact_native_square_interior_posts_open x d G t η hη hlt).isOpenMap
    nativeSquareInterior_open

#check integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
#check integralRelativeHomologyOpenPartialHomeomorphIso_comp_excision
#check integralRelativeHomologyMap_comp
#print axioms sameNativeSquareOpenPartialHomeomorph
#print axioms nativeSquareInterior_open
#print axioms exact_native_square_posts_center
#print axioms exact_native_square_posts_puncture
#print axioms exact_native_square_interior_posts_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingSquarePair
