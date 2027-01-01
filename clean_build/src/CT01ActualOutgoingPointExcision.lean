import CT01ActualOutgoingOpenSquare
import CT01OriginalOutgoingPointedProduct
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingPointExcision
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

def sameOutgoingPoint (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) : Y :=
  outwardBand x d G t η hη hlt (bandMidClock,bandAnglePoint)

def sameOutgoingSquareInterior (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) : Set Y :=
  range (fun w : J × J => CT01OutgoingCutSignedClosure.retainedMap x d G
    (outgoingRetainedSquare x d G t η hη hlt (toClosedInterval w.1,toClosedInterval w.2)))

theorem same_outgoing_midpoint_in_actual_open_square
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    sameOutgoingPoint x d G t η hη hlt ∈ sameOutgoingSquareInterior x d G t η hη hlt := by
  let m : J := ⟨1/2,by constructor <;> norm_num⟩
  refine ⟨(m,m),?_⟩
  change ((CT01OutgoingCutSignedClosure.retainedMap x d G).comp
    (outgoingRetainedSquare x d G t η hη hlt)) (bandMidClock,bandMidClock) = _
  rw [←outwardAngularArc_post x d G t η hη hlt]
  change outwardBand x d G t η hη hlt (outwardAngularArc (bandMidClock,bandMidClock)) =
    sameOutgoingPoint x d G t η hη hlt
  rw [outwardAngularArc_midpoint]
  rfl

/-- Local H₂ of the literal completed surface at the r367 point is computed
in the embedded interior of that same posted square, integrally. -/
def sameOutgoingPointExcision
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    let U := sameOutgoingSquareInterior x d G t η hη hlt
    let A : Set Y := ({sameOutgoingPoint x d G t η hη hlt} : Set Y)ᶜ
    integralRelativeHomology 2 ((Subtype.val : U → Y) ⁻¹' A) ≅ integralRelativeHomology 2 A := by
  let U := sameOutgoingSquareInterior x d G t η hη hlt
  let A : Set Y := ({sameOutgoingPoint x d G t η hη hlt} : Set Y)ᶜ
  have ha : IsOpen A := by
    let _ : T2Space Y := GP031054.originalSigmaHausdorff x d G
    exact isClosed_singleton.isOpen_compl
  have hu : IsOpen U := (actual_outgoing_squareInterior_open x d G t η hη hlt).isOpen_range
  have hm := same_outgoing_midpoint_in_actual_open_square x d G t η hη hlt
  have hcover : A ∪ U = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases h : z = sameOutgoingPoint x d G t η hη hlt
    · exact Or.inr (h.symm ▸ hm)
    · exact Or.inl h
  exact integralRelativeOpenExcisionIso 2 A U ha hu hcover

#print axioms same_outgoing_midpoint_in_actual_open_square
#print axioms sameOutgoingPointExcision
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingPointExcision
