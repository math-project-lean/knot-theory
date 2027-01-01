import CT01ActualRetainedClockAngleChart
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingOpenSquare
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

open CT01ActualRetainedClockAngleChart
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "A" => angleWindow
local notation "J" => (Ioo (0:ℝ) 1)
local notation "Q" => unitInterval × unitInterval

def toClosedInterval (u : J) : unitInterval := ⟨u.val,u.property.1.le,u.property.2.le⟩

private def affineH (a b : ℝ) (hb : b ≠ 0) : ℝ ≃ₜ ℝ where
  toFun u := a+b*u
  invFun v := (v-a)/b
  left_inv u := by
    apply (div_eq_iff hb).2
    ring
  right_inv v := by
    change a + b * ((v-a)/b) = v
    rw [mul_comm b,div_mul_cancel₀ _ hb]
    ring
  continuous_toFun := continuous_const.add (continuous_const.mul continuous_id)
  continuous_invFun := (continuous_id.sub continuous_const).div_const _

/-- The actual posted clock-first open square, not a generic chart or an
identification of two points from different source cuts. -/
theorem actual_outgoing_squareInterior_open
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    IsOpenEmbedding (fun w : J × J =>
      CT01OutgoingCutSignedClosure.retainedMap x d G
        (outgoingRetainedSquare x d G t η hη hlt (toClosedInterval w.1,toClosedInterval w.2))) := by
  let L := fun w : J × J => actualWindowSquareLift x d t η hη hlt
      (toClosedInterval w.1,toClosedInterval w.2)
  let V := fun v : T × A => (v.1.val,v.2.val)
  have ev : IsOpenEmbedding V := by
    exact (isOpen_Ioo.isOpenEmbedding_subtypeVal).prodMap
      (isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have ec : IsOpenEmbedding (V ∘ L) := by
    let f := affineH (t.val-η) η hη.ne'
    let g := affineH (Real.pi/2) Real.pi Real.pi_pos.ne'
    have e1 := f.isOpenEmbedding.comp (isOpen_Ioo.isOpenEmbedding_subtypeVal :
      IsOpenEmbedding (fun q : J => q.val))
    have e2 := g.isOpenEmbedding.comp (isOpen_Ioo.isOpenEmbedding_subtypeVal :
      IsOpenEmbedding (fun q : J => q.val))
    exact e1.prodMap e2
  have eL := IsOpenEmbedding.of_comp L ev ec
  have ef := (actualWindowPosting_open x d G).comp eL
  have he : actualWindowPosting x d G ∘ L = fun w : J × J =>
      CT01OutgoingCutSignedClosure.retainedMap x d G
        (outgoingRetainedSquare x d G t η hη hlt (toClosedInterval w.1,toClosedInterval w.2)) :=
    funext fun w => actualWindowSquareLift_post x d G t η hη hlt _
  exact he ▸ ef

#print axioms actual_outgoing_squareInterior_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingOpenSquare
