import CT01ActualRetainedOrderedLocalCycle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualRetainedClockAngleChart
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

local notation "T" => capAttachmentTimeOpen x d
local notation "Q" => unitInterval × unitInterval
local notation "Y" => OriginalSigma x d G
def angleWindow : Set ℝ := Ioo (Real.pi/4) (7*Real.pi/4)
local notation "A" => angleWindow
local notation "D" => T × (↥A)

def actualWindowPosting (p : D) : Y :=
  ct01CurrentOutgoingPhysicalProduct x d G (Circle.exp p.2.val,p.1)

theorem actualWindowPosting_open : IsOpenEmbedding (actualWindowPosting x d G) := by
  have ha : IsOpen A := isOpen_Ioo
  have ht : IsOpenEmbedding (fun a : A => Circle.exp a.val) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact Circle.exp.continuous.comp continuous_subtype_val
    · intro a b h
      apply Subtype.ext
      have hp : 7*Real.pi/4 - Real.pi/4 < 2*Real.pi := by linarith [Real.pi_pos]
      exact Circle.exp_injOn_Icc hp
        (Ioo_subset_Icc_self a.property) (Ioo_subset_Icc_self b.property) h
    · exact isLocalHomeomorph_circleExp.isOpenMap.comp ha.isOpenEmbedding_subtypeVal.isOpenMap
  have hs : IsOpenEmbedding (fun p : D => (Circle.exp p.2.val,p.1)) :=
    (ht.prodMap (Homeomorph.refl T).isOpenEmbedding).comp (Homeomorph.prodComm T (↥A)).isOpenEmbedding
  exact (ct01_current_outgoing_physical_product_open x d G).comp hs

def actualWindowSquareLift (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) : C(Q,D) :=
  ⟨fun w => (outgoingClock x d t η hη hlt w.1, ⟨outgoingAngle w.2,by
      change Real.pi/4 < outgoingAngle w.2 ∧ outgoingAngle w.2 < 7*Real.pi/4
      unfold outgoingAngle
      constructor <;> nlinarith [w.2.property.1,w.2.property.2,Real.pi_pos]⟩),by
    have hc : Continuous (outgoingClock x d t η hη hlt) :=
      (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
    have ha : Continuous outgoingAngle :=
      continuous_const.add (continuous_const.mul continuous_subtype_val)
    exact (hc.comp continuous_fst).prodMk ((ha.comp continuous_snd).subtype_mk _)⟩

theorem actualWindowSquareLift_post (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) (w : Q) :
    actualWindowPosting x d G (actualWindowSquareLift x d t η hη hlt w) =
      CT01OutgoingCutSignedClosure.retainedMap x d G (outgoingRetainedSquare x d G t η hη hlt w) :=
  (outgoingRetainedSquare_post x d G t η hη hlt w).symm

/-- True chart inclusion of the actual whole retained square, including all
edge points, into a nonwrapping open clock-first angular window. -/
theorem actualWindowSquare_in_open_chart (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    IsOpen (range (actualWindowPosting x d G)) ∧
      ∀ w : Q, CT01OutgoingCutSignedClosure.retainedMap x d G
        (outgoingRetainedSquare x d G t η hη hlt w) ∈ range (actualWindowPosting x d G) :=
  ⟨(actualWindowPosting_open x d G).isOpen_range,
    fun w => ⟨actualWindowSquareLift x d t η hη hlt w,actualWindowSquareLift_post x d G t η hη hlt w⟩⟩

#print axioms actualWindowPosting_open
#print axioms actualWindowSquare_in_open_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualRetainedClockAngleChart
