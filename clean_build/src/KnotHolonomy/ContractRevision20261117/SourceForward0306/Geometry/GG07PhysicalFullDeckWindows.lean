import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG07TrueOutgoingSheetArrows
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OutgoingSameXProjection
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07OriginalDeckGeometry
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG07
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartedSpace
open SourceCapFullDiskTransition SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 SourceCapFilledPositiveDeckHomeomorphism074
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open GG06 GP02 SourceOpenCollarGluing
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => capFilledPositiveDeck x d n
local notation "Y" => CapFilledCarrier x d n
local notation "I4" => 𝓡∂ 4
def filledSheetHomeo (k : Fin n) : Y ≃ₜ Y where
  toFun := F^[k.val]
  invFun := F^[n-k.val]
  left_inv r := (samePiece_inverse x d n k.val k.isLt.le r).1
  right_inv r := (samePiece_inverse x d n k.val k.isLt.le r).2
  continuous_toFun := (capFilledPositiveDeckHomeomorph x d n hn).continuous.iterate _
  continuous_invFun := (capFilledPositiveDeckHomeomorph x d n hn).continuous.iterate _

theorem filledSheet_smooth (k : ℕ) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff I4 I4 ∞ F^[k] := by
  letI := capFilledChartedSpace x d n hn
  induction k with
  | zero => exact contMDiff_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact (SC07.positiveDeckF_smooth x d n hn).comp ih

def routedSheet (k : ℕ) (r : outgoingFullPiece x d n) : outgoingFullPiece x d n :=
  ⟨F^[k] r.val,by
    change (capBranchedProjection x d n (F^[k] r.val)).val ∈ (capAttachmentBall x d : Set E4) 
    rw [outgoingProjection_iterate]
    exact r.property⟩
theorem routedSheet_sameX (G : Completion.Geometry d.disk) (k : ℕ) (r : outgoingFullPiece x d n) :
    outgoingSameXProj x d n G (routedSheet x d n k r) = outgoingSameXProj x d n G r := by
  apply congrArg (outgoingInclusion x d G)
  apply Subtype.ext
  exact congrArg (fun a : ClosedBall4 => a.val) (outgoingProjection_iterate x d n k r.val)

def commonSrc (U V : TopologicalSpace.Opens Y) (k : Fin n) : TopologicalSpace.Opens Y :=
  U ⊓ ⟨(filledSheetHomeo x d n hn k) ⁻¹' (V : Set Y),V.isOpen.preimage (filledSheetHomeo x d n hn k).continuous⟩

theorem commonTriple (U V W : TopologicalSpace.Opens Y) (i j : Fin n) (r : Y)
    (a : r ∈ commonSrc x d n hn U V i)
    (b : F^[i.val] r ∈ commonSrc x d n hn V W j) :
    r ∈ U ∧ F^[i.val] r ∈ V ∧ F^[j.val+i.val] r ∈ W := by
  exact ⟨a.1,a.2,(samePiece_comp x d n j.val i.val r) ▸ b.2⟩
#print axioms filledSheetHomeo
#print axioms filledSheet_smooth
#print axioms routedSheet_sameX
#print axioms commonTriple
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG07
