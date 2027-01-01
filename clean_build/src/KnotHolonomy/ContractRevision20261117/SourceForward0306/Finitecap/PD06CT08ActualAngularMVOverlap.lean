import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualOriginalChainTwoSeams
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualRetainedSeamHomologyIso
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT01BothSourceCollarRetractions
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open Geometry.GP02 PD06 DG01 DG01.RationalCap
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Y" => OriginalSigma x d G
local notation "A" => ct01ActualRetained x d G
local notation "InC" => ct01ActualIncoming x d G
local notation "O" => ct01ActualOutgoing x d G
local notation "B" => (InC ∪ O)
local notation "W" => (A ∩ B)
local notation "T" => capAttachmentTimeOpen x d

def ct08PhysicalCapSide (side : Bool) : Set Y := if side then O else InC
def ct08PhysicalOverlapSide (side : Bool) : Set ↥W :=
  Subtype.val ⁻¹' ct08PhysicalCapSide x d G side

theorem ct08_physical_overlap_is_disjoint_open :
    IsOpen (ct08PhysicalOverlapSide x d G false) ∧ IsOpen (ct08PhysicalOverlapSide x d G true) ∧
      Disjoint (ct08PhysicalOverlapSide x d G false) (ct08PhysicalOverlapSide x d G true) ∧
      ct08PhysicalOverlapSide x d G false ∪ ct08PhysicalOverlapSide x d G true = univ := by
  obtain ⟨_,hI,hO,hd,_⟩ := ct01_actual_sigma_open_cover x d G
  refine ⟨hI.preimage continuous_subtype_val,hO.preimage continuous_subtype_val,?_,?_⟩
  · exact Set.disjoint_left.mpr fun q hgi hgo => Set.disjoint_left.mp hd hgi hgo
  · apply eq_univ_of_forall
    intro q
    exact q.property.2

private theorem cap_subset_union (side : Bool) : ct08PhysicalCapSide x d G side ⊆ B := by
  cases side
  · exact subset_union_left
  · exact subset_union_right

private def typed_branch_overlap_equiv (side : Bool) :
    ↥(ct08PhysicalCapSide x d G side ∩ A) ≃ₜ ct08PhysicalOverlapSide x d G side where
  toFun p := ⟨⟨p.val,p.property.2,cap_subset_union x d G side p.property.1⟩,p.property.1⟩
  invFun p := ⟨p.val.val,p.property,p.val.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk
    (fun p : ↥(ct08PhysicalCapSide x d G side ∩ A) =>
      ⟨p.property.2,cap_subset_union x d G side p.property.1⟩)).subtype_mk
        (fun p : ↥(ct08PhysicalCapSide x d G side ∩ A) => p.property.1)
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    (fun p : ct08PhysicalOverlapSide x d G side => ⟨p.property,p.val.property.1⟩)

/-- Both actual components of the SAME signed rational overlap carry
the literal angular-time parameter already proved for physical seams. -/
def ct08_actual_angulartime_overlap_homeomorph (side : Bool) :
    (Circle × T) ≃ₜ ct08PhysicalOverlapSide x d G side :=
  match side with
  | false => (actual_CT01_incoming_sigma_intersection x d G).trans
      (typed_branch_overlap_equiv x d G false)
  | true => (actual_CT01_outgoing_sigma_intersection x d G).trans
      (typed_branch_overlap_equiv x d G true)

def ct08_actual_angular_overlap_homotopy_equiv (side : Bool) (t : T) :
    ContinuousMap.HomotopyEquiv Circle (ct08PhysicalOverlapSide x d G side) := by
  let e := ct08_actual_angulartime_overlap_homeomorph x d G side
  let facts := physical_circle_slice_retraction x d e t
  have ci := facts.1.1
  have cr := facts.1.2.1
  have lr := facts.1.2.2
  let H := Classical.choose facts.2
  have h0 := (Classical.choose_spec facts.2).1
  have h1 := (Classical.choose_spec facts.2).2.1
  let i : C(Circle,ct08PhysicalOverlapSide x d G side) := ⟨fun θ => e (θ,t),ci⟩
  let r : C(ct08PhysicalOverlapSide x d G side,Circle) := ⟨fun q => (e.symm q).1,cr⟩
  have ei : r.comp i = ContinuousMap.id _ := ContinuousMap.ext lr
  have h : ContinuousMap.Homotopy (ContinuousMap.id _) (i.comp r) := ⟨H,h0,h1⟩
  exact { toFun := i, invFun := r, left_inv := by rw [ei], right_inv := ⟨h.symm⟩ }

theorem ct08_actual_overlap_angular_readback_in_Sigma (side : Bool) (t : T) (θ : Circle) :
    ((ct08_actual_angular_overlap_homotopy_equiv x d G side t).toFun θ).val.val =
      sigmaCT08RetainedMap x d G ((actual_CT08_retained_clock_homotopy x d G side t) (1,θ)) := by
  cases side
  · exact (actual_CT08_retained_clock_incoming_attachment x d G θ t).symm
  · exact (actual_CT08_retained_clock_outgoing_attachment x d G θ t).symm

#print axioms ct08_physical_overlap_is_disjoint_open
#print axioms ct08_actual_angular_overlap_homotopy_equiv
#print axioms ct08_actual_overlap_angular_readback_in_Sigma
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
