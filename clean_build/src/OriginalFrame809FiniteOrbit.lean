import OriginalBeta809C0Finite
import OriginalWeight809OutgoingV2
import OriginalFrame809Reframe
import Retained987BaseSign
import Deck986ConjugatedV5
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
universe u
/-- A finite-orbit ordinary quotient shrinks in a base-open, without supposing
the nominated original native open is deck invariant. All preimages in the
original registered domain of this particular smaller base-open lie in W. -/
theorem native972_shrink_around_orbit {M:Type u} [TopologicalSpace M]
 (C:Native949ChartData M) (a:(KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4))(ha:a∈C.domain)(W:Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4))(hW:IsOpen W)
 (orbit:∀g,C.deck g a∈W):
 ∃V:Set M,IsOpen V ∧ C.projection a∈V ∧ ∀z∈C.domain,C.projection z∈V→z∈W:=by
 let : NeZero C.order := ⟨Nat.ne_of_gt C.order_pos⟩
 let U:Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4):=⋂g:ZMod C.order,C.domain ∩ C.deck g ⁻¹' W
 have oU:IsOpen U:=isOpen_iInter_of_finite (fun g=>(C.deck_smooth g).continuousOn.isOpen_inter_preimage C.domain_open hW)
 have aU:a∈U:=mem_iInter.mpr (fun g=>⟨ha,orbit g⟩)
 have sub:U⊆C.domain:=fun _ h=>(mem_iInter.mp h 0).1
 refine ⟨C.projection '' U,C.projection_open U oU sub,⟨a,aU,rfl⟩,?_⟩
 rintro z hz ⟨w,hw,eq⟩
 obtain ⟨g,hg⟩:=(C.projection_fibres w z (sub hw) hz).mp eq
 exact hg ▸ (mem_iInter.mp hw g).2
#print axioms native972_shrink_around_orbit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
