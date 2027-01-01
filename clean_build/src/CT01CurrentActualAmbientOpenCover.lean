import GP031045ActualQuotientAtlasV2
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentActualAmbientOpenCover
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "e" => actualTwoCapOverlap x d G
local notation "X" => ActualTwoCapAttachment x d G

def ambientRetainedOpen : Set X := range (rightInclusion e)
def ambientCapsOpen : Set X := range (leftInclusion e)

theorem actual_ambient_open_cover :
    IsOpen (ambientRetainedOpen x d G) ∧ IsOpen (ambientCapsOpen x d G) ∧
    ambientRetainedOpen x d G ∪ ambientCapsOpen x d G = univ := by
  refine ⟨(rightInclusion_isOpenEmbedding e).isOpen_range,
    (leftInclusion_isOpenEmbedding e).isOpen_range,?_⟩
  apply eq_univ_of_forall
  intro y
  obtain ⟨p,rfl⟩ := collarQuotient_surjective e y
  rcases p with a | a
  · exact Or.inr (mem_range_self a)
  · exact Or.inl (mem_range_self a)

#print axioms actual_ambient_open_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentActualAmbientOpenCover
