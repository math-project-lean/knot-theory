import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualThreePieceChains
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualCapInteriorCollar SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
open Geometry.GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def ct01ActualRetained : Set (OriginalSigma x d G) := range (sigmaCT08RetainedMap x d G)
def ct01ActualIncoming : Set (OriginalSigma x d G) := range (sigmaCT08IncomingMap x d G)
def ct01ActualOutgoing : Set (OriginalSigma x d G) := range (sigmaCT08OutgoingMap x d G)

/-- The actual two-open cover of the original Σ has retained source on
one side and the two *disjoint native cap images* on the other. -/
theorem ct01_actual_sigma_open_cover :
    IsOpen (ct01ActualRetained x d G) ∧
    IsOpen (ct01ActualIncoming x d G) ∧
    IsOpen (ct01ActualOutgoing x d G) ∧
    Disjoint (ct01ActualIncoming x d G) (ct01ActualOutgoing x d G) ∧
    ct01ActualRetained x d G ∪ (ct01ActualIncoming x d G ∪ ct01ActualOutgoing x d G) = univ := by
  refine ⟨(retainedInDivisor_open x d G).isOpen_range,
    (incomingDiskInDivisor_isOpenEmbedding x d G).isOpen_range,
    (pushedOutgoingToFull_isOpenEmbedding x d G).isOpen_range,?_ ,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨o,ho⟩
    exact caps_disjoint_on_sigma x d G o i ho
  · apply eq_univ_of_forall
    intro p
    obtain ⟨q,rfl⟩ := surfacePiecePoint_surjective x d G p
    rcases q with (q|q)|q
    · exact Or.inr (Or.inr (mem_range_self q))
    · exact Or.inr (Or.inl (mem_range_self q))
    · exact Or.inl (mem_range_self q)

#print axioms ct01_actual_sigma_open_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
