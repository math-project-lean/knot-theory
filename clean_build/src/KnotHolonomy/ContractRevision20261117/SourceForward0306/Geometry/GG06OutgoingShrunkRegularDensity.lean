import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OutgoingExactChartOrder
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDenseSignExtension
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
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
open GG07 ActualCapFilledPositiveDeckPeriod074
theorem outgoing_regular_in_open (U : Set (outgoingFullPiece x d n)) (ho : IsOpen U) (ne : U.Nonempty) :
    ∃ r∈U,¬ outBranched x d n r := by
  have h := GC01.actualOriginalCover_dense_in_open x d n _ (outgoingFullPiece x d n).isOpen
  obtain ⟨r,hr,reg⟩ := h.inter_open_nonempty U ho ne
  refine ⟨r,hr,?_⟩
  obtain ⟨s,hs⟩ := reg
  rintro ⟨a,ha⟩
  have eq := hs.trans ha
  change Sum.inl s = Sum.inr a at eq
  contradiction
#print axioms outgoing_regular_in_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
