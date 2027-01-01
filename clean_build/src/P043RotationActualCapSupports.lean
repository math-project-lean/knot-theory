import P043RotationCapCompactSupport
import P043RotationPhysicalCutoffCover

/-! Actual compact supporting sets for each of the two inverse cap
columns, including the cap tips. The original cap images are disjoint
open subsets, and the unchanged g cutoff is supported in their union. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationActualCapSupports
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualTwoCapCompact001
open Geometry.GG41Original P043RotationCapCompactSupport
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
variable (B : GG41OriginalSelection x d n S hn anchor)

def incoming : incomingCapBall→ActualTwoCapAttachment x d S.completion :=
  leftInclusion (actualTwoCapOverlap x d S.completion) ∘ Sum.inr

def outgoing : capAttachmentBall x d→ActualTwoCapAttachment x d S.completion :=
  leftInclusion (actualTwoCapOverlap x d S.completion) ∘ Sum.inl

theorem incoming_embedding : IsOpenEmbedding (incoming x d n S) :=
  (leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).comp .inr

theorem outgoing_embedding : IsOpenEmbedding (outgoing x d n S) :=
  (leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).comp .inl

theorem disjoint_caps : Disjoint (range (incoming x d n S)) (range (outgoing x d n S)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨p,rfl⟩ ⟨q,hq⟩
  have h := (leftInclusion_injective (actualTwoCapOverlap x d S.completion)) hq
  cases h

local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor B

theorem cutoff_compact : IsCompact (tsupport g) := isCompact_univ.of_isClosed_subset
  isClosed_closure (subset_univ _)

theorem cutoff_cover : tsupport g⊆range (incoming x d n S)∪range (outgoing x d n S) := by
  intro z hz
  obtain ⟨q,rfl⟩ := P043RotationPhysicalCutoff.g_support_in_cap x d n S hn anchor B z hz
  cases q with
  | inl q=>exact Or.inr ⟨q,rfl⟩
  | inr q=>exact Or.inl ⟨q,rfl⟩

def incomingSet : Set (ActualTwoCapAttachment x d S.completion) :=
  tsupport g∩range (incoming x d n S)
def outgoingSet : Set (ActualTwoCapAttachment x d S.completion) :=
  tsupport g∩range (outgoing x d n S)

theorem incomingSet_compact : IsCompact (incomingSet x d n S hn anchor B) :=
  cap_part_compact (cutoff_compact x d n S hn anchor B)
    (outgoing_embedding x d n S).isOpenMap.isOpen_range
    (cutoff_cover x d n S hn anchor B) (disjoint_caps x d n S)

theorem outgoingSet_compact : IsCompact (outgoingSet x d n S hn anchor B) := by
  apply cap_part_compact (cutoff_compact x d n S hn anchor B)
    (incoming_embedding x d n S).isOpenMap.isOpen_range
    _ (disjoint_caps x d n S).symm
  intro z hz
  rcases cutoff_cover x d n S hn anchor B hz with hi | ho
  · exact Or.inr hi
  · exact Or.inl ho

def incomingCoarseSet : Set incomingCapBall :=
  incoming x d n S ⁻¹' incomingSet x d n S hn anchor B
def outgoingCoarseSet : Set (capAttachmentBall x d) :=
  outgoing x d n S ⁻¹' outgoingSet x d n S hn anchor B

theorem incomingCoarseSet_compact : IsCompact (incomingCoarseSet x d n S hn anchor B) :=
  (incoming_embedding x d n S).isEmbedding.isInducing.isCompact_preimage'
    (incomingSet_compact x d n S hn anchor B) inter_subset_right

theorem outgoingCoarseSet_compact : IsCompact (outgoingCoarseSet x d n S hn anchor B) :=
  (outgoing_embedding x d n S).isEmbedding.isInducing.isCompact_preimage'
    (outgoingSet_compact x d n S hn anchor B) inter_subset_right

#print axioms incomingCoarseSet_compact
#print axioms outgoingCoarseSet_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationActualCapSupports
