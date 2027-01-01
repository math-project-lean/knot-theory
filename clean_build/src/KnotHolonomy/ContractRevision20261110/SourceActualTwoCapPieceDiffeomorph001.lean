import KnotHolonomy.ContractRevision20261110.SourceOpenInclusionSmooth001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover

/-!
Actual smooth local inverses for the three ordinary pieces of the SAME
two-cap complement. Each map is a composition of the already constructed
quotient inclusion, literal sum inclusion and literal open restrictions.
The inverse is never inferred solely from a tangent-coordinate relabelling.
An anchor only chooses off-target values; the proved readback fixes every
point on the entire source, and the target is its exact physical image.
DRAFT_UNBUILT: build and recursive-owner audit are still required.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapPieceDiffeomorph001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing SourceSmoothCollarInclusions
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapSmooth001 SourceActualTwoCapComplement
open SourceActualTwoCapShrunkCover SourceOpenInclusionSmooth001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def outgoingSumDiffeomorph (a : capAttachmentBall x d) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) (capAttachmentBall x d) (actualTwoCapPieces x d) ∞ := by
  letI : Nonempty (capAttachmentBall x d) := ⟨a⟩
  let e := (IsOpenEmbedding.inl : IsOpenEmbedding
    (Sum.inl : capAttachmentBall x d → actualTwoCapPieces x d)).toOpenPartialHomeomorph Sum.inl
  refine { e.toPartialEquiv with
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := ContMDiff.inl.contMDiffOn
    contMDiffOn_invFun := ?_ }
  apply (twoCapOutgoingRetraction_smooth x d).contMDiffOn.congr
  intro z hz
  obtain ⟨p,_,rfl⟩ := hz
  exact e.left_inv (mem_univ p)

def incomingSumDiffeomorph (a : incomingCapBall) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) incomingCapBall (actualTwoCapPieces x d) ∞ := by
  letI : Nonempty incomingCapBall := ⟨a⟩
  let e := (IsOpenEmbedding.inr : IsOpenEmbedding
    (Sum.inr : incomingCapBall → actualTwoCapPieces x d)).toOpenPartialHomeomorph Sum.inr
  refine { e.toPartialEquiv with
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := ContMDiff.inr.contMDiffOn
    contMDiffOn_invFun := ?_ }
  apply (twoCapIncomingRetraction_smooth x d).contMDiffOn.congr
  intro z hz
  obtain ⟨p,_,rfl⟩ := hz
  exact e.left_inv (mem_univ p)

variable (G : Completion.Geometry d.disk)

def outgoingPieceDiffeomorph (a : outgoingComplementOpen x d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    PartialDiffeomorph (𝓡 4) (𝓡 4) (outgoingComplementOpen x d)
      (ActualTwoCapComplement x d G) ∞ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := actualTwoCapAttachment_isManifold x d G
  letI : Nonempty (actualTwoCapPieces x d) := ⟨Sum.inl a.val⟩
  let f := openInclusionPartialDiffeomorph (𝓡 4) (outgoingComplementOpen x d) a
  let s := outgoingSumDiffeomorph x d a.val
  let j := leftInclusionPartialDiffeomorph (𝓡 4) (actualTwoCapOverlap x d G)
  let k := openInclusionPartialDiffeomorph (𝓡 4) (actualTwoCapComplementOpen x d G)
    (outgoingComplementInclusion x d G a)
  exact ((f.trans s).trans j).trans k.symm

theorem outgoingPieceDiffeomorph_apply (a p : outgoingComplementOpen x d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    outgoingPieceDiffeomorph x d G a p = outgoingComplementInclusion x d G p := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := actualTwoCapAttachment_isManifold x d G
  change (openInclusionPartialDiffeomorph (𝓡 4) (actualTwoCapComplementOpen x d G)
    (outgoingComplementInclusion x d G a)).symm
      (outgoingComplementInclusion x d G p).val = _
  exact openInclusionPartialDiffeomorph_inverse (𝓡 4) (actualTwoCapComplementOpen x d G)
    (outgoingComplementInclusion x d G a) (outgoingComplementInclusion x d G p)

theorem outgoingPieceDiffeomorph_mem_source (a p : outgoingComplementOpen x d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    p ∈ (outgoingPieceDiffeomorph x d G a).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := actualTwoCapAttachment_isManifold x d G
  change ((p ∈ (univ : Set (outgoingComplementOpen x d)) ∧
    p.val ∈ (univ : Set (capAttachmentBall x d))) ∧
    Sum.inl p.val ∈ (univ : Set (actualTwoCapPieces x d))) ∧
    (outgoingComplementInclusion x d G p).val ∈
      (openInclusionPartialDiffeomorph (𝓡 4) (actualTwoCapComplementOpen x d G)
        (outgoingComplementInclusion x d G a)).target
  refine ⟨⟨⟨mem_univ _,mem_univ _⟩,mem_univ _⟩,?_⟩
  rw [openInclusionPartialDiffeomorph_target]
  exact (outgoingComplementInclusion x d G p).property

theorem outgoingPieceDiffeomorph_target (a : outgoingComplementOpen x d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    (outgoingPieceDiffeomorph x d G a).target = range (outgoingComplementInclusion x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  ext q
  constructor
  · intro hq
    refine ⟨(outgoingPieceDiffeomorph x d G a).symm q,?_⟩
    rw [←outgoingPieceDiffeomorph_apply x d G a]
    exact (outgoingPieceDiffeomorph x d G a).right_inv hq
  · rintro ⟨p,rfl⟩
    rw [←outgoingPieceDiffeomorph_apply x d G a]
    exact (outgoingPieceDiffeomorph x d G a).map_source
      (outgoingPieceDiffeomorph_mem_source x d G a p)

def incomingPieceDiffeomorph (a : incomingComplementOpen) :
    letI := G.ambientCharts; letI := G.ambientManifold
    PartialDiffeomorph (𝓡 4) (𝓡 4) incomingComplementOpen
      (ActualTwoCapComplement x d G) ∞ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := actualTwoCapAttachment_isManifold x d G
  letI : Nonempty (actualTwoCapPieces x d) := ⟨Sum.inr a.val⟩
  let f := openInclusionPartialDiffeomorph (𝓡 4) incomingComplementOpen a
  let s := incomingSumDiffeomorph x d a.val
  let j := leftInclusionPartialDiffeomorph (𝓡 4) (actualTwoCapOverlap x d G)
  let k := openInclusionPartialDiffeomorph (𝓡 4) (actualTwoCapComplementOpen x d G)
    (incomingComplementInclusion x d G a)
  exact ((f.trans s).trans j).trans k.symm

theorem incomingPieceDiffeomorph_apply (a p : incomingComplementOpen) :
    letI := G.ambientCharts; letI := G.ambientManifold
    incomingPieceDiffeomorph x d G a p = incomingComplementInclusion x d G p := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := actualTwoCapAttachment_isManifold x d G
  change (openInclusionPartialDiffeomorph (𝓡 4) (actualTwoCapComplementOpen x d G)
    (incomingComplementInclusion x d G a)).symm
      (incomingComplementInclusion x d G p).val = _
  exact openInclusionPartialDiffeomorph_inverse (𝓡 4) (actualTwoCapComplementOpen x d G)
    (incomingComplementInclusion x d G a) (incomingComplementInclusion x d G p)

theorem incomingPieceDiffeomorph_mem_source (a p : incomingComplementOpen) :
    letI := G.ambientCharts; letI := G.ambientManifold
    p ∈ (incomingPieceDiffeomorph x d G a).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := actualTwoCapAttachment_isManifold x d G
  change ((p ∈ (univ : Set incomingComplementOpen) ∧
    p.val ∈ (univ : Set incomingCapBall)) ∧
    Sum.inr p.val ∈ (univ : Set (actualTwoCapPieces x d))) ∧
    (incomingComplementInclusion x d G p).val ∈
      (openInclusionPartialDiffeomorph (𝓡 4) (actualTwoCapComplementOpen x d G)
        (incomingComplementInclusion x d G a)).target
  refine ⟨⟨⟨mem_univ _,mem_univ _⟩,mem_univ _⟩,?_⟩
  rw [openInclusionPartialDiffeomorph_target]
  exact (incomingComplementInclusion x d G p).property

theorem incomingPieceDiffeomorph_target (a : incomingComplementOpen) :
    letI := G.ambientCharts; letI := G.ambientManifold
    (incomingPieceDiffeomorph x d G a).target = range (incomingComplementInclusion x d G) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  ext q
  constructor
  · intro hq
    refine ⟨(incomingPieceDiffeomorph x d G a).symm q,?_⟩
    rw [←incomingPieceDiffeomorph_apply x d G a]
    exact (incomingPieceDiffeomorph x d G a).right_inv hq
  · rintro ⟨p,rfl⟩
    rw [←incomingPieceDiffeomorph_apply x d G a]
    exact (incomingPieceDiffeomorph x d G a).map_source
      (incomingPieceDiffeomorph_mem_source x d G a p)

def retainedPieceDiffeomorph (beta : ℝ) (a : retainedOriginalComplementOpen x d G beta) :
    letI := G.ambientCharts; letI := G.ambientManifold
    PartialDiffeomorph (𝓡 4) (𝓡 4) (retainedOriginalComplementOpen x d G beta)
      (ActualTwoCapComplement x d G) ∞ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := actualTwoCapAttachment_isManifold x d G
  letI : Nonempty (capAttachmentOriginalPiece x d G) := ⟨a.val.val⟩
  let f := openInclusionPartialDiffeomorph (𝓡 4) (retainedOriginalComplementOpen x d G beta) a
  let s := openInclusionPartialDiffeomorph (𝓡 4) (originalComplementOpen x d G) a.val
  let j := rightInclusionPartialDiffeomorph (𝓡 4) (actualTwoCapOverlap x d G)
  let k := openInclusionPartialDiffeomorph (𝓡 4) (actualTwoCapComplementOpen x d G)
    (retainedOriginalComplementInclusion x d G beta a)
  exact ((f.trans s).trans j).trans k.symm

theorem retainedPieceDiffeomorph_apply (beta : ℝ)
    (a p : retainedOriginalComplementOpen x d G beta) :
    letI := G.ambientCharts; letI := G.ambientManifold
    retainedPieceDiffeomorph x d G beta a p = retainedOriginalComplementInclusion x d G beta p := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := actualTwoCapAttachment_isManifold x d G
  change (openInclusionPartialDiffeomorph (𝓡 4) (actualTwoCapComplementOpen x d G)
    (retainedOriginalComplementInclusion x d G beta a)).symm
      (retainedOriginalComplementInclusion x d G beta p).val = _
  exact openInclusionPartialDiffeomorph_inverse (𝓡 4) (actualTwoCapComplementOpen x d G)
    (retainedOriginalComplementInclusion x d G beta a) (retainedOriginalComplementInclusion x d G beta p)

theorem retainedPieceDiffeomorph_mem_source (beta : ℝ)
    (a p : retainedOriginalComplementOpen x d G beta) :
    letI := G.ambientCharts; letI := G.ambientManifold
    p ∈ (retainedPieceDiffeomorph x d G beta a).source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := actualTwoCapAttachment_isManifold x d G
  change ((p ∈ (univ : Set (retainedOriginalComplementOpen x d G beta)) ∧
    p.val ∈ (univ : Set (originalComplementOpen x d G))) ∧
    p.val.val ∈ (univ : Set (capAttachmentOriginalPiece x d G))) ∧
    (retainedOriginalComplementInclusion x d G beta p).val ∈
      (openInclusionPartialDiffeomorph (𝓡 4) (actualTwoCapComplementOpen x d G)
        (retainedOriginalComplementInclusion x d G beta a)).target
  refine ⟨⟨⟨mem_univ _,mem_univ _⟩,mem_univ _⟩,?_⟩
  rw [openInclusionPartialDiffeomorph_target]
  exact (retainedOriginalComplementInclusion x d G beta p).property

theorem retainedPieceDiffeomorph_target (beta : ℝ)
    (a : retainedOriginalComplementOpen x d G beta) :
    letI := G.ambientCharts; letI := G.ambientManifold
    (retainedPieceDiffeomorph x d G beta a).target =
      range (retainedOriginalComplementInclusion x d G beta) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  ext q
  constructor
  · intro hq
    refine ⟨(retainedPieceDiffeomorph x d G beta a).symm q,?_⟩
    rw [←retainedPieceDiffeomorph_apply x d G beta a]
    exact (retainedPieceDiffeomorph x d G beta a).right_inv hq
  · rintro ⟨p,rfl⟩
    rw [←retainedPieceDiffeomorph_apply x d G beta a]
    exact (retainedPieceDiffeomorph x d G beta a).map_source
      (retainedPieceDiffeomorph_mem_source x d G beta a p)

#print axioms outgoingPieceDiffeomorph_apply
#print axioms incomingPieceDiffeomorph_apply
#print axioms retainedPieceDiffeomorph_apply
#print axioms outgoingPieceDiffeomorph_target
#print axioms incomingPieceDiffeomorph_target
#print axioms retainedPieceDiffeomorph_target
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapPieceDiffeomorph001
