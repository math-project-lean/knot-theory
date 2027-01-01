import HistoricalOriginalRegularCap
set_option maxHeartbeats 2500000
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
private theorem originalC1ThroughOpen {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (U : TopologicalSpace.Opens M) (f : ℝ → U) (h : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 (Subtype.val ∘ f)) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 f := by
  intro t
  have hh : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (Subtype.val ∘ f) Set.univ t :=
    (h t).contMDiffWithinAt
  have eqv : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡 4) 1 (Subtype.val ∘ f) Set.univ t ↔
      ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓡 4) 1 f Set.univ t :=
    ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f Set.univ t
  exact contMDiffWithinAt_univ.mp (eqv.mp hh)
#print axioms originalC1ThroughOpen
theorem outgoingOriginalRegularArcHasGenuineC1RetainedLift
    (γ : ℝ) (z : ℝ → ActualOutgoingFilledSeam x d n)
    (reg : ∀ t,(z t).val.2 ∉ range (capBranchInclusion x d n)) (below : ∀ t,(z t).val.1.2.val < γ)
    (smoothParameter : ContMDiff 𝓘(ℝ,ℝ) ambientEndModel 1 (fun t=>(z t).val.1)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ l : ℝ → retainedOriginalComplementOpen x d G γ, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 l ∧
      (∀ t,retainedOriginalComplementInclusion x d G γ (l t)=outgoingComplementInclusion x d G
        ⟨capAttachmentCapPoint x d (z t).val.1,actualOutgoingFilledRegularCap x d n (z t) (reg t)⟩) ∧
      ∀ t,(l t).val.val = capAttachmentOriginalPoint x d G (z t).val.1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hoff : ∀ t,capAttachmentOriginalPoint x d G (z t).val.1 ∈ originalComplementOpen x d G := by
    intro t h
    apply actualOutgoingFilledRegularCap x d n (z t) (reg t)
    apply (actualTwoCapDivisor_outgoing_readback x d G (capAttachmentCapPoint x d (z t).val.1)).mp
    rw [actualTwoCapAttachment_outgoing_identification]
    exact (actualTwoCapDivisor_right x d G _).mpr h
  let o : ℝ → originalComplementOpen x d G :=
    fun t=>⟨capAttachmentOriginalPoint x d G (z t).val.1,hoff t⟩
  let l : ℝ → retainedOriginalComplementOpen x d G γ :=
    fun t=>⟨o t,(outgoing_parameter_mem_retained_iff x d G γ (z t).val.1).mpr (below t)⟩
  have ho : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 o := by
    apply originalC1ThroughOpen (originalComplementOpen x d G) o
    exact ((actualOutgoingOriginalPoint_smooth x d G).of_le (by simp)).comp smoothParameter
  refine ⟨l,originalC1ThroughOpen (retainedOriginalComplementOpen x d G γ) l ho,?_,fun _=>rfl⟩
  intro t
  exact Subtype.ext (actualTwoCapAttachment_outgoing_identification x d G (z t).val.1).symm
#print axioms outgoingOriginalRegularArcHasGenuineC1RetainedLift
theorem incomingOriginalRegularArcHasGenuineC1RetainedLift
    (γ : ℝ) (z : ℝ → IncomingNativeFilledSeam x d n)
    (reg : ∀ t,(z t).val.2 ≠ 0) (below : ∀ t,(z t).val.1.2.val < γ)
    (smoothParameter : ContMDiff 𝓘(ℝ,ℝ) ambientEndModel 1 (fun t=>(z t).val.1)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ l : ℝ → retainedOriginalComplementOpen x d G γ, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 l ∧
      (∀ t,retainedOriginalComplementInclusion x d G γ (l t)=incomingComplementInclusion x d G
        ⟨incomingAttachmentCapPoint x d (z t).val.1,actualIncomingFilledRegularCap x d G n (z t) (reg t)⟩) ∧
      ∀ t,(l t).val.val = incomingAttachmentOriginalPoint x d G (z t).val.1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hoff : ∀ t,incomingAttachmentOriginalPoint x d G (z t).val.1 ∈ originalComplementOpen x d G := by
    intro t h
    apply actualIncomingFilledRegularCap x d G n (z t) (reg t)
    apply (actualTwoCapDivisor_incoming_readback x d G (incomingAttachmentCapPoint x d (z t).val.1)).mp
    rw [actualTwoCapAttachment_incoming_identification]
    exact (actualTwoCapDivisor_right x d G _).mpr h
  let o : ℝ → originalComplementOpen x d G :=
    fun t=>⟨incomingAttachmentOriginalPoint x d G (z t).val.1,hoff t⟩
  let l : ℝ → retainedOriginalComplementOpen x d G γ :=
    fun t=>⟨o t,(incoming_parameter_mem_retained_iff x d G γ (z t).val.1).mpr (below t)⟩
  have ho : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 o := by
    apply originalC1ThroughOpen (originalComplementOpen x d G) o
    exact ((actualIncomingOriginalPoint_smooth x d G).of_le (by simp)).comp smoothParameter
  refine ⟨l,originalC1ThroughOpen (retainedOriginalComplementOpen x d G γ) l ho,?_,fun _=>rfl⟩
  intro t
  exact Subtype.ext (actualTwoCapAttachment_incoming_identification x d G (z t).val.1).symm
#print axioms incomingOriginalRegularArcHasGenuineC1RetainedLift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
