import Registry809Chart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GG01 GG25Canonical

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
open GG02
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) := originalNativeFilledAttachmentTopology x d S.completion
open SourceActualTwoCapDivisor001 SourceActualTwoCapComplement
local notation "G" => S.completion
local notation "R" => capAttachmentOriginalPiece x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion
local notation "J" => rightInclusion (actualTwoCapOverlap x d S.completion)
def retained949RegularPatch (q : R) : Set X := by
  let := S.completion.ambientCharts
  exact J '' ((chartAt E4 q).source ∩ J ⁻¹' (actualTwoCapDivisor x d S.completion)ᶜ)
theorem retained949RegularPatch_open (q : R) : IsOpen (retained949RegularPatch x d n S q) := by
  let := S.completion.ambientCharts
  apply (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).isOpenMap
  exact (chartAt E4 q).open_source.inter ((actualTwoCapComplementOpen x d G).isOpen.preimage
    (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).continuous)
include hn in
theorem retained949_covered (q : R) :
    (∃ p : Completion.Surface d.disk,J q ∈ range (retained949Map x d n S p)) ∨
    J q ∈ retained949RegularPatch x d n S q := by
  by_cases h : J q ∈ actualTwoCapDivisor x d G
  · left
    have hq := (actualTwoCapDivisor_original_readback x d G q).mp h
    obtain ⟨z,hz⟩ := (show q.val ∈ range (Completion.surfaceMap d.disk) from hq)
    refine ⟨z,?_⟩
    rw [retained949_map_range x d n hn S z]
    refine ⟨q,?_,rfl⟩
    change q.val ∈ (S.atlas.charts z).chart.chart.target
    rw [←hz]; exact S.atlas.covers_surface z
  · right
    let := S.completion.ambientCharts
    exact ⟨q,⟨mem_chart_source E4 q,h⟩,rfl⟩
#print axioms retained949_covered
#print axioms retained949RegularPatch_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
