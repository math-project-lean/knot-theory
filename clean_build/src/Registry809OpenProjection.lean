import Registry809NormalOpen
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
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
local notation "F" => uniformizingMap S.completion n C
include hn in
theorem retained949_map_open : IsOpenMap (retained949Map x d n S p) := by
  let := retained809AmbientTopology x d n S
  intro V hV
  let Q := Subtype.val '' V
  have qo : IsOpen Q := (retained949Domain_open x d n S p).isOpenMap_subtype_val _ hV
  have mo := retained949_uniformizing_open n hn _ qo
  have sub : normalUniformizingCoordinates n '' Q ⊆ (C).chart.source := by
    rintro _ ⟨_,⟨v,_,rfl⟩,rfl⟩; exact v.property.1
  have po := (C).chart.isOpen_image_of_subset_source mo sub
  let R := capAttachmentOriginalPiece x d S.completion
  let J := rightInclusion (actualTwoCapOverlap x d S.completion)
  have eq : retained949Map x d n S p '' V = J '' ((Subtype.val : R → Completion.Ambient d.disk) ⁻¹'
    ((C).chart '' (normalUniformizingCoordinates n '' Q))) := by
    ext y; constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨F v.val,v.property.2⟩,⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    · rintro ⟨q,⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,he⟩,rfl⟩
      exact ⟨v,hv,congrArg J (show (⟨F v.val,v.property.2⟩ : R)=q from Subtype.ext he)⟩
  rw [eq]
  exact (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).isOpenMap _ (po.preimage continuous_subtype_val)
theorem retained949_map_cont : Continuous (retained949Map x d n S p) := by
  let := retained809AmbientTopology x d n S
  have h : ContinuousOn F (uniformizingSource S.completion n C) := (C).chart.continuousOn.comp
    (normalUniformizingCoordinates_continuous n).continuousOn (fun _ h => h)
  apply (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).continuous.comp
  exact ((h.mono (show retained949Domain x d n S p ⊆ _ from inter_subset_left)).domRestrict).subtype_mk _
#print axioms retained949_map_open
#print axioms retained949_map_cont
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
