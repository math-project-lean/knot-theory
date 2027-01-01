import Repair809RegularXregConsumer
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
open SourceActualTwoCapShrunkCover
open GG01 GG25Canonical GG02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) := originalNativeFilledAttachmentTopology x d S.completion
@[reducible] def retained809TopologyOfOpen {A : Type*} (t : TopologicalSpace A) (_ : @TopologicalSpace.Opens A t) : TopologicalSpace A := t
@[reducible] def retained809AmbientTopology : TopologicalSpace (Completion.Ambient d.disk) := retained809TopologyOfOpen _ (capAttachmentOriginalPiece x d S.completion)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
local notation "F" => uniformizingMap S.completion n C
def retained949Domain : Set (Model 4) := uniformizingSource S.completion n C ∩ F ⁻¹' (capAttachmentOriginalPiece x d S.completion : Set _)
def retained949Landing : Set (capAttachmentOriginalPiece x d S.completion) := Subtype.val ⁻¹' (C).chart.target
theorem retained949Landing_open : IsOpen (retained949Landing x d n S p) := by
  let := retained809AmbientTopology x d n S
  exact (C).chart.open_target.preimage continuous_subtype_val
theorem retained949Domain_open : IsOpen (retained949Domain x d n S p) := by
  let := retained809AmbientTopology x d n S
  have h : ContinuousOn F (uniformizingSource S.completion n C) := (C).chart.continuousOn.comp
    (normalUniformizingCoordinates_continuous n).continuousOn (fun _ h => h)
  apply h.isOpen_inter_preimage (uniformizingSource_isOpen S.completion n C) (capAttachmentOriginalPiece x d S.completion).isOpen
def retained949Map (r : retained949Domain x d n S p) : ActualTwoCapAttachment x d S.completion :=
  rightInclusion (actualTwoCapOverlap x d S.completion) ⟨F r.val,r.property.2⟩
include hn in
theorem retained949_map_range : range (retained949Map x d n S p) =
    rightInclusion (actualTwoCapOverlap x d S.completion) '' retained949Landing x d n S p := by
  ext y
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨⟨F r.val,r.property.2⟩,(C).chart.map_source r.property.1,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨w,hw⟩ := positiveNativeUniformizing_onto n hn ((C).chart.symm q.val)
    have hw' : F w = q.val := by
      change (C).chart (normalUniformizingCoordinates n w)=_
      rw [hw,(C).chart.right_inv hq]
    have hm : F w ∈ (capAttachmentOriginalPiece x d S.completion : Set _) := hw'.symm ▸ q.property
    refine ⟨⟨w,?_,hm⟩,congrArg (rightInclusion (actualTwoCapOverlap x d S.completion)) (show (⟨F w,hm⟩ : capAttachmentOriginalPiece x d S.completion) = q from Subtype.ext hw')⟩
    change normalUniformizingCoordinates n w ∈ (C).chart.source
    rw [hw]; exact (C).chart.map_target hq
include hn in
theorem retained949_map_openImage : IsOpen (range (retained949Map x d n S p)) := by
  rw [retained949_map_range x d n hn S p]
  exact (rightInclusion_isOpenEmbedding _).isOpenMap _ (retained949Landing_open x d n S p)
#print axioms retained949_map_openImage
#print axioms retained949Domain_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
