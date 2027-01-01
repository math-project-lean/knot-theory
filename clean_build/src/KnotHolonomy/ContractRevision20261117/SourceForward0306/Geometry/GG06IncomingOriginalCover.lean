import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingChartRestriction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02OriginalQuotientAtlas
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001 SourceOpenCollarGluing
open GG01 GG25Canonical GP01 GG13 GG17 GG13CoverNative GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ) (hn : 0<n)
def IncomingNative (n : ℕ) := {z : incomingCapBall × E2 // coverMap n z.2 = unknotNormalReadout z.1.val}
instance : TopologicalSpace (IncomingNative n) := inferInstanceAs (TopologicalSpace (Subtype _))
def incomingSameXProj (r : IncomingNative n) : ActualTwoCapAttachment x d G := incomingInclusion x d G r.val.1
theorem incomingSameX_continuous : Continuous (incomingSameXProj x d G n) :=
  (incomingInclusion_open x d G).continuous.comp (continuous_fst.comp continuous_subtype_val)
include hn in
theorem incomingPiece_onto : Surjective (fun z : IncomingNative n => z.val.1) := by
  intro p
  let b := unknotNormalReadout p.val
  obtain ⟨w,hw⟩ := positiveNativeUniformizing_onto n hn (normalInclusion b)
  have eq := congrArg normalProjection hw
  rw [normalProjection_normalUniformizingCoordinates,original_normalProjection_inclusion] at eq
  exact ⟨⟨(p,normalProjection w),eq⟩,rfl⟩
include hn in
theorem incomingSameX_range : range (incomingSameXProj x d G n) = range (incomingInclusion x d G) := by
  change range (incomingInclusion x d G ∘ (fun z : IncomingNative n => z.val.1)) = _
  rw [range_comp,(incomingPiece_onto n hn).range_eq,image_univ]
def incomingSeamToFull (z : IncomingNativeFilledSeam x d n) : IncomingNative n := ⟨(incomingAttachmentCapPoint x d z.val.1,z.val.2),z.property⟩
theorem incomingSeamToFull_cont : Continuous (incomingSeamToFull x d n) :=
  (((incomingAttachmentCapPoint_isOpenEmbedding x d).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
theorem incomingSeamToFull_range : range (incomingSeamToFull x d n) =
    (fun z : IncomingNative n => z.val.1) ⁻¹' range (incomingAttachmentCapPoint x d) := by
  ext r
  constructor
  · rintro ⟨z,rfl⟩; exact ⟨z.val.1,rfl⟩
  · rintro ⟨p,hp⟩
    have h : coverMap n r.val.2 = unknotNormalReadout (incomingAttachmentCapPoint x d p).val := hp ▸ r.property
    exact ⟨⟨(p,r.val.2),h⟩,Subtype.ext (Prod.ext hp rfl)⟩
theorem incomingSameX_seam (z : IncomingNativeFilledSeam x d n) :
    incomingSameXProj x d G n (incomingSeamToFull x d n z) =
    rightInclusion (actualTwoCapOverlap x d G) (incomingAttachmentOriginalPoint x d G z.val.1) :=
  actualTwoCapAttachment_incoming_identification x d G z.val.1
#print axioms incomingSameX_range
#print axioms incomingSeamToFull_range
#print axioms incomingSameX_seam
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
