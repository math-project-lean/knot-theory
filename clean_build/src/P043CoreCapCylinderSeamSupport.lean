import P043RotationPhysicalCutoffCover
import P053N12CompactWeightCollars

/-! The actual compact cutoff reaches a cap only through the preserved
two-cap quotient seam. Its seam clock is strictly shorter than the full
signed tail used for the cap/cylinder copies. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderSupport
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapProjectionMatchingNeighborhood
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualIncomingBallNative001
open GG39bOriginalNative GG39bNativeCapScalar GG39bOriginalSeam
open Geometry.GG41Original Geometry.GG41Product Geometry.GG02.Outgoing809
open P043RotationPhysicalCutoff P043CompactWeight
open GG40OutgoingAuxiliary

universe u v w r

/-- An open posting cannot hide a point of the closed support. -/
theorem tsupport_open_posting {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    (L : X → Y) (hL : IsOpenMap L) (f : Y → ℝ) (a : X)
    (ha : L a ∈ tsupport f) : a ∈ tsupport (f ∘ L) := by
  rw [tsupport,Function.support_comp_eq_preimage]
  exact hL.preimage_closure_subset_closure_preimage ha

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-- The original quotient itself supplies the short collar parameter. -/
theorem original_cap_parameter (p : actualTwoCapPieces x d)
    (hp : leftInclusion (actualTwoCapOverlap x d S.completion) p ∈
      tsupport (fC x d n S hn anchor B)) :
    ∃ a : actualTwoCapParameters x d,
      actualTwoCapPoint x d a=p ∧ parameterOffset x d a<2*B.gamma/3 := by
  obtain ⟨q,hq,he⟩ := P043RotationPhysicalCutoff.f_support x d n S hn anchor B hp
  have hg : leftInclusion (actualTwoCapOverlap x d S.completion) p=
      copy x d n S q := he.symm
  have hs := ((left_right_eq_iff (actualTwoCapOverlap x d S.completion) p q).mp hg).1
  rw [actualTwoCapOverlap_source] at hs
  obtain ⟨a,ha⟩ := hs
  have hq' : actualTwoCapOriginalPoint x d S.completion a=q := by
    apply (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective
    exact (seam_exact x d n S a).symm.trans
      ((congrArg (leftInclusion (actualTwoCapOverlap x d S.completion)) ha).trans hg)
  refine ⟨a,ha,?_⟩
  change KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime
    d.disk q.val<2+2*B.gamma/3 at hq
  rw [←hq',P043CompactWeight.parameter_height x d n S a] at hq
  linarith only [hq]

theorem incoming_projection_continuous : Continuous (incomingProjection x d n S) := by
  have hc : Continuous (incomingNativeBallMap n) := by
    exact ((incomingNativeCover_continuous n).comp continuous_subtype_val).subtype_mk _
  exact (leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).continuous.comp
    (continuous_inr.comp hc)

theorem outgoing_projection_continuous : Continuous (outgoingProjection x d n S) := by
  have hc : Continuous (outgoingCoarseProjection x d n) := by
    exact (continuous_subtype_val.comp
      ((capBranchedProjection_continuous x d n).comp continuous_subtype_val)).subtype_mk _
  exact (leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).continuous.comp
    (continuous_inl.comp hc)

theorem incoming_projection_parameter (p : incomingCapBall)
    (hp : incomingProjection x d n S p∈tsupport (fC x d n S hn anchor B)) :
    ∃ a : UnitS3×capAttachmentTimeOpen x d,
      incomingAttachmentCapPoint x d a=incomingNativeBallMap n p ∧ a.2.val<2*B.gamma/3 := by
  obtain ⟨a,ha,ht⟩ := original_cap_parameter x d n S hn anchor B
    (.inr (incomingNativeBallMap n p)) hp
  cases a with
  | inl a =>
    change Sum.inl (capAttachmentCapPoint x d a)=Sum.inr (incomingNativeBallMap n p) at ha
    cases ha
  | inr a =>
    change Sum.inr (incomingAttachmentCapPoint x d a)=Sum.inr (incomingNativeBallMap n p) at ha
    exact ⟨a,Sum.inr.inj ha,ht⟩

theorem outgoing_projection_parameter (p : actual962FullPiece x d n)
    (hp : outgoingProjection x d n S p∈tsupport (fC x d n S hn anchor B)) :
    ∃ a : UnitS3×capAttachmentTimeOpen x d,
      capAttachmentCapPoint x d a=outgoingCoarseProjection x d n p ∧ a.2.val<2*B.gamma/3 := by
  obtain ⟨a,ha,ht⟩ := original_cap_parameter x d n S hn anchor B
    (.inl (outgoingCoarseProjection x d n p)) hp
  cases a with
  | inl a =>
    change Sum.inl (capAttachmentCapPoint x d a)=Sum.inl (outgoingCoarseProjection x d n p) at ha
    exact ⟨a,Sum.inl.inj ha,ht⟩
  | inr a =>
    change Sum.inr (incomingAttachmentCapPoint x d a)=Sum.inl (outgoingCoarseProjection x d n p) at ha
    cases ha

#print axioms original_cap_parameter
#print axioms incoming_projection_continuous
#print axioms outgoing_projection_continuous
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderSupport
