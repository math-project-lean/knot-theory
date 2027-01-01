import Incoming800LiftEmbeddingV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceNativeComplexCover
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam



open SourceActualTwoCapComplement SourceActualIncomingNativeCapGauge001

open SourceActualIncomingAttachmentSmooth001
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open GG25Canonical
set_option allowUnsafeReducibility true in
attribute [local reducible] axisPlane punctBox

theorem incoming800_signed_upstairs_openEmbedding {a : axisPlane} {r : ℝ}
    {U : Set (IncomingNativeFilledSeam x d n)} (hU : IsOpen U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) :
    IsOpenEmbedding (fun q=>incoming773LiftPoint x d n (E q).val) :=
  (incoming800LiftPoint_openEmbedding x d n).comp (hU.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding)

theorem incoming800_signed_restriction_openEmbedding {a : axisPlane} {r : ℝ}
    {U : Set (IncomingNativeFilledSeam x d n)} (hU : IsOpen U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U)
    (A : Set (punctBox (a:=a) (R:=r))) (hA : IsOpen A) :
    IsOpenEmbedding (fun q : A=>incoming773LiftPoint x d n (E q.val).val) :=
  (incoming800_signed_upstairs_openEmbedding x d n hU E).comp hA.isOpenEmbedding_subtypeVal

theorem incoming800_signed_upstairs_homeomorph {a : axisPlane} {r : ℝ}
    {U : Set (IncomingNativeFilledSeam x d n)} (hU : IsOpen U)
    (E : punctBox (a:=a) (R:=r) ≃ₜ U) :
    ∃ H : punctBox (a:=a) (R:=r) ≃ₜ range (fun q=>incoming773LiftPoint x d n (E q).val),
      (∀ q,(H q).val=incoming773LiftPoint x d n (E q).val) ∧
      (∀ v,incoming773LiftPoint x d n (E (H.symm v)).val=v.val) ∧ (∀ q,H.symm (H q)=q) := by
  let H := (incoming800_signed_upstairs_openEmbedding x d n hU E).isEmbedding.toHomeomorph
  exact ⟨H,fun _=>rfl,fun v=>congrArg Subtype.val (H.apply_symm_apply v),H.symm_apply_apply⟩
#print axioms incoming800_signed_upstairs_homeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
