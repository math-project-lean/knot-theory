import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingSheetHomeomorph
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02Elementary
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
abbrev EitherFilled := ActualOutgoingFilledSeam x d n ⊕ IncomingNativeFilledSeam x d n
def eitherParameter : EitherFilled x d n → actualTwoCapParameters x d
 | .inl z => .inl z.val.1
 | .inr z => .inr z.val.1
def eitherBranch : EitherFilled x d n → Prop
 | .inl z => z.val.2 ∈ range (capBranchInclusion x d n)
 | .inr z => z.val.2 = 0
variable (G : Completion.Geometry d.disk) (C : AdaptedNormalChart G)
def MatchedFull := {z : EitherFilled x d n × Model 4 //
  z.2 ∈ uniformizingSource G n C ∧ uniformizingMap G n C z.2 =
    (actualTwoCapOriginalPoint x d G (eitherParameter x d n z.1)).val}
variable (z : MatchedFull x d n G C)
theorem matchedOverlap : (actualTwoCapOverlap x d G
    (actualTwoCapPoint x d (eitherParameter x d n z.val.1))).val = uniformizingMap G n C z.val.2 :=
  (congrArg Subtype.val (actualTwoCapOverlap_on x d G _)).trans z.property.2.symm
theorem matchedBranch : eitherBranch x d n z.val.1 ↔ normalProjection z.val.2 = 0 := by
  rw [←GG13.actualUniformizingMap_surface_iff G n C _ z.property.1,z.property.2]
  cases e : z.val.1 with
  | inl q => exact (actualOutgoingFilledOriginal_axis_iff x d G n q).symm
  | inr q => exact incomingNativeSeam_original_axis x d G n q
theorem GG02_segment_matched_puncture (b c : Model 4) (t : ℝ)
    (h : GG02.normalDet (normalProjection b) (normalProjection c) ≠ 0)
    (eq : z.val.2 = GG02.nativeSegment b c t) :
    ¬eitherBranch x d n z.val.1 ∧ z.val.2∈OffAxisSource (G:=G) n C := by
  have hh := GG02.nativeSegment_avoids_axis b c h t
  rw [←eq] at hh
  exact ⟨fun he=>hh ((matchedBranch x d n G C z).mp he),
    by rw [GG13.actualOffAxisSource_eq]; exact ⟨z.property.1,hh⟩⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.matchedOverlap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.GG02_segment_matched_puncture
