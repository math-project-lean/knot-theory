import P015OutgoingAcceptedInverseTransfer
import P015OutgoingAcceptedSmoothTransfer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment

/-- Identity on the literal accepted raw clock. -/
def outgoingAcceptedClockHomeomorph (β : ℝ) : outgoingSmallTime β ≃ₜ outgoingShiftTimeOpen β 0 where
  toFun s := ⟨s.val,s.property,by
    change s.val+0 ∈ Ioo 0 β
    simpa only [add_zero] using (show s.val∈Ioo 0 β from s.property)⟩
  invFun s := ⟨s.val,s.property.1⟩
  left_inv s := Subtype.ext rfl
  right_inv s := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβb : β ≤ capAttachmentWidth x d)

/-- The exact actual cap homeomorphism restricted to all Y×(0,β). -/
def outgoingAcceptedCapHomeomorph :
    OutgoingBoundary x d n × outgoingSmallTime β ≃ₜ outgoingShiftCapOpen x d n hn β hβb 0 :=
  ((Homeomorph.refl (OutgoingBoundary x d n)).prodCongr (outgoingAcceptedClockHomeomorph β)).trans
    (outgoingShiftCapHomeomorph x d n hn β hβb 0)

theorem outgoingAcceptedCapHomeomorph_apply (z : OutgoingBoundary x d n × outgoingSmallTime β) :
    (outgoingAcceptedCapHomeomorph x d n hn β hβb z).val =
      outgoingAcceptedProductCap x d n β hβb z := rfl

theorem outgoingAcceptedCapHomeomorph_inverse
    (a : outgoingShiftCapOpen x d n hn β hβb 0) :
    ((outgoingAcceptedCapHomeomorph x d n hn β hβb).symm a).1 =
      (outgoingAcceptedProductInverse x d n hn β hβb a).1 ∧
    ((outgoingAcceptedCapHomeomorph x d n hn β hβb).symm a).2.val =
      (outgoingAcceptedProductInverse x d n hn β hβb a).2.val := by
  have h := outgoingShiftCapHomeomorph_inverse_parameter x d n hn β hβb 0 a
  exact ⟨congrArg Prod.fst h,congrArg (fun z : OutgoingProductCollar x d n => z.2.val) h⟩

/-- Both arrows use the original cap native structure and the original full
boundary native structure. The source and target are exactly those of the
already proved all-sheet homeomorphism. -/
def outgoingAcceptedCapDiffeomorph :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingAcceptedProductCap x d n β hβb) →
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) OutgoingNativeProductModel ∞
      (outgoingAcceptedProductInverse x d n hn β hβb) →
    Diffeomorph OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4)
      (OutgoingBoundary x d n × outgoingSmallTime β)
      (outgoingShiftCapOpen x d n hn β hβb 0) ∞ := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  intro hF hP
  refine {
    toEquiv := (outgoingAcceptedCapHomeomorph x d n hn β hβb).toEquiv
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff (outgoingShiftCapOpen x d n hn β hβb 0) _).mp
    exact hF
  · have hy : (fun a => ((outgoingAcceptedCapHomeomorph x d n hn β hβb).symm a).1) =
        (fun a => (outgoingAcceptedProductInverse x d n hn β hβb a).1) :=
      funext (fun a => (outgoingAcceptedCapHomeomorph_inverse x d n hn β hβb a).1)
    have ht : (fun a => ((outgoingAcceptedCapHomeomorph x d n hn β hβb).symm a).2.val) =
        (fun a => (outgoingAcceptedProductInverse x d n hn β hβb a).2.val) :=
      funext (fun a => (outgoingAcceptedCapHomeomorph_inverse x d n hn β hβb a).2)
    have hys : ContMDiff (modelWithCornersEuclideanHalfSpace 4)
        (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
        (fun a => ((outgoingAcceptedCapHomeomorph x d n hn β hβb).symm a).1) := hy.symm ▸ hP.fst
    have hts : ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
        (fun a => ((outgoingAcceptedCapHomeomorph x d n hn β hβb).symm a).2) := by
      apply (ContMDiff.subtypeVal_comp_iff (outgoingSmallTime β) _).mp
      change ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersSelf ℝ ℝ) ∞
        (fun a => ((outgoingAcceptedCapHomeomorph x d n hn β hβb).symm a).2.val)
      rw [ht]
      exact contMDiff_subtype_val.comp hP.snd
    exact hys.prodMk hts

#print axioms outgoingAcceptedCapDiffeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
