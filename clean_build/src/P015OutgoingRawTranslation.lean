import P015OutgoingCapHomeomorph
import P015OutgoingRegularSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment

/-- Both the starting and translated raw attachment times lie in the same
accepted interval. No independent shorter width is introduced. -/
def outgoingShiftTimeOpen (β c : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo 0 β ∩ (fun s : ℝ => s+c) ⁻¹' Ioo 0 β,
    isOpen_Ioo.inter (isOpen_Ioo.preimage (continuous_id.add continuous_const))⟩

def outgoingShiftTime (β c : ℝ) (s : outgoingShiftTimeOpen β c) :
    outgoingShiftTimeOpen β (-c) :=
  ⟨s.val+c,s.property.2,by simpa only [mem_preimage,add_neg_cancel_right] using s.property.1⟩

def outgoingShiftTimeHomeomorph (β c : ℝ) :
    outgoingShiftTimeOpen β c ≃ₜ outgoingShiftTimeOpen β (-c) where
  toFun := outgoingShiftTime β c
  invFun s := ⟨s.val-c,by simpa only [mem_preimage,sub_eq_add_neg] using s.property.2,
    by simpa only [mem_preimage,sub_add_cancel] using s.property.1⟩
  left_inv s := by apply Subtype.ext; change s.val+c-c=s.val; ring
  right_inv s := by apply Subtype.ext; change s.val-c+c=s.val; ring
  continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk _

theorem outgoingShiftTime_smooth (β c : ℝ) :
    ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ∞
      (outgoingShiftTime β c) := by
  apply (ContMDiff.subtypeVal_comp_iff (outgoingShiftTimeOpen β (-c)) _).mp
  exact contMDiff_subtype_val.add contMDiff_const

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβb : β ≤ capAttachmentWidth x d) (c : ℝ)

def outgoingShiftParameter (z : OutgoingBoundary x d n × outgoingShiftTimeOpen β c) :
    OutgoingProductCollar x d n :=
  (z.1,⟨z.2.val,z.2.property.1.1,z.2.property.1.2.trans_le hβb⟩)

theorem outgoingShiftParameter_isOpenEmbedding :
    Topology.IsOpenEmbedding (outgoingShiftParameter x d n β hβb c) := by
  have ht : Topology.IsOpenEmbedding (fun s : outgoingShiftTimeOpen β c =>
      (⟨s.val,s.property.1.1,s.property.1.2.trans_le hβb⟩ : capAttachmentTimeOpen x d)) := by
    apply Topology.IsOpenEmbedding.of_comp _ (capAttachmentTimeOpen x d).isOpen.isOpenEmbedding_subtypeVal
    exact (outgoingShiftTimeOpen β c).isOpen.isOpenEmbedding_subtypeVal
  exact Topology.IsOpenEmbedding.id.prodMap ht

def outgoingShiftCapMap (z : OutgoingBoundary x d n × outgoingShiftTimeOpen β c) :
    CapFilledCarrier x d n :=
  (outgoingFullCapHomeomorph x d n hn (outgoingShiftParameter x d n β hβb c z)).val

theorem outgoingShiftCapMap_isOpenEmbedding :
    Topology.IsOpenEmbedding (outgoingShiftCapMap x d n hn β hβb c) :=
  (outgoingFilledCapCollarOpen x d n).isOpen.isOpenEmbedding_subtypeVal.comp
    ((outgoingFullCapHomeomorph x d n hn).isOpenEmbedding.comp
      (outgoingShiftParameter_isOpenEmbedding x d n β hβb c))

def outgoingShiftCapOpen : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
  ⟨range (outgoingShiftCapMap x d n hn β hβb c),
    (outgoingShiftCapMap_isOpenEmbedding x d n hn β hβb c).isOpen_range⟩

def outgoingShiftCapHomeomorph :
    OutgoingBoundary x d n × outgoingShiftTimeOpen β c ≃ₜ
      outgoingShiftCapOpen x d n hn β hβb c :=
  (outgoingShiftCapMap_isOpenEmbedding x d n hn β hβb c).isEmbedding.toHomeomorph

@[simp] theorem outgoingShiftCapHomeomorph_apply
    (z : OutgoingBoundary x d n × outgoingShiftTimeOpen β c) :
    (outgoingShiftCapHomeomorph x d n hn β hβb c z).val =
      outgoingShiftCapMap x d n hn β hβb c z := rfl

def outgoingShiftCapToFull (a : outgoingShiftCapOpen x d n hn β hβb c) :
    outgoingFilledCapCollarOpen x d n := by
  refine ⟨a.val,?_⟩
  obtain ⟨z,hz⟩ := a.property
  rw [← hz]
  exact (outgoingFullCapHomeomorph x d n hn (outgoingShiftParameter x d n β hβb c z)).property

theorem outgoingShiftCapHomeomorph_inverse_parameter
    (a : outgoingShiftCapOpen x d n hn β hβb c) :
    outgoingShiftParameter x d n β hβb c
        ((outgoingShiftCapHomeomorph x d n hn β hβb c).symm a) =
      (outgoingFullCapHomeomorph x d n hn).symm
        (outgoingShiftCapToFull x d n hn β hβb c a) := by
  apply (outgoingFullCapHomeomorph x d n hn).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  have h := congrArg Subtype.val ((outgoingShiftCapHomeomorph x d n hn β hβb c).apply_symm_apply a)
  exact h

/-- The actual full cap map conjugated by literal raw time translation.
Every sheet and the entire normal axis are retained on the exact open sets. -/
def outgoingCapRawTranslation :
    outgoingShiftCapOpen x d n hn β hβb c ≃ₜ outgoingShiftCapOpen x d n hn β hβb (-c) :=
  (outgoingShiftCapHomeomorph x d n hn β hβb c).symm.trans
    (((Homeomorph.refl (OutgoingBoundary x d n)).prodCongr (outgoingShiftTimeHomeomorph β c)).trans
      (outgoingShiftCapHomeomorph x d n hn β hβb (-c)))

theorem outgoingCapRawTranslation_apply
    (z : OutgoingBoundary x d n × outgoingShiftTimeOpen β c) :
    outgoingCapRawTranslation x d n hn β hβb c
        (outgoingShiftCapHomeomorph x d n hn β hβb c z) =
      outgoingShiftCapHomeomorph x d n hn β hβb (-c)
        (z.1,outgoingShiftTime β c z.2) := by
  change outgoingShiftCapHomeomorph x d n hn β hβb (-c)
    (((Homeomorph.refl (OutgoingBoundary x d n)).prodCongr (outgoingShiftTimeHomeomorph β c))
      ((outgoingShiftCapHomeomorph x d n hn β hβb c).symm
        (outgoingShiftCapHomeomorph x d n hn β hβb c z))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem outgoingShiftCapMap_physical
    (z : OutgoingBoundary x d n × outgoingShiftTimeOpen β c) :
    (capBranchedProjection x d n (outgoingShiftCapMap x d n hn β hβb c z)).val =
      (capAttachmentCapPoint x d (z.1.val.2,(outgoingShiftParameter x d n β hβb c z).2)).val := by
  change (capBranchedProjection x d n
    (outgoingFullProductMap x d n (outgoingShiftParameter x d n β hβb c z)).val.2).val = _
  rw [(outgoingFullProductMap x d n (outgoingShiftParameter x d n β hβb c z)).property,
    outgoingFullProductMap_parameter]
  rfl

theorem outgoingCapRawTranslation_physical
    (z : OutgoingBoundary x d n × outgoingShiftTimeOpen β c) :
    (capBranchedProjection x d n
      (outgoingCapRawTranslation x d n hn β hβb c
        (outgoingShiftCapHomeomorph x d n hn β hβb c z)).val).val =
      (capAttachmentCapPoint x d
        (z.1.val.2,(outgoingShiftParameter x d n β hβb (-c)
          (z.1,outgoingShiftTime β c z.2)).2)).val := by
  rw [outgoingCapRawTranslation_apply,outgoingShiftCapHomeomorph_apply]
  exact outgoingShiftCapMap_physical x d n hn β hβb (-c) _

theorem outgoingCapRawTranslation_raw_time
    (z : OutgoingBoundary x d n × outgoingShiftTimeOpen β c) :
    ((outgoingShiftCapHomeomorph x d n hn β hβb (-c)).symm
      (outgoingCapRawTranslation x d n hn β hβb c
        (outgoingShiftCapHomeomorph x d n hn β hβb c z))).2.val = z.2.val+c := by
  rw [outgoingCapRawTranslation_apply,Homeomorph.symm_apply_apply]
  rfl

theorem outgoingCapRawTranslation_boundary
    (z : OutgoingBoundary x d n × outgoingShiftTimeOpen β c) :
    ((outgoingShiftCapHomeomorph x d n hn β hβb (-c)).symm
      (outgoingCapRawTranslation x d n hn β hβb c
        (outgoingShiftCapHomeomorph x d n hn β hβb c z))).1 = z.1 := by
  rw [outgoingCapRawTranslation_apply,Homeomorph.symm_apply_apply]

#print axioms outgoingCapRawTranslation
#print axioms outgoingCapRawTranslation_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
