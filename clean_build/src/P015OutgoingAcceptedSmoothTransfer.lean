import P015OutgoingAxisNeighborhood
import P015OutgoingRawTranslationRegular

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

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (β : ℝ) (hβ : 0<β) (hβb : β ≤ capAttachmentWidth x d)

def outgoingAcceptedProductCap (z : OutgoingBoundary x d n × outgoingSmallTime β) :
    CapFilledCarrier x d n :=
  (outgoingFullProductMap x d n (z.1,outgoingSmallTimeToAttachment x d β hβb z.2)).val.2

include hβ

/-- Local native smoothness at every boundary point is propagated to every
time in the SAME accepted interval by literal raw translations. The final
source is all of Y × (0,β), independently of the auxiliary local root widths. -/
theorem outgoingAcceptedProductCap_smooth_of_rawTranslations :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    (∀ c : ℝ, ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun a : outgoingShiftCapOpen x d n hn β hβb c =>
        (outgoingCapRawTranslation x d n hn β hβb c a).val)) →
    ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (outgoingAcceptedProductCap x d n β hβb) := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  intro hT z
  have hl : ∃ δ : ℝ, ∃ haδ : δ ≤ capAttachmentWidth x d, 0<δ ∧ δ≤β ∧
      ∃ U : TopologicalSpace.Opens (OutgoingBoundary x d n), z.1∈U ∧
        ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
          (fun w : U × outgoingSmallTime δ =>
            (outgoingFullProductMap x d n
              (w.1.val,outgoingSmallTimeToAttachment x d δ haδ w.2)).val.2) := by
    by_cases hz : z.1.val.2 ∈ range d.representative
    · exact outgoingAxis_exists_native_smooth_neighborhood x d n hn z.1 hz β hβ
    · exact outgoingRegular_exists_native_smooth_neighborhood x d n hn z.1 hz β hβ
  obtain ⟨δ,haδ,hδ,hδβ,U,hy,hF⟩ := hl
  let c : ℝ := z.2.val-δ/2
  let Ω : TopologicalSpace.Opens (OutgoingBoundary x d n × outgoingSmallTime β) :=
    ⟨{w | w.1∈U ∧ w.2.val-c ∈ Ioo 0 δ},
      (U.isOpen.preimage continuous_fst).inter
        (isOpen_Ioo.preimage ((continuous_subtype_val.comp continuous_snd).sub continuous_const))⟩
  have hzΩ : z∈Ω := by
    refine ⟨hy,?_,?_⟩ <;> dsimp only [c] <;> linarith
  let q : Ω → U × outgoingSmallTime δ := fun w =>
    (⟨w.val.1,w.property.1⟩,⟨w.val.2.val-c,w.property.2⟩)
  have hq : ContMDiff OutgoingNativeProductModel OutgoingNativeProductModel ∞ q := by
    have hyq : ContMDiff OutgoingNativeProductModel (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
        (fun w : Ω => (q w).1) := by
      apply (ContMDiff.subtypeVal_comp_iff U _).mp
      exact contMDiff_fst.comp contMDiff_subtype_val
    have htq : ContMDiff OutgoingNativeProductModel (modelWithCornersSelf ℝ ℝ) ∞
        (fun w : Ω => (q w).2) := by
      apply (ContMDiff.subtypeVal_comp_iff (outgoingSmallTime δ) _).mp
      exact ((contMDiff_subtype_val.comp contMDiff_snd).comp contMDiff_subtype_val).sub contMDiff_const
    exact hyq.prodMk htq
  let qT : Ω → OutgoingBoundary x d n × outgoingShiftTimeOpen β c := fun w =>
    (w.val.1,⟨w.val.2.val-c,
      ⟨w.property.2.1,w.property.2.2.trans_le hδβ⟩,
      by
        have hw : w.val.2.val ∈ Ioo 0 β := w.val.2.property
        simpa only [mem_preimage,sub_add_cancel] using hw⟩)
  let g : Ω → outgoingShiftCapOpen x d n hn β hβb c := fun w =>
    outgoingShiftCapHomeomorph x d n hn β hβb c (qT w)
  have hg : ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞ g := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingShiftCapOpen x d n hn β hβb c) _).mp
    exact hF.comp hq
  have he : (fun w : Ω =>
      (outgoingCapRawTranslation x d n hn β hβb c (g w)).val) =
      (fun w : Ω => outgoingAcceptedProductCap x d n β hβb w.val) := by
    funext w
    rw [show g w = outgoingShiftCapHomeomorph x d n hn β hβb c (qT w) from rfl,
      outgoingCapRawTranslation_apply,outgoingShiftCapHomeomorph_apply]
    change (outgoingFullProductMap x d n
      (outgoingShiftParameter x d n β hβb (-c)
        ((qT w).1,outgoingShiftTime β c (qT w).2))).val.2 = _
    have hp : outgoingShiftParameter x d n β hβb (-c)
        ((qT w).1,outgoingShiftTime β c (qT w).2) =
        (w.val.1,outgoingSmallTimeToAttachment x d β hβb w.val.2) := by
      refine Prod.ext rfl (Subtype.ext ?_)
      change w.val.2.val-c+c=w.val.2.val
      ring
    rw [hp]
    rfl
  have hs := (hT c).comp hg
  change ContMDiff OutgoingNativeProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
    (fun w : Ω => (outgoingCapRawTranslation x d n hn β hβb c (g w)).val) at hs
  rw [he] at hs
  exact (contMDiffAt_subtype_iff (x := (⟨z,hzΩ⟩ : Ω))).mp (hs ⟨z,hzΩ⟩)

#print axioms outgoingAcceptedProductCap_smooth_of_rawTranslations
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
