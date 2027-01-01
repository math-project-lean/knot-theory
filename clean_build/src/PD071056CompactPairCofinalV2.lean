import PD071056AmbientIndexEquivV2
import PD071056CompactSplit
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

theorem ambientSupportPreimage_image_readback (Y : TopCat.{0}) (U : Set Y)
    (K : CompactSupportIndex Y) (hK : K.val ⊆ U) :
    (imageCompactSupport Y U (ambientSupportPreimage Y U ⟨K,hK⟩)).val = K.val :=
  congrArg (fun k : AmbientSupportIndex Y U => k.val.val)
    (ambientSupportImage_preimage Y U ⟨K,hK⟩)

/-- Every actual compact union-support is attained by an intrinsic pair of supports. -/
theorem compact_pair_union_cofinal (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (C : CompactSupportIndex Y) (hC : C.val ⊆ U ∪ V) :
    ∃ K : CompactSupportIndex (TopCat.of U), ∃ L : CompactSupportIndex (TopCat.of V),
      (imageCompactSupport Y U K).val ∪ (imageCompactSupport Y V L).val = C.val := by
  obtain ⟨A,B,cA,cB,aU,bV,eq⟩ := compact_support_open_split C.property hU hV hC
  refine ⟨ambientSupportPreimage Y U ⟨⟨A,cA⟩,aU⟩,
    ambientSupportPreimage Y V ⟨⟨B,cB⟩,bV⟩,?_⟩
  rw [ambientSupportPreimage_image_readback,ambientSupportPreimage_image_readback]
  exact eq

/-- The intersection diagram is cofinal by using the same actual compact support on both sides. -/
theorem compact_pair_inter_cofinal (Y : TopCat.{0}) (U V : Set Y)
    (C : CompactSupportIndex Y) (hC : C.val ⊆ U ∩ V) :
    ∃ K : CompactSupportIndex (TopCat.of U), ∃ L : CompactSupportIndex (TopCat.of V),
      (imageCompactSupport Y U K).val ∩ (imageCompactSupport Y V L).val = C.val := by
  refine ⟨ambientSupportPreimage Y U ⟨C,fun z hz => (hC hz).1⟩,
    ambientSupportPreimage Y V ⟨C,fun z hz => (hC hz).2⟩,?_⟩
  rw [ambientSupportPreimage_image_readback,ambientSupportPreimage_image_readback,inter_self]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
