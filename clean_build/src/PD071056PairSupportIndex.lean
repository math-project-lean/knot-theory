import PD071056AmbientDiagram
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

abbrev SupportPairIndex (Y : TopCat.{0}) (U V : Set Y) := AmbientSupportIndex Y U × AmbientSupportIndex Y V

def supportPairUnion (Y : TopCat.{0}) (U V : Set Y) :
    SupportPairIndex Y U V →o AmbientSupportIndex Y (U ∪ V) where
  toFun p := ⟨⟨p.1.val.val ∪ p.2.val.val,p.1.val.property.union p.2.val.property⟩,
    union_subset_union p.1.property p.2.property⟩
  monotone' := by
    intro p r h
    exact union_subset_union h.1 h.2

def supportPairInter (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) :
    SupportPairIndex Y U V →o AmbientSupportIndex Y (U ∩ V) where
  toFun p := ⟨⟨p.1.val.val ∩ p.2.val.val,p.1.val.property.inter p.2.val.property⟩,
    inter_subset_inter p.1.property p.2.property⟩
  monotone' := by
    intro p r h
    exact inter_subset_inter h.1 h.2

theorem supportPairUnion_cofinal (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (C : AmbientSupportIndex Y (U ∪ V)) :
    ∃ p, C ≤ supportPairUnion Y U V p := by
  obtain ⟨K,L,e⟩ := compact_pair_union_cofinal Y U V hU hV C.val C.property
  refine ⟨(ambientSupportImage Y U K,ambientSupportImage Y V L),?_⟩
  change C.val.val ⊆ (imageCompactSupport Y U K).val ∪ (imageCompactSupport Y V L).val
  simpa only [e] using (subset_rfl : C.val.val ⊆ C.val.val)

theorem supportPairInter_cofinal (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (C : AmbientSupportIndex Y (U ∩ V)) : ∃ p, C ≤ supportPairInter Y U V p := by
  obtain ⟨K,L,e⟩ := compact_pair_inter_cofinal Y U V C.val C.property
  refine ⟨(ambientSupportImage Y U K,ambientSupportImage Y V L),?_⟩
  change C.val.val ⊆ (imageCompactSupport Y U K).val ∩ (imageCompactSupport Y V L).val
  simpa only [e] using (subset_rfl : C.val.val ⊆ C.val.val)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
