import PD071056CompactLimit
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

def imageCompactSupport (Y : TopCat.{0}) (U : Set Y)
    (K : CompactSupportIndex (TopCat.of U)) : CompactSupportIndex Y :=
  ⟨Subtype.val '' K.val, K.property.image continuous_subtype_val⟩

theorem imageCompactSupport_subset (Y : TopCat.{0}) (U : Set Y)
    (K : CompactSupportIndex (TopCat.of U)) : (imageCompactSupport Y U K).val ⊆ U := by
  rintro _ ⟨z,_,rfl⟩
  exact z.property

theorem imageCompactSupport_preimage (Y : TopCat.{0}) (U : Set Y)
    (K : CompactSupportIndex (TopCat.of U)) :
    (Subtype.val : U → Y) ⁻¹' (imageCompactSupport Y U K).val = K.val := by
  ext z
  constructor
  · rintro ⟨w,hw,e⟩
    exact (Subtype.val_injective e) ▸ hw
  · intro hz
    exact ⟨z,hz,rfl⟩

theorem imageCompactSupport_mono (Y : TopCat.{0}) (U : Set Y)
    {K L : CompactSupportIndex (TopCat.of U)} (h : K ≤ L) :
    imageCompactSupport Y U K ≤ imageCompactSupport Y U L := image_mono h

/-- Canonical equality with the intrinsic support pair, not an assumed cohomology identification. -/
theorem intrinsic_excision_pair (Y : TopCat.{0}) (U : Set Y)
    (K : CompactSupportIndex (TopCat.of U)) :
    TopPair.interPair U (imageCompactSupport Y U K).valᶜ =
      TopPair.ofSubset (X:=TopCat.of U) K.valᶜ := by
  rw [excision_source_pair, imageCompactSupport_preimage]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
