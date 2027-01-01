import PD071056AmbientSupportIndex
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

instance ambientSupportPartialOrder (Y : TopCat.{0}) (U : Set Y) :
    PartialOrder (AmbientSupportIndex Y U) :=
  inferInstanceAs (PartialOrder {K : CompactSupportIndex Y // K.val ⊆ U})

def ambientSupportOrderIso (Y : TopCat.{0}) (U : Set Y) :
    CompactSupportIndex (TopCat.of U) ≃o AmbientSupportIndex Y U where
  toFun := ambientSupportImage Y U
  invFun := ambientSupportPreimage Y U
  left_inv := ambientSupportPreimage_image Y U
  right_inv := ambientSupportImage_preimage Y U
  map_rel_iff' := by
    intro K L
    change Subtype.val '' K.val ⊆ Subtype.val '' L.val ↔ K.val ⊆ L.val
    constructor
    · intro h z hz
      obtain ⟨w,hw,e⟩ := h ⟨z,hz,rfl⟩
      exact (Subtype.val_injective e) ▸ hw
    · exact image_mono
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
