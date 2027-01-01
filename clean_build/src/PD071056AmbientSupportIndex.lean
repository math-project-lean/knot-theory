import PD071056IntrinsicSupport
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

/-- Compact supports carried by an actual open subspace, still viewed in the ambient space. -/
def AmbientSupportIndex (Y : TopCat.{0}) (U : Set Y) :=
  {K : CompactSupportIndex Y // K.val ⊆ U}

/-- Compactness is transported through the actual subtype map; no properness of the open inclusion is asserted. -/
theorem compact_support_preimage {Y : TopCat.{0}} {U K : Set Y}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompact ((Subtype.val : U → Y) ⁻¹' K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → U := fun z => ⟨z.val,hKU z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hr : Set.range f = (Subtype.val : U → Y) ⁻¹' K := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact w.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,Subtype.ext rfl⟩
  rw [← hr]
  exact isCompact_range hf

def ambientSupportImage (Y : TopCat.{0}) (U : Set Y)
    (K : CompactSupportIndex (TopCat.of U)) : AmbientSupportIndex Y U :=
  ⟨imageCompactSupport Y U K, imageCompactSupport_subset Y U K⟩

def ambientSupportPreimage (Y : TopCat.{0}) (U : Set Y)
    (K : AmbientSupportIndex Y U) : CompactSupportIndex (TopCat.of U) :=
  ⟨Subtype.val ⁻¹' K.val.val,compact_support_preimage K.val.property K.property⟩

theorem ambientSupportPreimage_image (Y : TopCat.{0}) (U : Set Y)
    (K : CompactSupportIndex (TopCat.of U)) :
    ambientSupportPreimage Y U (ambientSupportImage Y U K) = K := by
  apply Subtype.ext
  exact imageCompactSupport_preimage Y U K

theorem ambientSupportImage_preimage (Y : TopCat.{0}) (U : Set Y)
    (K : AmbientSupportIndex Y U) :
    ambientSupportImage Y U (ambientSupportPreimage Y U K) = K := by
  apply Subtype.ext
  apply Subtype.ext
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hw
  · intro hz
    exact ⟨⟨z,K.property hz⟩,hz,rfl⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
