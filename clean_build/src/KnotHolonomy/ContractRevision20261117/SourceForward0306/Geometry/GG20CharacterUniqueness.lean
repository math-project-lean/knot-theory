import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20PhysicalEndHomology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.Unknotting.KnotType

/-- A consequence of the constructed integral equivalence, not a primitive/rank hypothesis. -/
theorem originalExterior_positive_meridian_spans (K : Representative) (anchor : Circle)
    (D : GG19Data K anchor) (z : H1 (ExteriorOpen K)) :
    z = originalExteriorIntegerEquiv K anchor D z • originalExteriorPositiveMeridianClass K anchor := by
  apply (originalExteriorIntegerEquiv K anchor D).injective
  have hm := map_zsmul (originalExteriorIntegerEquiv K anchor D).toAddMonoidHom
    (originalExteriorIntegerEquiv K anchor D z) (originalExteriorPositiveMeridianClass K anchor)
  have hp : (originalExteriorIntegerEquiv K anchor D).toAddMonoidHom
      (originalExteriorPositiveMeridianClass K anchor)=1 :=
    originalExteriorInteger_positive_meridian K anchor D
  rw [hp] at hm
  simpa using hm.symm

/-- Internal universal property; the eventual original cap character must
supply its actual positive-generator normalization, not a new SOURCE premise. -/
theorem originalExterior_integer_character_unique (K : Representative) (anchor : Circle)
    (D : GG19Data K anchor) (chi : H1 (ExteriorOpen K) →+ ℤ)
    (hchi : chi (originalExteriorPositiveMeridianClass K anchor)=1) :
    chi = (originalExteriorIntegerEquiv K anchor D).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro z
  have hz := originalExterior_positive_meridian_spans K anchor D z
  have hh := congrArg chi hz
  rw [map_zsmul,hchi] at hh
  simpa using hh

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.originalExterior_positive_meridian_spans
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.originalExterior_integer_character_unique
