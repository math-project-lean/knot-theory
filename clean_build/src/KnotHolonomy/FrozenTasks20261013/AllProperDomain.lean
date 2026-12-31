import KnotHolonomy.Geometry.IntrinsicImmersedDisk
import KnotHolonomy.Geometry.NeatDiskCollarStraightening

/-!
# FLOER.ALL_PROPER_DOMAIN: fixed statement draft

Prove `Goal` in a separate solution module. This file defines the requested
proposition only; it asserts no witness or proof. Keep the literal representative
`K`, both disk carriers, both existing count definitions, and all quantifiers.
The output map may differ from the input map. No neatness hypothesis is supplied.
The required positive count inequality allows zero; negative counts are unbounded.

Frozen definitions: CP020 source tree
  e46e604ecb16b557307a45e4625565d9e871978088d0ee3d8f7d8dc71b7c08e7
Validation status is recorded separately; this declaration is not its proof.
-/

noncomputable section

namespace KnotHolonomy.FrozenTasks20261013.AllProperDomain

/-- Every intrinsic proper disk admits a collared working disk for the same
literal knot representative, without increasing its positive double-image count. -/
def Goal : Prop :=
  ∀ (K : KnotHolonomy.Unknotting.KnotType.Representative)
    (D : KnotHolonomy.Geometry.IntrinsicImmersedDisk.IntrinsicProperImmersedDisk K),
    ∃ G : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K,
      KnotHolonomy.Dots.SharedGeometry.positiveDoublePointCount G ≤
        KnotHolonomy.Geometry.IntrinsicImmersedDisk.intrinsicPositiveDoublePointCount D

end KnotHolonomy.FrozenTasks20261013.AllProperDomain
