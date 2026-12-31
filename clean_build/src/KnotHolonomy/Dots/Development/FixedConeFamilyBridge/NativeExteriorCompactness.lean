import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeExteriorCompactAssembly
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeExteriorNormalization

/-!
# Native points for the actual compact exterior spatial set

Every point in the fixed exterior spatial support is recovered as an actual
native complement point outside the displayed tube.  These identities feed
the native local first-regularity supplier and the finite compact assembly.
The final global native compactness theorem is added only after that actual
local supplier has passed its native core-identification proof.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff BoundedContinuousFunction SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge
open SphereIntegration ReferenceConnection SU2OneForm SpatialHessian

/-- An actual native complement point represented by the fixed spatial
exterior support; this choice uses only the original coordinate image. -/
def nativeExteriorPointOfSpatial (K : Representative) (z₀ : Circle) (R : ℝ)
    (x : nativeExteriorSpatialSet K z₀ R) : Complement K :=
  (show ∃ p : Complement K, p ∈ (complementTubeBall K R)ᶜ ∧
    complementCoordinates K z₀ p = nativeSpatialToCoordinate (x : Spatial) from x.property).choose

theorem nativeExteriorPointOfSpatial_outside (K : Representative) (z₀ : Circle) (R : ℝ)
    (x : nativeExteriorSpatialSet K z₀ R) :
    nativeExteriorPointOfSpatial K z₀ R x ∉ complementTubeBall K R :=
  (show ∃ p : Complement K, p ∈ (complementTubeBall K R)ᶜ ∧
    complementCoordinates K z₀ p = nativeSpatialToCoordinate (x : Spatial) from x.property).choose_spec.1

theorem nativeExteriorPointOfSpatial_coordinates (K : Representative) (z₀ : Circle) (R : ℝ)
    (x : nativeExteriorSpatialSet K z₀ R) :
    nativeSpatialCoordinates K z₀ (nativeExteriorPointOfSpatial K z₀ R x) = x := by
  apply nativeSpatialToCoordinate.injective
  rw [nativeSpatialCoordinates, nativeSpatialToCoordinate.apply_symm_apply]
  exact (show ∃ p : Complement K, p ∈ (complementTubeBall K R)ᶜ ∧
    complementCoordinates K z₀ p = nativeSpatialToCoordinate (x : Spatial) from x.property).choose_spec.2

theorem nativeExteriorPointOfSpatial_frozenCenter (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (R : ℝ) (x : nativeExteriorSpatialSet K z₀ R) :
    nativeFrozenSpatialCenter K hnu z₀ (nativeExteriorPointOfSpatial K z₀ R x) =
      (nativeFrozenSpatialChange K hnu z₀ (nativeExteriorPointOfSpatial K z₀ R x)).symm x := by
  rw [nativeFrozenSpatialCenter, nativeExteriorPointOfSpatial_coordinates]

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
