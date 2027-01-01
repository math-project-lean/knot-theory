import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
import KnotHolonomy.ContractRevision20261109.SourceUnknotMeridianGenerator

/-!
The full-axis fixed-ball normal cover restricts to the actual original
incoming knot complement. It fixes the original frozen basepoint and maps
the literal positive meridian circle z to the SAME circle z^n. This supplies
the physical n-power readback for the genuine subgroup quotient cover.
No knot-complement model or outgoing cap is substituted.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function Filter Topology Metric Manifold
open scoped Topology ContDiff InnerProductSpace Manifold

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local instance : Fact (Module.finrank ℝ V4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261031.NativeActualMeridianCircle
open KnotHolonomy.ContractRevision20261031.NativeActualMeridianFrozenTransport
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open SourceActualIncomingBallNative001 SourceNativeComplexCover SourceNativeLiftDeck

theorem incomingNativeSphereMap_divisor_iff (n : ℕ) (p : UnitS3) :
    incomingNativeSphereMap n p ∈ range unknotRepresentative ↔ p ∈ range unknotRepresentative := by
  rw [sphere_unknot_image_iff, sphere_unknot_image_iff]
  change (incomingNativeCover n p.val) 2 = 0 ∧ (incomingNativeCover n p.val) 3 = 0 ↔
    p.val 2 = 0 ∧ p.val 3 = 0
  rw [← incomingNormalCoordinate_zero_iff, ← incomingNormalCoordinate_zero_iff,
    incomingNativeCover_axis_iff]

def incomingNativeBoundaryMap (n : ℕ) :
    C(Complement unknotRepresentative, Complement unknotRepresentative) where
  toFun p := ⟨incomingNativeSphereMap n p.val,
    fun h => p.property ((incomingNativeSphereMap_divisor_iff n p.val).mp h)⟩
  continuous_toFun := ((incomingNativeSphereMap n).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem incomingNativeBoundaryMap_value (n : ℕ) (p : Complement unknotRepresentative) :
    ((incomingNativeBoundaryMap n p).val : V4) = incomingNativeCover n (p.val : V4) := rfl

theorem incomingNativeBoundaryMap_surjective (n : ℕ) (hn : 0 < n) :
    Surjective (incomingNativeBoundaryMap n) := by
  intro p
  obtain ⟨q, hq⟩ := incomingNativeSphereMap_surjective n hn p.val
  have hcomp : q ∉ range unknotRepresentative := by
    intro h
    exact p.property (hq ▸ (incomingNativeSphereMap_divisor_iff n q).mpr h)
  exact ⟨⟨q, hcomp⟩, Subtype.ext hq⟩

theorem incomingBoundary_normal_ne_zero (p : Complement unknotRepresentative) :
    incomingNormalCoordinate (p.val : V4) ≠ 0 := by
  intro h
  exact p.property ((sphere_unknot_image_iff p.val).mpr
    ((incomingNormalCoordinate_zero_iff (p.val : V4)).mp h))

theorem incomingNativeBoundaryMap_smooth (n : ℕ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (incomingNativeBoundaryMap n) := by
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, V4) ∞
      (fun q : Complement unknotRepresentative => (q.val : V4)) :=
    contMDiff_coe_sphere.comp (contMDiff_subtype_val (U := complementOpen unknotRepresentative))
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, V4) ∞
      (fun q : Complement unknotRepresentative => incomingNativeCover n (q.val : V4)) := by
    intro q
    exact ContDiffAt.comp_contMDiffAt (f := fun q : Complement unknotRepresentative => (q.val : V4))
      (x := q) (incomingNativeCover_smoothAt n (incomingBoundary_normal_ne_zero q)) (hv q)
  apply (ContMDiff.subtypeVal_comp_iff (complementOpen unknotRepresentative) _).mp
  exact hc.codRestrict_sphere (fun q => (incomingNativeSphereMap n q.val).property)

@[simp] theorem incomingNormalCoordinate_position_one :
    incomingNormalCoordinate (ambientPosition unknotRepresentative 1) = 0 := by
  change Complex.orthonormalBasisOneI.repr.symm
    (unknotNormalReadout (ambientPosition unknotRepresentative 1)) = 0
  rw [unknotNormalReadout_position, map_zero]

@[simp] theorem incomingPlaneProjection_position_one :
    incomingPlaneProjection (ambientPosition unknotRepresentative 1) =
      ambientPosition unknotRepresentative 1 := by
  rw [incomingPlaneProjection_apply, incomingNormalCoordinate_position_one, map_zero, sub_zero]

theorem incomingNativeCover_position_normal (n : ℕ) (w : ℂ) :
    incomingNativeCover n (ambientPosition unknotRepresentative 1 + incomingNormalEmbedding w) =
      ambientPosition unknotRepresentative 1 + incomingNormalEmbedding (nativeComplexCover n w) := by
  rw [incomingNativeCover, map_add, incomingPlaneProjection_position_one,
    incomingPlaneProjection_embedding, add_zero, map_add,
    incomingNormalCoordinate_position_one, incomingNormalCoordinate_embedding, zero_add]

theorem incomingNormalEmbedding_circle (r : ℝ) (z : Circle) :
    incomingNormalEmbedding (r • (z : ℂ)) =
      normalDirections unknotRepresentative 1 (r • circleCoordinates z) := by
  change normalDirections unknotRepresentative 1
    (Complex.orthonormalBasisOneI.repr (r • (z : ℂ))) =
      normalDirections unknotRepresentative 1 (r • Complex.orthonormalBasisOneI.repr (z : ℂ))
  rw [map_smul]

/-- The radius is unchanged; the positive angular variable has degree +n. -/
theorem incomingNativeCover_actual_meridian_formula (n : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (z : Circle) :
    incomingNativeCover n (ambientTube unknotRepresentative (1, r • circleCoordinates z)) =
      ambientTube unknotRepresentative (1, r • circleCoordinates (z ^ n)) := by
  have hs : scale (r • circleCoordinates z) = scale (r • circleCoordinates (z ^ n)) := by
    simp only [scale, denominator, norm_smul, circleCoordinates_norm, mul_one]
  rw [ambientTube, incomingNativeCover_nonneg_smul n _ (scale_pos _).le,
    ← incomingNormalEmbedding_circle, incomingNativeCover_position_normal,
    nativeComplexCover_nonneg_smul n r hr, nativeComplexCover_circle,
    ambientTube, ← incomingNormalEmbedding_circle, Circle.coe_pow, hs]

theorem incomingNativeBoundaryMap_native_meridian (n : ℕ)
    (r : TubeRadial unknotRepresentative) (z : Circle) :
    incomingNativeBoundaryMap n (nativeActualMeridianCircle unknotRepresentative 1 r z) =
      nativeActualMeridianCircle unknotRepresentative 1 r (z ^ n) := by
  apply Subtype.ext
  apply Subtype.ext
  exact incomingNativeCover_actual_meridian_formula n r r.property.1.le z

/-- The existing frozen circle is retained, including its exact radius
and its exact original basepoint. -/
theorem incomingNativeBoundaryMap_frozen_meridian (n : ℕ) (z : Circle) :
    incomingNativeBoundaryMap n (nativeFrozenMeridianCircle unknotRepresentative z) =
      nativeFrozenMeridianCircle unknotRepresentative (z ^ n) := by
  apply Subtype.ext
  apply Subtype.ext
  exact incomingNativeCover_actual_meridian_formula n (tubeRadius unknotRepresentative)
    (tubeRadius_pos _).le z

theorem incomingNativeBoundaryMap_frozen_base (n : ℕ) :
    incomingNativeBoundaryMap n (boundaryComplementMap unknotRepresentative 1) =
      boundaryComplementMap unknotRepresentative 1 := by
  change incomingNativeBoundaryMap n (nativeFrozenMeridianCircle unknotRepresentative 1) =
    nativeFrozenMeridianCircle unknotRepresentative 1
  simpa only [one_pow] using incomingNativeBoundaryMap_frozen_meridian n 1

#print axioms incomingNativeBoundaryMap
#print axioms incomingNativeBoundaryMap_native_meridian
#print axioms incomingNativeBoundaryMap_frozen_meridian
#print axioms incomingNativeBoundaryMap_frozen_base

end KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001
end
