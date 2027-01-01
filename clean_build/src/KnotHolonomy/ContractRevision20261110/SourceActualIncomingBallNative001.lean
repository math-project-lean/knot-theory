import KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
import KnotHolonomy.ContractRevision20261110.SourceNativeLiftDeck
import KnotHolonomy.ContractRevision20261031.NativeActualMeridianFrozenTransport

/-!
The fixed incoming four-ball with its fixed planar divisor carries the
literal radius-preserving normal cover in the SAME original unknot frame
at longitude one. The axis is included. The cover, positive deck action,
radial collar and original positive meridian are read back exactly.

This is a geometric base construction, not an assumed flat-cap metric.
No full-axis smoothness of the branched projection itself is asserted.
The transition to the arbitrary original S.atlas and its metric is separate.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function Filter Topology Metric
open scoped Topology ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.ContractRevision20261031.NativeActualMeridianCircle
open KnotHolonomy.ContractRevision20261031.NativeActualMeridianFrozenTransport
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open SourceActualIncomingUnknotCollar001 SourceNativeComplexCover SourceNativeLiftDeck

/-- The original two-normal frame, with only its fixed (1,I) coordinates. -/
def incomingNormalEmbedding : ℂ →ₗᵢ[ℝ] V4 :=
  (normalDirections unknotRepresentative 1).comp
    Complex.orthonormalBasisOneI.repr.toLinearIsometry

def incomingNormalCoordinate : V4 →L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    unknotNormalReadout

@[simp] theorem incomingNormalCoordinate_embedding (w : ℂ) :
    incomingNormalCoordinate (incomingNormalEmbedding w) = w := by
  change Complex.orthonormalBasisOneI.repr.symm
    (unknotNormalReadout (normalDirections unknotRepresentative 1
      (Complex.orthonormalBasisOneI.repr w))) = w
  rw [unknotNormalReadout_normal, Complex.orthonormalBasisOneI.repr.symm_apply_apply]

theorem incomingNormalCoordinate_zero_iff (v : V4) :
    incomingNormalCoordinate v = 0 ↔ v 2 = 0 ∧ v 3 = 0 := by
  rw [← unknotNormalReadout_eq_zero_iff]
  constructor
  · intro h
    have he := congrArg Complex.orthonormalBasisOneI.repr h
    change Complex.orthonormalBasisOneI.repr
      (Complex.orthonormalBasisOneI.repr.symm (unknotNormalReadout v)) =
        Complex.orthonormalBasisOneI.repr 0 at he
    simpa only [LinearIsometryEquiv.apply_symm_apply, map_zero] using he
  · intro h
    change Complex.orthonormalBasisOneI.repr.symm (unknotNormalReadout v) = 0
    rw [h, map_zero]

theorem incomingNormalCoordinate_adjoint (w : ℂ) (v : V4) :
    inner ℝ (incomingNormalEmbedding w) v = inner ℝ w (incomingNormalCoordinate v) := by
  change inner ℝ ((normalDirections unknotRepresentative 1).toContinuousLinearMap
      (Complex.orthonormalBasisOneI.repr w)) v = _
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change inner ℝ (Complex.orthonormalBasisOneI.repr w) (unknotNormalReadout v) =
    inner ℝ w (Complex.orthonormalBasisOneI.repr.symm (unknotNormalReadout v))
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    Complex.orthonormalBasisOneI.repr.inner_map_map w
      (Complex.orthonormalBasisOneI.repr.symm (unknotNormalReadout v))

/-- Orthogonal projection onto the actual fixed incoming planar divisor. -/
def incomingPlaneProjection : V4 →L[ℝ] V4 :=
  ContinuousLinearMap.id ℝ V4 -
    incomingNormalEmbedding.toContinuousLinearMap.comp incomingNormalCoordinate

theorem incomingPlaneProjection_apply (v : V4) :
    incomingPlaneProjection v = v - incomingNormalEmbedding (incomingNormalCoordinate v) := rfl

@[simp] theorem incomingNormalCoordinate_plane (v : V4) :
    incomingNormalCoordinate (incomingPlaneProjection v) = 0 := by
  rw [incomingPlaneProjection_apply, map_sub, incomingNormalCoordinate_embedding, sub_self]

@[simp] theorem incomingPlaneProjection_embedding (w : ℂ) :
    incomingPlaneProjection (incomingNormalEmbedding w) = 0 := by
  rw [incomingPlaneProjection_apply, incomingNormalCoordinate_embedding, sub_self]

@[simp] theorem incomingPlaneProjection_idempotent (v : V4) :
    incomingPlaneProjection (incomingPlaneProjection v) = incomingPlaneProjection v := by
  rw [incomingPlaneProjection_apply, incomingNormalCoordinate_plane, map_zero, sub_zero]

theorem incomingPlane_normal_split (v : V4) :
    incomingPlaneProjection v + incomingNormalEmbedding (incomingNormalCoordinate v) = v := by
  rw [incomingPlaneProjection_apply, sub_add_cancel]

theorem incomingPlane_normal_orthogonal (v : V4) (w : ℂ) :
    inner ℝ (incomingPlaneProjection v) (incomingNormalEmbedding w) = 0 := by
  have hc : inner ℝ (incomingPlaneProjection v) (incomingNormalEmbedding w) =
      inner ℝ (incomingNormalEmbedding w) (incomingPlaneProjection v) := real_inner_comm _ _
  rw [hc, incomingNormalCoordinate_adjoint, incomingNormalCoordinate_plane, inner_zero_right]

theorem incomingPlane_normal_norm_sq (v : V4) (w : ℂ) :
    ‖incomingPlaneProjection v + incomingNormalEmbedding w‖ ^ 2 =
      ‖incomingPlaneProjection v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, incomingPlane_normal_orthogonal, incomingNormalEmbedding.norm_map]
  ring

def incomingNativeCover (n : ℕ) (v : V4) : V4 :=
  incomingPlaneProjection v +
    incomingNormalEmbedding (nativeComplexCover n (incomingNormalCoordinate v))

@[simp] theorem incomingNativeCover_normal (n : ℕ) (v : V4) :
    incomingNormalCoordinate (incomingNativeCover n v) =
      nativeComplexCover n (incomingNormalCoordinate v) := by
  rw [incomingNativeCover, map_add, incomingNormalCoordinate_plane,
    incomingNormalCoordinate_embedding, zero_add]

@[simp] theorem incomingNativeCover_plane (n : ℕ) (v : V4) :
    incomingPlaneProjection (incomingNativeCover n v) = incomingPlaneProjection v := by
  rw [incomingNativeCover, map_add, incomingPlaneProjection_idempotent,
    incomingPlaneProjection_embedding, add_zero]

theorem incomingNativeCover_norm (n : ℕ) (v : V4) : ‖incomingNativeCover n v‖ = ‖v‖ := by
  have hs : ‖incomingNativeCover n v‖ ^ 2 = ‖v‖ ^ 2 := by
    calc
      _ = ‖incomingPlaneProjection v‖ ^ 2 +
          ‖nativeComplexCover n (incomingNormalCoordinate v)‖ ^ 2 :=
        incomingPlane_normal_norm_sq v _
      _ = ‖incomingPlaneProjection v‖ ^ 2 + ‖incomingNormalCoordinate v‖ ^ 2 := by
        rw [nativeComplexCover_norm]
      _ = _ := by
        rw [← incomingPlane_normal_norm_sq, incomingPlane_normal_split]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem incomingNativeCover_axis_iff (n : ℕ) (v : V4) :
    incomingNormalCoordinate (incomingNativeCover n v) = 0 ↔ incomingNormalCoordinate v = 0 := by
  rw [incomingNativeCover_normal]
  constructor
  · intro h
    have hn := nativeComplexCover_norm n (incomingNormalCoordinate v)
    rw [h, norm_zero] at hn
    exact norm_eq_zero.mp hn.symm
  · intro h
    rw [h, nativeComplexCover_zero]

theorem incomingNativeCover_fixes_axis (n : ℕ) (v : V4)
    (hv : incomingNormalCoordinate v = 0) : incomingNativeCover n v = v := by
  rw [incomingNativeCover, hv, nativeComplexCover_zero, map_zero, add_zero,
    incomingPlaneProjection_apply, hv, map_zero, sub_zero]

theorem incomingNativeCover_surjective (n : ℕ) (hn : 0 < n) :
    Surjective (incomingNativeCover n) := by
  intro v
  obtain ⟨w, hw⟩ := nativeComplexCover_surjective n hn (incomingNormalCoordinate v)
  refine ⟨incomingPlaneProjection v + incomingNormalEmbedding w, ?_⟩
  rw [incomingNativeCover, map_add, incomingPlaneProjection_idempotent,
    incomingPlaneProjection_embedding, add_zero, map_add,
    incomingNormalCoordinate_plane, incomingNormalCoordinate_embedding, zero_add,
    hw, incomingPlane_normal_split]

theorem incomingNativeCover_continuous (n : ℕ) : Continuous (incomingNativeCover n) :=
  incomingPlaneProjection.continuous.add
    (incomingNormalEmbedding.continuous.comp
      ((nativeComplexCover_continuous n).comp incomingNormalCoordinate.continuous))

theorem incomingNativeCover_smoothAt (n : ℕ) {v : V4}
    (hv : incomingNormalCoordinate v ≠ 0) : ContDiffAt ℝ ∞ (incomingNativeCover n) v :=
  incomingPlaneProjection.contDiff.contDiffAt.add
    (incomingNormalEmbedding.toContinuousLinearMap.contDiff.contDiffAt.comp v
      ((nativeComplexCover_smoothAt n hv).comp v incomingNormalCoordinate.contDiff.contDiffAt))

theorem nativeComplexCover_nonneg_real (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    nativeComplexCover n (a : ℂ) = a := by
  by_cases hzero : a = 0
  · simp only [hzero, Complex.ofReal_zero, nativeComplexCover_zero]
  · have hc : (a : ℂ) ≠ 0 := by exact_mod_cast hzero
    simp [nativeComplexCover_formula, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ha, hc]

theorem nativeComplexCover_nonneg_smul (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (w : ℂ) :
    nativeComplexCover n (a • w) = a • nativeComplexCover n w := by
  rw [Complex.real_smul, nativeComplexCover_mul, nativeComplexCover_nonneg_real n a ha,
    Complex.real_smul]

theorem incomingNativeCover_nonneg_smul (n : ℕ) (a : ℝ) (ha : 0 ≤ a) (v : V4) :
    incomingNativeCover n (a • v) = a • incomingNativeCover n v := by
  rw [incomingNativeCover, map_smul, map_smul,
    nativeComplexCover_nonneg_smul n a ha, map_smul, ← smul_add]
  rfl

def incomingNativeSphereMap (n : ℕ) : C(UnitS3, UnitS3) where
  toFun p := ⟨incomingNativeCover n p.val, by
    simpa only [Metric.mem_sphere, dist_zero_right, incomingNativeCover_norm] using p.property⟩
  continuous_toFun := ((incomingNativeCover_continuous n).comp continuous_subtype_val).subtype_mk _

def incomingNativeBallMap (n : ℕ) : C(incomingCapBall, incomingCapBall) where
  toFun p := ⟨incomingNativeCover n p.val, by
    change dist (incomingNativeCover n p.val) 0 < 1
    rw [dist_zero_right, incomingNativeCover_norm]
    have hp : dist p.val 0 < 1 := p.property
    rwa [dist_zero_right] at hp⟩
  continuous_toFun := ((incomingNativeCover_continuous n).comp continuous_subtype_val).subtype_mk _

theorem incomingNativeSphereMap_surjective (n : ℕ) (hn : 0 < n) :
    Surjective (incomingNativeSphereMap n) := by
  intro p
  obtain ⟨v, hv⟩ := incomingNativeCover_surjective n hn p.val
  have hm : v ∈ sphere (0 : V4) 1 := by
    rw [mem_sphere_zero_iff_norm, ← incomingNativeCover_norm n v, hv]
    exact mem_sphere_zero_iff_norm.mp p.property
  exact ⟨⟨v, hm⟩, Subtype.ext hv⟩

theorem incomingNativeBallMap_surjective (n : ℕ) (hn : 0 < n) :
    Surjective (incomingNativeBallMap n) := by
  intro p
  obtain ⟨v, hv⟩ := incomingNativeCover_surjective n hn p.val
  have hm : v ∈ incomingCapBall := by
    change dist v 0 < 1
    rw [dist_zero_right, ← incomingNativeCover_norm n v, hv]
    have hp : dist p.val 0 < 1 := p.property
    rwa [dist_zero_right] at hp
  exact ⟨⟨v, hm⟩, Subtype.ext hv⟩

theorem incomingNativeBallMap_divisor_iff (n : ℕ) (p : incomingCapBall) :
    incomingNativeBallMap n p ∈ incomingCapDivisor ↔ p ∈ incomingCapDivisor := by
  change (incomingNativeCover n p.val) 2 = 0 ∧ (incomingNativeCover n p.val) 3 = 0 ↔
    p.val 2 = 0 ∧ p.val 3 = 0
  rw [← incomingNormalCoordinate_zero_iff, ← incomingNormalCoordinate_zero_iff,
    incomingNativeCover_axis_iff]

/-- The same literal positive radial collar commutes with the normal cover. -/
theorem incomingNativeCover_radial_collar (n : ℕ) (b : ℝ) (hb : 0 < b)
    (p : UnitS3 × incomingTimeOpen b) :
    incomingNativeBallMap n (incomingCapPoint b hb p) =
      incomingCapPoint b hb (incomingNativeSphereMap n p.1, p.2) := by
  apply Subtype.ext
  change incomingNativeCover n (incomingCapPoint b hb p).val = _
  rw [incomingCapPoint_value, incomingNativeCover_nonneg_smul]
  · exact (incomingCapPoint_value b hb (incomingNativeSphereMap n p.1, p.2)).symm
  · exact (lt_trans (by norm_num) (incomingRadiusClock b hb p.2).property.1).le

def incomingNormalRotation (c : Circle) (v : V4) : V4 :=
  incomingPlaneProjection v + incomingNormalEmbedding ((c : ℂ) * incomingNormalCoordinate v)

theorem incomingNormalRotation_normal (c : Circle) (v : V4) :
    incomingNormalCoordinate (incomingNormalRotation c v) = (c : ℂ) * incomingNormalCoordinate v := by
  rw [incomingNormalRotation, map_add, incomingNormalCoordinate_plane,
    incomingNormalCoordinate_embedding, zero_add]

theorem incomingNormalRotation_plane (c : Circle) (v : V4) :
    incomingPlaneProjection (incomingNormalRotation c v) = incomingPlaneProjection v := by
  rw [incomingNormalRotation, map_add, incomingPlaneProjection_idempotent,
    incomingPlaneProjection_embedding, add_zero]

/-- The ORIGINAL positive deck circle acts on the whole fixed normal disk,
including its center, and leaves the actual branched projection unchanged. -/
theorem incomingNativeCover_original_deck (n : ℕ) (hn : 0 < n) (k : ℤ) (v : V4) :
    incomingNativeCover n (incomingNormalRotation (deckCircle n k) v) = incomingNativeCover n v := by
  rw [incomingNativeCover, incomingNormalRotation_plane, incomingNormalRotation_normal,
    nativeComplexCover_mul, nativeComplexCover_originalDeckCircle n hn k, one_mul]
  rfl

theorem incomingNormalRotation_fixes_axis (c : Circle) (v : V4)
    (hv : incomingNormalCoordinate v = 0) : incomingNormalRotation c v = v := by
  rw [incomingNormalRotation, hv, mul_zero, map_zero, add_zero,
    incomingPlaneProjection_apply, hv, map_zero, sub_zero]

#print axioms incomingNativeCover_norm
#print axioms incomingNativeCover_axis_iff
#print axioms incomingNativeCover_radial_collar
#print axioms incomingNativeCover_original_deck

end KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
end
