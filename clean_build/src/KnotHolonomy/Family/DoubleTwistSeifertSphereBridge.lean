import KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
import KnotHolonomy.Geometry.PositiveSurfaceSphereBridge

/-!
# SAME actual positive Seifert carrier in the original sphere and ball

The full frozen PB177 producer supplies the unchanged carrier, actual native
atlas, original boundary, unit normal and genuine whole-sphere motion. The
literal frozen radial generator is called on the same original sphere embedding.
No geometric output is supplied as an input and no longitude identification is asserted.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
universe u
namespace KnotHolonomy.Family.DoubleTwistSeifertSphereBridge
open KnotHolonomy.Geometry KnotHolonomy.Unknotting
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open DoubleTwistSeifertPositiveBandSurface

variable (m : ℕ) (hm : 0 < m)
local instance : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
local instance : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm
local instance : CompactSpace (PositiveCarrier m hm) := positiveCarrier_compactSpace m hm
local instance : Nonempty (PositiveCarrier m hm) :=
  ⟨positiveBoundaryCircle m hm (Classical.choice (inferInstance : Nonempty Circle))⟩

/-- The original whole-carrier embedding supplied by the SAME full producer. -/
def originalEmbedding : SeifertRadialPushIn.SphereEmbedding (PositiveCarrier m hm) :=
  originalSphereSurfaceEmbedding m hm 0

/-- The SAME original native circle parametrization, with its proved native smoothness. -/
def boundaryParam : C^∞⟮𝓡 1, Circle; 𝓡∂ 2, PositiveCarrier m hm⟯ :=
  ⟨positiveBoundaryCircle m hm, positiveBoundaryCircle_contMDiff m hm⟩

/-- The actual generated orientation of the SAME native surface. -/
def nativePositiveAtlas : OrientedAtlas (PositiveCarrier m hm) := positiveCoorientedAtlas m hm

@[simp] theorem boundaryParam_apply (z : Circle) : boundaryParam m hm z = positiveBoundaryCircle m hm z := rfl

theorem boundaryParam_whole_range :
    range (boundaryParam m hm : Circle → PositiveCarrier m hm) =
      (𝓡∂ 2).boundary (PositiveCarrier m hm) := positiveBoundaryCircle_range m hm

/-- The final inverse is genuine on all of S3, including every original point at northPole. -/
theorem originalEmbedding_same_pullback (p : PositiveCarrier m hm) :
    originalEmbedding m hm p = (originalSphereMotion m hm).final.symm
      (OrientedSphereChart.embedding (p : Space)) :=
  originalSphereSurfaceEmbedding_initial_apply m hm p

theorem originalEmbedding_original_boundary (z : Circle) :
    originalEmbedding m hm (boundaryParam m hm z) = OrientedDoubleTwistEmbedding.actualRepresentative m z :=
  originalSphereSurfaceEmbedding_initial_boundary m hm z

theorem originalEmbedding_whole_original_boundary :
    (originalEmbedding m hm : PositiveCarrier m hm → KnotType.S3) ''
        (𝓡∂ 2).boundary (PositiveCarrier m hm) =
      range (OrientedDoubleTwistEmbedding.actualRepresentative m) :=
  originalSphereSurfaceEmbedding_initial_whole_boundary m hm

theorem nativePositiveAtlas_covers (p : PositiveCarrier m hm) :
    ∃ e ∈ (nativePositiveAtlas m hm).charts, p ∈ e.source := positiveCoorientedAtlas_covers m hm p

theorem nativePositiveAtlas_smooth (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (he : e ∈ (nativePositiveAtlas m hm).charts) :
    e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ (PositiveCarrier m hm) := (nativePositiveAtlas m hm).smooth he

theorem nativePositiveAtlas_positive_overlap
    (e e' : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (he : e ∈ (nativePositiveAtlas m hm).charts) (he' : e' ∈ (nativePositiveAtlas m hm).charts)
    (y : SurfaceLocalGeometry.Plane) (hy : y ∈ ((𝓡∂ 2).extendCoordChange e e').source) :
    0 < LinearMap.det (transitionDerivative e e' y).toLinearMap :=
  (nativePositiveAtlas m hm).positive e he e' he' y hy

theorem actual_normal_continuous_unit_orthogonal :
    Continuous (positiveUnitNormal m hm) ∧
    (∀ p : PositiveCarrier m hm, dotProduct (positiveUnitNormal m hm p) (positiveUnitNormal m hm p) = 1) ∧
    (∀ p : PositiveCarrier m hm, ∀ v : TangentSpace (𝓡∂ 2) p,
      dotProduct (positiveUnitNormal m hm p) (mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm → Space) p v) = 0) :=
  ⟨positiveUnitNormal_continuous m hm, positiveUnitNormal_dotProduct_unit m hm,
    positiveUnitNormal_native_dotProduct_orthogonal m hm⟩

private theorem rawInclusion_mvfderiv_injective (p : PositiveCarrier m hm) :
    Injective (mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm → Space) p) := by
  intro v w h
  apply (positiveRawStrongEmbedding m hm).isImmersion.mfderiv_injective (by simp) p
  exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : Space)).injective h

/-- The SAME original angular source vector is negative in EVERY generated positive chart. -/
theorem nativePositiveAtlas_original_angular_negative
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (he : e ∈ (nativePositiveAtlas m hm).charts) (z : Circle)
    (hz : boundaryParam m hm z ∈ e.source) :
    (mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) (boundaryParam m hm z)
      (positiveBoundaryAngularNative m hm z)) 1 < 0 := by
  obtain ⟨v, hv, hNeg⟩ := positiveCoorientedAtlas_originalAngular_negative m hm e z he hz
  have hEq : v = positiveBoundaryAngularNative m hm z :=
    rawInclusion_mvfderiv_injective m hm _ (hv.trans (positiveBoundaryAngularNative_image m hm z).symm)
  simpa only [boundaryParam_apply, hEq] using hNeg

/-- Literal SAME frozen radial construction; its only inputs are m/hm and a positive requested cap. -/
def radialPush (cap : ℝ) (hcap : 0 < cap) : SeifertRadialPushIn.PushIn (originalEmbedding m hm) cap :=
  SeifertRadialPushIn.radialPushIn (originalEmbedding m hm) cap hcap

@[simp] theorem radialPush_same_generator (cap : ℝ) (hcap : 0 < cap) :
    radialPush m hm cap hcap = SeifertRadialPushIn.radialPushIn (originalEmbedding m hm) cap hcap := rfl

theorem radialPush_original_boundary (cap : ℝ) (hcap : 0 < cap) :
    (∀ z : Circle, (radialPush m hm cap hcap).map (boundaryParam m hm z) =
      KnotHolonomy.Dots.SharedGeometry.ambientKnot (OrientedDoubleTwistEmbedding.actualRepresentative m) z) ∧
    ((radialPush m hm cap hcap).map : PositiveCarrier m hm → SeifertRadialPushIn.E4) ''
        (𝓡∂ 2).boundary (PositiveCarrier m hm) =
      range (KnotHolonomy.Dots.SharedGeometry.ambientKnot (OrientedDoubleTwistEmbedding.actualRepresentative m)) :=
  (radialPush m hm cap hcap).preserves_knot_boundary
    (OrientedDoubleTwistEmbedding.actualRepresentative m) (boundaryParam m hm)
    (boundaryParam_whole_range m hm) (originalEmbedding_original_boundary m hm)

theorem radialPush_delta_and_scale (cap : ℝ) (hcap : 0 < cap) :
    0 < (radialPush m hm cap hcap).delta ∧ (radialPush m hm cap hcap).delta < cap ∧
    ∀ p : PositiveCarrier m hm,
      1 / 2 < SeifertRadialPushIn.scale (originalEmbedding m hm) (radialPush m hm cap hcap).delta p ∧
      SeifertRadialPushIn.scale (originalEmbedding m hm) (radialPush m hm cap hcap).delta p ≤ 1 :=
  ⟨(radialPush m hm cap hcap).delta_pos, (radialPush m hm cap hcap).delta_lt,
    (radialPush m hm cap hcap).scale_bounds⟩

theorem radialPush_whole_formula (cap : ℝ) (hcap : 0 < cap) (p : PositiveCarrier m hm) :
    (radialPush m hm cap hcap).map p = SeifertRadialPushIn.scaledMap (originalEmbedding m hm)
      (radialPush m hm cap hcap).delta p := (radialPush m hm cap hcap).formula p

theorem radialPush_whole_derivative (cap : ℝ) (hcap : 0 < cap)
    (p : PositiveCarrier m hm) (v : TangentSpace (𝓡∂ 2) p) :
    mvfderiv (𝓡∂ 2) (radialPush m hm cap hcap).map p v =
      SeifertRadialPushIn.scale (originalEmbedding m hm) (radialPush m hm cap hcap).delta p •
        mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.ambient (originalEmbedding m hm)) p v -
      ((radialPush m hm cap hcap).delta * mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.tau (originalEmbedding m hm)) p v) •
        SeifertRadialPushIn.ambient (originalEmbedding m hm) p :=
  (radialPush m hm cap hcap).derivative p v

theorem radialPush_whole_rank_two (cap : ℝ) (hcap : 0 < cap) (p : PositiveCarrier m hm) :
    Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, SeifertRadialPushIn.E4) (radialPush m hm cap hcap).map p) ∧
    Module.finrank ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ, SeifertRadialPushIn.E4) (radialPush m hm cap hcap).map p).range = 2 :=
  ⟨(radialPush m hm cap hcap).mfderiv_injective p, (radialPush m hm cap hcap).rank_two p⟩

theorem radialPush_closed_ball_embedding (cap : ℝ) (hcap : 0 < cap) :
    Topology.IsClosedEmbedding (radialPush m hm cap hcap).ballMap :=
  (radialPush m hm cap hcap).ballMap_isClosedEmbedding

theorem radialPush_whole_boundary_interior (cap : ℝ) (hcap : 0 < cap) (p : PositiveCarrier m hm) :
    ‖(radialPush m hm cap hcap).map p‖ ≤ 1 ∧
    (‖(radialPush m hm cap hcap).map p‖ = 1 ↔ (𝓡∂ 2).IsBoundaryPoint p) ∧
    (‖(radialPush m hm cap hcap).map p‖ < 1 ↔ (𝓡∂ 2).IsInteriorPoint p) :=
  ⟨(radialPush m hm cap hcap).norm_le_one p, (radialPush m hm cap hcap).norm_eq_one_iff p,
    (radialPush m hm cap hcap).norm_lt_one_iff p⟩

theorem radialPush_has_strict_interior (cap : ℝ) (hcap : 0 < cap) :
    ∃ p : PositiveCarrier m hm, ‖(radialPush m hm cap hcap).map p‖ < 1 := by
  obtain ⟨p, hp⟩ := PositiveSurfaceSphereBridge.exists_intrinsic_interior (S := PositiveCarrier m hm)
  exact ⟨p, ((radialPush m hm cap hcap).norm_lt_one_iff p).mpr hp⟩

theorem radialPush_whole_neat_boundary (cap : ℝ) (hcap : 0 < cap) (p : PositiveCarrier m hm)
    (hp : (𝓡∂ 2).IsBoundaryPoint p) :
    ⟪(radialPush m hm cap hcap).map p,
      mvfderiv (𝓡∂ 2) (radialPush m hm cap hcap).map p (chartTangent p normalVector)⟫_ℝ < 0 ∧
    ((mfderiv (𝓡∂ 2) 𝓘(ℝ, SeifertRadialPushIn.E4) (radialPush m hm cap hcap).map p).range ⊔
      (ℝ ∙ (radialPush m hm cap hcap).map p)ᗮ = ⊤) :=
  ⟨(radialPush m hm cap hcap).inward p hp, (radialPush m hm cap hcap).boundary_transverse p hp⟩

theorem radialPush_whole_definer_derivative (cap : ℝ) (hcap : 0 < cap)
    (p : PositiveCarrier m hm) (v : TangentSpace (𝓡∂ 2) p) :
    mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.ballDefiner ∘ (radialPush m hm cap hcap).map) p v =
      2 * (radialPush m hm cap hcap).delta *
        SeifertRadialPushIn.scale (originalEmbedding m hm) (radialPush m hm cap hcap).delta p *
        mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.tau (originalEmbedding m hm)) p v :=
  (radialPush m hm cap hcap).definer_derivative p v

theorem radialPush_whole_boundary_tangent_kernel (cap : ℝ) (hcap : 0 < cap)
    (p : PositiveCarrier m hm) (hp : (𝓡∂ 2).IsBoundaryPoint p) (v : TangentSpace (𝓡∂ 2) p) :
    ⟪(radialPush m hm cap hcap).map p, mvfderiv (𝓡∂ 2) (radialPush m hm cap hcap).map p v⟫_ℝ = 0 ↔
      normalCoordinate (tangentSpaceCastModel (𝓡∂ 2) p v) = 0 :=
  (radialPush m hm cap hcap).boundary_tangent_kernel p hp v

/-- Each SAME clock point is intrinsically on the whole native boundary. -/
theorem boundaryParam_isBoundary (z : Circle) : (𝓡∂ 2).IsBoundaryPoint (boundaryParam m hm z) := by
  change boundaryParam m hm z ∈ (𝓡∂ 2).boundary (PositiveCarrier m hm)
  rw [← boundaryParam_whole_range m hm]
  exact mem_range_self z

/-- The actual angular lift, not an assumed tangent, has preferred normal coordinate zero. -/
theorem actualAngular_preferred_normal_zero (z : Circle) :
    (tangentSpaceCastModel (𝓡∂ 2) (boundaryParam m hm z) (positiveBoundaryAngularNative m hm z)) 0 = 0 := by
  let p := positiveBoundaryCircle m hm z
  let a := positiveSelectedIndex m hm p
  have ha : z ∈ positiveBoundaryAtlasOpen m hm a := positiveSelectedIndex_mem_worldOpen m hm p
  change (tangentSpaceCastModel (𝓡∂ 2) p (positiveBoundaryAngularNative m hm z)) 0 = 0
  have hcoord := congrArg (fun L => (L (positiveBoundaryAngularNative m hm z)) 0)
    (preferredChart_mvfderiv p)
  apply hcoord.symm.trans
  change (mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2)) p
    (positiveBoundaryAngularNative m hm z)) 0 = 0
  rw [positiveNativeChart_extended_mvfderiv m hm a p ha]
  change ((fderiv ℝ (positiveRawForward m hm a) (finalBoundary m hm z))
    (mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm → Space) p
      (positiveBoundaryAngularNative m hm z))) 0 = 0
  rw [positiveBoundaryAngularNative_image]
  exact boundaryAngularTangent_every_normal_zero m hm a z ha

/-- Genuine inwardness of the actual V is preserved in EVERY generated positive chart. -/
theorem nativePositiveAtlas_original_inward_positive
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (he : e ∈ (nativePositiveAtlas m hm).charts) (z : Circle)
    (hz : boundaryParam m hm z ∈ e.source) :
    0 < (mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) (boundaryParam m hm z)
      (positivePriorityInwardNative m hm z)) 0 := by
  let p := boundaryParam m hm z
  obtain ⟨ha, ht, _⟩ := transition_at_boundary_point (chartAt NativeHalfSpace p) e
    (IsManifold.chart_mem_maximalAtlas p) ((nativePositiveAtlas m hm).smooth he)
    (mem_chart_source NativeHalfSpace p) hz (boundaryParam_isBoundary m hm z)
  rw [PositiveSurfaceSphereBridge.maximalChart_mvfderiv e ((nativePositiveAtlas m hm).smooth he) p hz,
    ContinuousLinearMap.comp_apply, linearMap_normal_coordinates]
  change 0 < (tangentSpaceCastModel (𝓡∂ 2) p (positivePriorityInwardNative m hm z)) 0 *
    transitionDerivative (chartAt NativeHalfSpace p) e ((chartAt NativeHalfSpace p).extend (𝓡∂ 2) p) normalVector 0 +
    (tangentSpaceCastModel (𝓡∂ 2) p (positivePriorityInwardNative m hm z)) 1 *
    transitionDerivative (chartAt NativeHalfSpace p) e ((chartAt NativeHalfSpace p).extend (𝓡∂ 2) p) tangentVector 0
  rw [ht, mul_zero, add_zero]
  exact mul_pos (positivePriorityInwardNative_preferred_normal_pos m hm z) ha

/-- SAME radial derivative preserves the actual original angular tangent at every circle point. -/
theorem radialPush_actual_angular (cap : ℝ) (hcap : 0 < cap) (z : Circle) :
    mvfderiv (𝓡∂ 2) (radialPush m hm cap hcap).map (boundaryParam m hm z)
      (positiveBoundaryAngularNative m hm z) = originalSphereAmbientTangent m hm (0,z) := by
  have hb := boundaryParam_isBoundary m hm z
  have hscale : SeifertRadialPushIn.scale (originalEmbedding m hm) (radialPush m hm cap hcap).delta
      (boundaryParam m hm z) = 1 := by
    change 1 - (radialPush m hm cap hcap).delta *
      SeifertRadialPushIn.tau (originalEmbedding m hm) (boundaryParam m hm z) = 1
    rw [(SeifertRadialPushIn.tau_zero_iff (originalEmbedding m hm) _).mpr hb, mul_zero, sub_zero]
  have htau : mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.tau (originalEmbedding m hm))
      (boundaryParam m hm z) (positiveBoundaryAngularNative m hm z) = 0 := by
    rw [SeifertRadialPushIn.tau_boundary_covector (originalEmbedding m hm) _ hb]
    change mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.tau (originalEmbedding m hm))
      (boundaryParam m hm z) (chartTangent (boundaryParam m hm z) normalVector) *
      (tangentSpaceCastModel (𝓡∂ 2) (boundaryParam m hm z) (positiveBoundaryAngularNative m hm z)) 0 = 0
    rw [actualAngular_preferred_normal_zero m hm z, mul_zero]
  rw [(radialPush m hm cap hcap).derivative, hscale, htau]
  simp only [one_smul, mul_zero, zero_smul, sub_zero]
  exact originalSphereSurfaceAmbient_tangent_image m hm 0 z

/-- The actual intrinsic V pushes strictly inward, computed from its preferred normal sign. -/
theorem radialPush_actual_inward (cap : ℝ) (hcap : 0 < cap) (z : Circle) :
    ⟪(radialPush m hm cap hcap).map (boundaryParam m hm z),
      mvfderiv (𝓡∂ 2) (radialPush m hm cap hcap).map (boundaryParam m hm z)
        (positivePriorityInwardNative m hm z)⟫_ℝ < 0 := by
  have hb := boundaryParam_isBoundary m hm z
  have hfun : ((radialPush m hm cap hcap).map : PositiveCarrier m hm → SeifertRadialPushIn.E4) =
      SeifertRadialPushIn.scaledMap (originalEmbedding m hm) (radialPush m hm cap hcap).delta :=
    funext (radialPush m hm cap hcap).formula
  rw [(radialPush m hm cap hcap).boundary_value _ hb]
  rw [hfun, SeifertRadialPushIn.scaledMap_radial_component,
    SeifertRadialPushIn.tau_boundary_covector (originalEmbedding m hm) _ hb]
  have hκ := (SeifertRadialPushIn.tau_boundary_differential (originalEmbedding m hm) _ hb).1
  have hv := positivePriorityInwardNative_preferred_normal_pos m hm z
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (radialPush m hm cap hcap).delta_pos) (mul_pos hκ hv)

/-- Complete actual native NVT and physical coorientation of the SAME original motion.
The initial fields are genuine inverse-motion pullbacks; no preferred longitude is equated to them. -/
def AllTimeNativeGeometry : Prop :=
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 3).tangent) ∞ (originalNativeUnitNormal m hm) ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 3).tangent) ∞ (originalNativeInward m hm) ∧
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 3).tangent) ∞ (originalNativeTangent m hm) ∧
    (∀ q : unitInterval × Circle,
      (originalNativeUnitNormal m hm q).proj = originalSphereCurve m hm q ∧
      (originalNativeInward m hm q).proj = originalSphereCurve m hm q ∧
      (originalNativeTangent m hm q).proj = originalSphereCurve m hm q ∧
      ⟪originalSphereAmbientUnitNormal m hm q, originalSphereAmbientUnitNormal m hm q⟫_ℝ = 1 ∧
      ⟪originalSphereAmbientUnitNormal m hm q, originalSphereAmbientInward m hm q⟫_ℝ = 0 ∧
      ⟪originalSphereAmbientUnitNormal m hm q, originalSphereAmbientTangent m hm q⟫_ℝ = 0 ∧
      0 < (originalUnitOutwardFirstFrame m hm q).det) ∧
    (∀ (t : unitInterval) (z : Circle), originalNativeTangent m hm (t,z) =
      tangentMap 𝓘(ℝ,ℝ) (𝓡 3) (fun r : ℝ => originalSphereCurve m hm (t,z * Circle.exp r))
        ⟨0,(NormedSpace.fromTangentSpace (0 : ℝ)).symm 1⟩) ∧
    (∀ z : Circle,
      originalNativeUnitNormal m hm (1,z) = preparedSphereNativeNormal m hm (1,z) ∧
      originalNativeInward m hm (1,z) = preparedSphereNativeInward m hm (1,z) ∧
      originalNativeTangent m hm (1,z) = preparedSphereNativeTangent m hm (1,z) ∧
      originalUnitOutwardFirstFrame m hm (1,z) = preparedSphereOutwardFirstFrame m hm (1,z))

theorem allTimeNativeGeometry : AllTimeNativeGeometry m hm := by
  have hs := originalNativePreNVT_contMDiff m hm
  refine ⟨originalNativeUnitNormal_contMDiff m hm, hs.2.1, hs.2.2, ?_,
    originalNativeTangent_actualAngular m hm, ?_⟩
  · intro q
    have hp := originalNativePreNVT_proj m hm q
    have ho := originalNativeUnitNormal_orthogonal m hm q
    exact ⟨originalNativeUnitNormal_proj m hm q, hp.2.1, hp.2.2,
      originalNativeUnitNormal_unit m hm q, ho.1, ho.2, originalUnitOutwardFirstFrame_pos m hm q⟩
  · intro z
    have hf := originalNativeNVT_final m hm z
    exact ⟨hf.1, hf.2.1, hf.2.2, originalUnitOutwardFirstFrame_final m hm z⟩

/-- Actual full closed core ranges include both endpoints, with the original angular clock. -/
def ClosedCoreNativeReturn : Prop := ∀ (p i : Fin 2) (s : ℝ),
    s ∈ Icc (DoubleTwistSeifertCarrierEndTrimming.firstClock m hm) (DoubleTwistSeifertCarrierEndTrimming.lastClock m hm) →
    originalNativeUnitNormal m hm (1,closedHighCoreCircleSource m p i s) =
      actualSphereNativeTangentLift (DoubleTwistSeifertBandLocalGeometry.constantRibbon m hm p (DoubleTwistSeifertPositiveBandPreparation.heightLevel m hm) (DoubleTwistSeifertBandLocalGeometry.ribbonEdge i s))
        (actualSphereNormalScale (DoubleTwistSeifertBandLocalGeometry.constantRibbon m hm p (DoubleTwistSeifertPositiveBandPreparation.heightLevel m hm) (DoubleTwistSeifertBandLocalGeometry.ribbonEdge i s)) •
          closedHighCoreNormal m hm p (DoubleTwistSeifertBandLocalGeometry.ribbonEdge i s)) ∧
    originalNativeInward m hm (1,closedHighCoreCircleSource m p i s) =
      actualSphereNativeTangentLift (DoubleTwistSeifertBandLocalGeometry.constantRibbon m hm p (DoubleTwistSeifertPositiveBandPreparation.heightLevel m hm) (DoubleTwistSeifertBandLocalGeometry.ribbonEdge i s))
        ((-SmoothTwistBox.strandSign i) • (fderiv ℝ (DoubleTwistSeifertBandLocalGeometry.constantRibbon m hm p (DoubleTwistSeifertPositiveBandPreparation.heightLevel m hm)) (DoubleTwistSeifertBandLocalGeometry.ribbonEdge i s))
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ∧
    originalNativeTangent m hm (1,closedHighCoreCircleSource m p i s) =
      actualSphereNativeTangentLift (DoubleTwistSeifertBandLocalGeometry.constantRibbon m hm p (DoubleTwistSeifertPositiveBandPreparation.heightLevel m hm) (DoubleTwistSeifertBandLocalGeometry.ribbonEdge i s))
        (closedHighCoreAngularTangent m hm p i s)

theorem closedCoreNativeReturn : ClosedCoreNativeReturn m hm :=
  originalNativeNVT_final_closedHighCore m hm

/-- The SAME whole transported carrier, with genuine product model and actual tangent plane. -/
def WholeTransportedCarrierGeometry : Prop :=
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡 3) ∞
      (fun q : unitInterval × PositiveCarrier m hm => originalSphereSurfaceEmbedding m hm q.1 q.2) ∧
    (∀ p : PositiveCarrier m hm, originalSphereSurfaceEmbedding m hm 1 p = finalSphereSurfaceEmbedding m hm p) ∧
    (∀ (t : unitInterval) (z : Circle),
      originalSphereSurfaceEmbedding m hm t (boundaryParam m hm z) = originalSphereCurve m hm (t,z)) ∧
    (∀ t : unitInterval, (originalSphereSurfaceEmbedding m hm t : PositiveCarrier m hm → KnotType.S3) ''
      (𝓡∂ 2).boundary (PositiveCarrier m hm) = range (fun z => originalSphereCurve m hm (t,z))) ∧
    (∀ (t : unitInterval) (z : Circle),
      LinearMap.range (mvfderiv (𝓡∂ 2) (originalSphereSurfaceAmbient m hm t)
        (boundaryParam m hm z)).toLinearMap =
        Submodule.span ℝ {originalSphereAmbientInward m hm (t,z), originalSphereAmbientTangent m hm (t,z)}) ∧
    (∀ (t : unitInterval) (z : Circle) (v : TangentSpace (𝓡∂ 2) (boundaryParam m hm z)),
      ⟪originalSphereAmbientUnitNormal m hm (t,z),
        mvfderiv (𝓡∂ 2) (originalSphereSurfaceAmbient m hm t) (boundaryParam m hm z) v⟫_ℝ = 0) ∧
    (∀ (t : unitInterval) (a : PositiveAtlasIndex m hm) (z : Circle),
      z ∈ positiveBoundaryAtlasOpen m hm a →
      0 < (mvfderiv (𝓡∂ 2) ((positiveNativeChart m hm a).extend (𝓡∂ 2))
        (boundaryParam m hm z) (positivePriorityInwardNative m hm z)) 0 ∧
      mvfderiv (𝓡∂ 2) (originalSphereSurfaceAmbient m hm t) (boundaryParam m hm z)
        (positivePriorityInwardNative m hm z) = originalSphereAmbientInward m hm (t,z) ∧
      0 < (originalUnitOutwardFirstFrame m hm (t,z)).det)

theorem wholeTransportedCarrierGeometry : WholeTransportedCarrierGeometry m hm :=
  ⟨originalSphereSurfaceEmbedding_joint_contMDiff m hm,
    originalSphereSurfaceEmbedding_final_apply m hm, originalSphereSurfaceEmbedding_boundary m hm,
    originalSphereSurfaceEmbedding_whole_boundary m hm, originalSphereSurfaceAmbient_tangentPlane m hm,
    originalSphereSurfaceAmbient_normal_orthogonal m hm, originalSphereSurfaceBoundary_coorientedInward m hm⟩

/-- A complete fixed actual-family output package. Every field is a proved output;
its construction below accepts only the family parameter and positive scalar cap. -/
structure FullActualOutputs (cap : ℝ) (hcap : 0 < cap) : Prop where
  boundary_range : range (boundaryParam m hm : Circle → PositiveCarrier m hm) = (𝓡∂ 2).boundary (PositiveCarrier m hm)
  original_pullback : ∀ p : PositiveCarrier m hm, originalEmbedding m hm p =
    (originalSphereMotion m hm).final.symm (OrientedSphereChart.embedding (p : Space))
  original_boundary : ∀ z : Circle, originalEmbedding m hm (boundaryParam m hm z) =
    OrientedDoubleTwistEmbedding.actualRepresentative m z
  original_whole_boundary : (originalEmbedding m hm : PositiveCarrier m hm → KnotType.S3) ''
    (𝓡∂ 2).boundary (PositiveCarrier m hm) = range (OrientedDoubleTwistEmbedding.actualRepresentative m)
  atlas_covers : ∀ p : PositiveCarrier m hm, ∃ e ∈ (nativePositiveAtlas m hm).charts, p ∈ e.source
  atlas_smooth : ∀ e ∈ (nativePositiveAtlas m hm).charts,
    e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ (PositiveCarrier m hm)
  atlas_positive_overlap : ∀ e ∈ (nativePositiveAtlas m hm).charts, ∀ e' ∈ (nativePositiveAtlas m hm).charts,
    ∀ y ∈ ((𝓡∂ 2).extendCoordChange e e').source, 0 < LinearMap.det (transitionDerivative e e' y).toLinearMap
  actual_angular_normal_zero : ∀ z : Circle,
    (tangentSpaceCastModel (𝓡∂ 2) (boundaryParam m hm z) (positiveBoundaryAngularNative m hm z)) 0 = 0
  atlas_original_angular_negative : ∀ e ∈ (nativePositiveAtlas m hm).charts, ∀ z : Circle,
    boundaryParam m hm z ∈ e.source → (mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2))
      (boundaryParam m hm z) (positiveBoundaryAngularNative m hm z)) 1 < 0
  atlas_original_inward_positive : ∀ e ∈ (nativePositiveAtlas m hm).charts, ∀ z : Circle,
    boundaryParam m hm z ∈ e.source → 0 < (mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2))
      (boundaryParam m hm z) (positivePriorityInwardNative m hm z)) 0
  raw_normal : Continuous (positiveUnitNormal m hm) ∧
    (∀ p : PositiveCarrier m hm, dotProduct (positiveUnitNormal m hm p) (positiveUnitNormal m hm p) = 1) ∧
    (∀ p : PositiveCarrier m hm, ∀ v : TangentSpace (𝓡∂ 2) p,
      dotProduct (positiveUnitNormal m hm p) (mvfderiv (𝓡∂ 2) (Subtype.val : PositiveCarrier m hm → Space) p v) = 0)
  native_motion : AllTimeNativeGeometry m hm
  full_closed_core_return : ClosedCoreNativeReturn m hm
  whole_transported_carrier : WholeTransportedCarrierGeometry m hm
  same_radial_generator : radialPush m hm cap hcap = SeifertRadialPushIn.radialPushIn (originalEmbedding m hm) cap hcap
  delta_and_scale : 0 < (radialPush m hm cap hcap).delta ∧ (radialPush m hm cap hcap).delta < cap ∧
    ∀ p : PositiveCarrier m hm, 1 / 2 < SeifertRadialPushIn.scale (originalEmbedding m hm) (radialPush m hm cap hcap).delta p ∧
      SeifertRadialPushIn.scale (originalEmbedding m hm) (radialPush m hm cap hcap).delta p ≤ 1
  whole_formula : ∀ p : PositiveCarrier m hm, (radialPush m hm cap hcap).map p =
    SeifertRadialPushIn.scaledMap (originalEmbedding m hm) (radialPush m hm cap hcap).delta p
  whole_derivative : ∀ (p : PositiveCarrier m hm) (v : TangentSpace (𝓡∂ 2) p),
    mvfderiv (𝓡∂ 2) (radialPush m hm cap hcap).map p v =
      SeifertRadialPushIn.scale (originalEmbedding m hm) (radialPush m hm cap hcap).delta p •
        mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.ambient (originalEmbedding m hm)) p v -
      ((radialPush m hm cap hcap).delta * mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.tau (originalEmbedding m hm)) p v) •
        SeifertRadialPushIn.ambient (originalEmbedding m hm) p
  whole_rank_two : ∀ p : PositiveCarrier m hm,
    Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, SeifertRadialPushIn.E4) (radialPush m hm cap hcap).map p) ∧
    Module.finrank ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ, SeifertRadialPushIn.E4) (radialPush m hm cap hcap).map p).range = 2
  ambient_smooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, SeifertRadialPushIn.E4) ∞ (radialPush m hm cap hcap).map
  ambient_closed_embedding : Topology.IsClosedEmbedding ((radialPush m hm cap hcap).map : PositiveCarrier m hm → SeifertRadialPushIn.E4)
  ball_closed_embedding : Topology.IsClosedEmbedding (radialPush m hm cap hcap).ballMap
  norm_eq_scale : ∀ p : PositiveCarrier m hm, ‖(radialPush m hm cap hcap).map p‖ =
    SeifertRadialPushIn.scale (originalEmbedding m hm) (radialPush m hm cap hcap).delta p
  whole_boundary_interior : ∀ p : PositiveCarrier m hm,
    ‖(radialPush m hm cap hcap).map p‖ ≤ 1 ∧
    (‖(radialPush m hm cap hcap).map p‖ = 1 ↔ (𝓡∂ 2).IsBoundaryPoint p) ∧
    (‖(radialPush m hm cap hcap).map p‖ < 1 ↔ (𝓡∂ 2).IsInteriorPoint p)
  strict_interior : ∃ p : PositiveCarrier m hm, ‖(radialPush m hm cap hcap).map p‖ < 1
  every_original_boundary : ∀ z : Circle, (radialPush m hm cap hcap).map (boundaryParam m hm z) =
    KnotHolonomy.Dots.SharedGeometry.ambientKnot (OrientedDoubleTwistEmbedding.actualRepresentative m) z
  whole_original_boundary : ((radialPush m hm cap hcap).map : PositiveCarrier m hm → SeifertRadialPushIn.E4) ''
    (𝓡∂ 2).boundary (PositiveCarrier m hm) = range
      (KnotHolonomy.Dots.SharedGeometry.ambientKnot (OrientedDoubleTwistEmbedding.actualRepresentative m))
  whole_sphere_intersection : range ((radialPush m hm cap hcap).map : PositiveCarrier m hm → SeifertRadialPushIn.E4) ∩
    Metric.sphere (0 : SeifertRadialPushIn.E4) 1 = range
      (KnotHolonomy.Dots.SharedGeometry.ambientKnot (OrientedDoubleTwistEmbedding.actualRepresentative m))
  whole_neat_boundary : ∀ p : PositiveCarrier m hm, (𝓡∂ 2).IsBoundaryPoint p →
    ⟪(radialPush m hm cap hcap).map p, mvfderiv (𝓡∂ 2) (radialPush m hm cap hcap).map p
      (chartTangent p normalVector)⟫_ℝ < 0 ∧
    ((mfderiv (𝓡∂ 2) 𝓘(ℝ, SeifertRadialPushIn.E4) (radialPush m hm cap hcap).map p).range ⊔
      (ℝ ∙ (radialPush m hm cap hcap).map p)ᗮ = ⊤)
  whole_definer_derivative : ∀ (p : PositiveCarrier m hm) (v : TangentSpace (𝓡∂ 2) p),
    mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.ballDefiner ∘ (radialPush m hm cap hcap).map) p v =
      2 * (radialPush m hm cap hcap).delta * SeifertRadialPushIn.scale (originalEmbedding m hm)
        (radialPush m hm cap hcap).delta p * mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.tau (originalEmbedding m hm)) p v
  whole_definer_inward : ∀ p : PositiveCarrier m hm, (𝓡∂ 2).IsBoundaryPoint p →
    0 < mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.ballDefiner ∘ (radialPush m hm cap hcap).map) p (chartTangent p normalVector)
  whole_boundary_tangent_kernel : ∀ (p : PositiveCarrier m hm), (𝓡∂ 2).IsBoundaryPoint p →
    ∀ v : TangentSpace (𝓡∂ 2) p, (⟪(radialPush m hm cap hcap).map p,
      mvfderiv (𝓡∂ 2) (radialPush m hm cap hcap).map p v⟫_ℝ = 0 ↔
      normalCoordinate (tangentSpaceCastModel (𝓡∂ 2) p v) = 0)
  whole_preferred_boundary_tangent : ∀ p : PositiveCarrier m hm, (𝓡∂ 2).IsBoundaryPoint p →
    mvfderiv (𝓡∂ 2) (radialPush m hm cap hcap).map p (chartTangent p tangentVector) =
      mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.ambient (originalEmbedding m hm)) p (chartTangent p tangentVector)
  actual_radial_angular : ∀ z : Circle, mvfderiv (𝓡∂ 2) (radialPush m hm cap hcap).map
    (boundaryParam m hm z) (positiveBoundaryAngularNative m hm z) = originalSphereAmbientTangent m hm (0,z)
  actual_radial_inward : ∀ z : Circle, ⟪(radialPush m hm cap hcap).map (boundaryParam m hm z),
    mvfderiv (𝓡∂ 2) (radialPush m hm cap hcap).map (boundaryParam m hm z) (positivePriorityInwardNative m hm z)⟫_ℝ < 0

/-- All outputs are constructed from the SAME frozen actual family, not supplied as desired inputs. -/
theorem fullActualOutputs (cap : ℝ) (hcap : 0 < cap) : FullActualOutputs m hm cap hcap := by
  have hBoundary := radialPush_original_boundary m hm cap hcap
  exact {
    boundary_range := boundaryParam_whole_range m hm
    original_pullback := originalEmbedding_same_pullback m hm
    original_boundary := originalEmbedding_original_boundary m hm
    original_whole_boundary := originalEmbedding_whole_original_boundary m hm
    atlas_covers := nativePositiveAtlas_covers m hm
    atlas_smooth := nativePositiveAtlas_smooth m hm
    atlas_positive_overlap := fun e he e' he' y hy => nativePositiveAtlas_positive_overlap m hm e e' he he' y hy
    actual_angular_normal_zero := actualAngular_preferred_normal_zero m hm
    atlas_original_angular_negative := nativePositiveAtlas_original_angular_negative m hm
    atlas_original_inward_positive := nativePositiveAtlas_original_inward_positive m hm
    raw_normal := actual_normal_continuous_unit_orthogonal m hm
    native_motion := allTimeNativeGeometry m hm
    full_closed_core_return := closedCoreNativeReturn m hm
    whole_transported_carrier := wholeTransportedCarrierGeometry m hm
    same_radial_generator := radialPush_same_generator m hm cap hcap
    delta_and_scale := radialPush_delta_and_scale m hm cap hcap
    whole_formula := radialPush_whole_formula m hm cap hcap
    whole_derivative := radialPush_whole_derivative m hm cap hcap
    whole_rank_two := radialPush_whole_rank_two m hm cap hcap
    ambient_smooth := (radialPush m hm cap hcap).map.contMDiff
    ambient_closed_embedding := (radialPush m hm cap hcap).isClosedEmbedding
    ball_closed_embedding := radialPush_closed_ball_embedding m hm cap hcap
    norm_eq_scale := (radialPush m hm cap hcap).norm_eq_scale
    whole_boundary_interior := radialPush_whole_boundary_interior m hm cap hcap
    strict_interior := radialPush_has_strict_interior m hm cap hcap
    every_original_boundary := hBoundary.1
    whole_original_boundary := hBoundary.2
    whole_sphere_intersection := ((radialPush m hm cap hcap).image_meets_sphere_exactly_at_boundary).trans hBoundary.2
    whole_neat_boundary := radialPush_whole_neat_boundary m hm cap hcap
    whole_definer_derivative := radialPush_whole_definer_derivative m hm cap hcap
    whole_definer_inward := (radialPush m hm cap hcap).definer_inward
    whole_boundary_tangent_kernel := radialPush_whole_boundary_tangent_kernel m hm cap hcap
    whole_preferred_boundary_tangent := (radialPush m hm cap hcap).boundary_tangent
    actual_radial_angular := radialPush_actual_angular m hm cap hcap
    actual_radial_inward := radialPush_actual_inward m hm cap hcap }

/-- Genuine arbitrary Type-u indexing of the SAME fixed actual PB family; no carrier lift. -/
theorem indexedFamily_fullOutputs {α : Type u} (family : α → ℕ) (hfamily : ∀ a, 0 < family a)
    (caps : α → ℝ) (hcaps : ∀ a, 0 < caps a) :
    ∀ a : α, FullActualOutputs (family a) (hfamily a) (caps a) (hcaps a) :=
  fun a => fullActualOutputs (family a) (hfamily a) (caps a) (hcaps a)

/-- Actual m1 caller receives the whole output package for every positive cap. -/
theorem m1_fullOutputs (cap : ℝ) (hcap : 0 < cap) : FullActualOutputs 1 (by norm_num) cap hcap :=
  fullActualOutputs 1 (by norm_num) cap hcap

/-- Actual m2 caller receives the whole output package for every positive cap. -/
theorem m2_fullOutputs (cap : ℝ) (hcap : 0 < cap) : FullActualOutputs 2 (by norm_num) cap hcap :=
  fullActualOutputs 2 (by norm_num) cap hcap

/-- Actual m3 caller receives the whole output package for every positive cap. -/
theorem m3_fullOutputs (cap : ℝ) (hcap : 0 < cap) : FullActualOutputs 3 (by norm_num) cap hcap :=
  fullActualOutputs 3 (by norm_num) cap hcap

end KnotHolonomy.Family.DoubleTwistSeifertSphereBridge
