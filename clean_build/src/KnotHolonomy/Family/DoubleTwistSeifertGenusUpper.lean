import KnotHolonomy.Family.DoubleTwistSeifertSphereBridge
import KnotHolonomy.Family.DoubleTwistSeifertPositiveSurfaceSpine
import KnotHolonomy.Geometry.SurfaceGenusUniverse
import Mathlib.Topology.Homotopy.Path

/-!
# Actual SAME-carrier genus-one surface witnesses
The released physical carrier, positive native atlas, original sphere embedding,
and genuine H₁ basis supply every surface field.  Both topological homotopies
are jointly continuous; the native smooth structures are supplied separately.
-/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff InnerProductSpace ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u

namespace KnotHolonomy.Family.DoubleTwistSeifertGenusUpper
open KnotHolonomy.Geometry KnotHolonomy.Unknotting

section NativeClock
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The real circle clock has the native chain-rule image in every normed target. -/
theorem nativeCircleClock_raw_image (β : Circle → S)
    (hβ : ContMDiff (𝓡 1) I ∞ β)
    (g : S → F) (z : Circle)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g (β z)) :
    mvfderiv I g (β z)
      (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => β (z * Circle.exp t)) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) =
      deriv (fun t : ℝ => g (β (z * Circle.exp t))) 0 := by
  let τ : ℝ → S := fun t => β (z * Circle.exp t)
  let v : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
  have hτ : ContMDiff 𝓘(ℝ, ℝ) I ∞ τ :=
    hβ.comp (contMDiff_const.mul contMDiff_circleExp)
  have hzero : τ 0 = β z := by simp only [τ, Circle.exp_zero, mul_one]
  have hc := mvfderiv_comp_apply_of_eq 0 hg (hτ.mdifferentiableAt (by simp)) hzero v
  simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, v,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    Function.comp_def, τ, deriv] using hc.symm

/-- Transport the actual clock derivative to its written base point by the proved exp-zero equality. -/
def nativeCircleClockVelocity (β : Circle → S) (z : Circle) : TangentSpace I (β z) :=
  Eq.ndrec (motive := fun y => TangentSpace I y)
    (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => β (z * Circle.exp t)) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1))
    (by simp only [Circle.exp_zero, mul_one])

theorem nativeCircleClockVelocity_eq (β : Circle → S) (z : Circle) :
    nativeCircleClockVelocity I β z =
      mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => β (z * Circle.exp t)) 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1) := by
  unfold nativeCircleClockVelocity
  exact eq_of_heq (eqRec_heq _ _)

theorem nativeCircleClock_image (β : Circle → S)
    (hβ : ContMDiff (𝓡 1) I ∞ β)
    (g : S → F) (z : Circle)
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g (β z)) :
    mvfderiv I g (β z) (nativeCircleClockVelocity I β z) =
      deriv (fun t : ℝ => g (β (z * Circle.exp t))) 0 := by
  rw [nativeCircleClockVelocity_eq]
  exact nativeCircleClock_raw_image I β hβ g z hg

theorem nativeCircleClock_unique (β : Circle → S)
    (hβ : ContMDiff (𝓡 1) I ∞ β)
    (j : S → F) (hj : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ j)
    (z : Circle) (w : TangentSpace I (β z))
    (hw : mvfderiv I j (β z) w =
      deriv (fun t : ℝ => j (β (z * Circle.exp t))) 0) :
    nativeCircleClockVelocity I β z = w := by
  apply hj.isImmersion.mfderiv_injective (by simp) (β z)
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (j (β z))).injective
  change mvfderiv I j (β z) _ = mvfderiv I j (β z) w
  rw [hw]
  exact nativeCircleClock_image I β hβ j z (hj.contMDiff.mdifferentiableAt (by simp))

end NativeClock
variable (m : ℕ) (hm : 0 < m)
-- Select the exact released named native structures without an additional wrapper definition.
attribute [local instance] DoubleTwistSeifertPositiveBandSurface.positiveChartedSpace
attribute [local instance] DoubleTwistSeifertPositiveBandSurface.positive_isManifold
local instance : CompactSpace (DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm) :=
  DoubleTwistSeifertPositiveBandSurface.positiveCarrier_compactSpace m hm
local instance : Nonempty (DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm) :=
  ⟨DoubleTwistSeifertSphereBridge.boundaryParam m hm (Classical.choice (inferInstance : Nonempty Circle))⟩

/-- Path connectedness is transported through the actual generated graph equivalence. -/
theorem positiveCarrier_pathConnectedSpace : PathConnectedSpace (DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm) := by
  let : PathConnectedSpace SeifertPositiveSurfaceSpine.Graph :=
    KnotHolonomy.Topology.FiniteMultigraphRealization.pathConnectedSpace_of_connected
      SeifertPositiveSurfaceSpine.source SeifertPositiveSurfaceSpine.target SeifertPositiveSurfaceSpine.bouquet_connected
  let e := DoubleTwistSeifertPositiveSurfaceSpine.surfaceGraphEquiv m hm
  obtain ⟨H⟩ := e.left_inv
  refine ⟨inferInstance, ?_⟩
  intro x y
  have hx : Joined (e.invFun (e x)) x := ⟨H.evalAt x⟩
  have hy : Joined (e.invFun (e y)) y := ⟨H.evalAt y⟩
  exact hx.symm.trans (((PathConnectedSpace.joined (e x) (e y)).map
    e.invFun.continuous).trans hy)

theorem positiveCarrier_connectedSpace : ConnectedSpace (DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm) := by
  let := positiveCarrier_pathConnectedSpace m hm
  infer_instance

local instance : ConnectedSpace (DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm) :=
  positiveCarrier_connectedSpace m hm

/-- Bundle the SAME whole boundary parametrization as an actual strong smooth embedding. -/
def boundaryEmbedding : TauCeti.SmoothCircleEmbedding (𝓡∂ 2) (DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm) :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle m hm)
    (DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle_isSmoothEmbedding m hm)

@[simp] theorem boundaryEmbedding_apply (z : Circle) :
    boundaryEmbedding m hm z = DoubleTwistSeifertSphereBridge.boundaryParam m hm z := rfl

theorem boundaryEmbedding_whole_range :
    range (boundaryEmbedding m hm : Circle → DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm) =
      (𝓡∂ 2).boundary (DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm) :=
  DoubleTwistSeifertSphereBridge.boundaryParam_whole_range m hm

/-- Identify the actual angular native vector with the derivative of the written clock. -/
theorem actual_angular_velocity (z : Circle) :
    nativeCircleClockVelocity (𝓡∂ 2)
      (DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle m hm) z =
        DoubleTwistSeifertPositiveBandSurface.positiveBoundaryAngularNative m hm z :=
  nativeCircleClock_unique (𝓡∂ 2)
    (DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle m hm)
    (DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle_contMDiff m hm)
    (Subtype.val : DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm →
      DoubleTwistSeifertPositiveBandSurface.Space)
    (DoubleTwistSeifertPositiveBandSurface.positiveInclusion_isSmoothEmbedding m hm)
    z (DoubleTwistSeifertPositiveBandSurface.positiveBoundaryAngularNative m hm z)
    (DoubleTwistSeifertPositiveBandSurface.positiveBoundaryAngularNative_image m hm z)

/-- The literal real angular derivative in every positive chart equals its native chart image. -/
theorem boundaryWrittenTangent_eq_native
    (e : OpenPartialHomeomorph (DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm) DoubleTwistSeifertPositiveBandSurface.NativeHalfSpace)
    (he : e ∈ (DoubleTwistSeifertSphereBridge.nativePositiveAtlas m hm).charts) (z : Circle)
    (hz : DoubleTwistSeifertSphereBridge.boundaryParam m hm z ∈ e.source) :
    SurfaceGenus.boundaryWrittenTangent e (DoubleTwistSeifertSphereBridge.boundaryParam m hm) z =
      mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2)) (DoubleTwistSeifertSphereBridge.boundaryParam m hm z)
        (DoubleTwistSeifertPositiveBandSurface.positiveBoundaryAngularNative m hm z) := by
  have hg := (e.contMDiffAt_extend
    ((DoubleTwistSeifertSphereBridge.nativePositiveAtlas m hm).smooth he) hz).mdifferentiableAt (by simp)
  have hc := nativeCircleClock_image (𝓡∂ 2)
    (DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle m hm)
    (DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle_contMDiff m hm)
    (e.extend (𝓡∂ 2)) z hg
  exact hc.symm.trans (congrArg
    (mvfderiv (𝓡∂ 2) (e.extend (𝓡∂ 2))
      (DoubleTwistSeifertPositiveBandSurface.positiveBoundaryCircle m hm z))
    (actual_angular_velocity m hm z))
theorem boundaryWrittenTangent_negative
    (e : OpenPartialHomeomorph (DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm) DoubleTwistSeifertPositiveBandSurface.NativeHalfSpace)
    (he : e ∈ (DoubleTwistSeifertSphereBridge.nativePositiveAtlas m hm).charts) (z : Circle)
    (hz : DoubleTwistSeifertSphereBridge.boundaryParam m hm z ∈ e.source) :
    (SurfaceGenus.boundaryWrittenTangent e (DoubleTwistSeifertSphereBridge.boundaryParam m hm) z) 1 < 0 := by
  rw [boundaryWrittenTangent_eq_native m hm e he z hz]
  exact DoubleTwistSeifertSphereBridge.nativePositiveAtlas_original_angular_negative m hm e he z hz

/-- The common outward-first determinant uses the written knot-circle orientation. -/
theorem actual_outwardFirst :
    SurfaceGenus.OutwardFirstBoundaryOrientation (DoubleTwistSeifertSphereBridge.nativePositiveAtlas m hm)
      (boundaryEmbedding m hm) := by
  intro z e he hz
  have hn := boundaryWrittenTangent_negative m hm e he z hz
  have hdet : LinearMap.det (SurfaceGenus.outwardFirstFrame e (boundaryEmbedding m hm) z).toLinearMap =
      -(SurfaceGenus.boundaryWrittenTangent e (DoubleTwistSeifertSphereBridge.boundaryParam m hm) z) 1 := by
    rw [SurfaceLocalGeometry.det_eq_coordinate_formula]
    change _ = -(SurfaceGenus.boundaryWrittenTangent e (boundaryEmbedding m hm) z) 1
    simp [SurfaceGenus.outwardFirstFrame, SurfaceLocalGeometry.normalVector, SurfaceLocalGeometry.tangentVector]
  rw [hdet]
  exact neg_pos.mpr hn

/-- The original public compact-surface contract, on the literal actual PB source. -/
def actualCore : SurfaceGenus.CompactSurfaceCore.{0} where
  carrier := DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm
  topology := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  compact := DoubleTwistSeifertPositiveBandSurface.positiveCarrier_compactSpace m hm
  connected := positiveCarrier_connectedSpace m hm
  chartedSpace := DoubleTwistSeifertPositiveBandSurface.positiveChartedSpace m hm
  manifold := DoubleTwistSeifertPositiveBandSurface.positive_isManifold m hm
  orientation := DoubleTwistSeifertSphereBridge.nativePositiveAtlas m hm

def actualBoundary : SurfaceGenus.OrientedBoundaryCircle (actualCore m hm) where
  map := boundaryEmbedding m hm
  wholeBoundary := boundaryEmbedding_whole_range m hm
  outwardFirst := actual_outwardFirst m hm

def actualSurface : SurfaceGenus.CompactOrientedSurface.{0} where
  core := actualCore m hm
  boundary := actualBoundary m hm

theorem actualSurface_hasHomologicalGenus_one :
    SurfaceHomology.HasHomologicalGenus (actualSurface m hm).core.carrier 1 :=
  DoubleTwistSeifertPositiveSurfaceSpine.native_surface_hasHomologicalGenus_one m hm

def actualSeifertSurface :
    SurfaceGenus.SeifertSurface (actualSurface m hm) (OrientedDoubleTwistEmbedding.actualRepresentative m) where
  embedding := DoubleTwistSeifertSphereBridge.originalEmbedding m hm
  boundary_eq := DoubleTwistSeifertSphereBridge.originalEmbedding_original_boundary m hm

/-- The positive inward definer derivative implies the exact common norm² neat condition. -/
theorem actual_radial_normSq_neat (cap : ℝ) (hcap : 0 < cap)
    (p : DoubleTwistSeifertPositiveBandSurface.PositiveCarrier m hm) (hp : (𝓡∂ 2).IsBoundaryPoint p) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ)
      (fun q => ‖(DoubleTwistSeifertSphereBridge.radialPush m hm cap hcap).map q‖ ^ 2) p ≠ 0 := by
  let D := DoubleTwistSeifertSphereBridge.radialPush m hm cap hcap
  have hd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (SeifertRadialPushIn.ballDefiner ∘ D.map) :=
    SeifertRadialPushIn.ballDefiner_contDiff.contMDiff.comp D.map.contMDiff
  have heq : (fun q => ‖D.map q‖ ^ 2) =
      (fun q => (1 : ℝ) - (SeifertRadialPushIn.ballDefiner ∘ D.map) q) := by
    funext q
    simp [SeifertRadialPushIn.ballDefiner]
  have hderiv : mvfderiv (𝓡∂ 2) (fun q => ‖D.map q‖ ^ 2) p =
      -mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.ballDefiner ∘ D.map) p := by
    rw [heq]
    simpa only [mvfderiv_const, zero_sub] using
      (mvfderiv_fun_sub (mdifferentiableAt_const (c := (1 : ℝ)))
        (hd.mdifferentiableAt (by simp)))
  intro hzero
  change mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun q => ‖D.map q‖ ^ 2) p = 0 at hzero
  have hnorm : mvfderiv (𝓡∂ 2) (fun q => ‖D.map q‖ ^ 2) p = 0 := by
    rw [mvfderiv, hzero]
    ext v
    simp only [ContinuousLinearMap.comp_apply, zero_apply, map_zero]
  have hdef : mvfderiv (𝓡∂ 2) (SeifertRadialPushIn.ballDefiner ∘ D.map) p = 0 := by
    simpa only [hderiv, neg_eq_zero] using hnorm
  have hpos := D.definer_inward p hp
  simp only [hdef, zero_apply, lt_self_iff_false] at hpos

def actualProperSliceSurface :
    SurfaceGenus.ProperSliceSurface (actualSurface m hm) (OrientedDoubleTwistEmbedding.actualRepresentative m) where
  embedding := (DoubleTwistSeifertSphereBridge.radialPush m hm 1 (by norm_num)).map
  boundary_eq := (DoubleTwistSeifertSphereBridge.radialPush_original_boundary m hm 1 (by norm_num)).1
  interior_mem := fun p hp =>
    ((DoubleTwistSeifertSphereBridge.radialPush m hm 1 (by norm_num)).norm_lt_one_iff p).mpr hp
  boundary_mem := fun p hp =>
    ((DoubleTwistSeifertSphereBridge.radialPush m hm 1 (by norm_num)).norm_eq_one_iff p).mpr hp
  neat := fun p hp => actual_radial_normSq_neat m hm 1 (by norm_num) p hp

def actualSeifertWitness : SurfaceGenus.SeifertSurfaceWitness.{0} (OrientedDoubleTwistEmbedding.actualKnot m) where
  representative := OrientedDoubleTwistEmbedding.actualRepresentative m
  knot_eq := rfl
  surface := actualSurface m hm
  seifert := actualSeifertSurface m hm

def actualSliceWitness : SurfaceGenus.SliceSurfaceWitness.{0} (OrientedDoubleTwistEmbedding.actualKnot m) where
  representative := OrientedDoubleTwistEmbedding.actualRepresentative m
  knot_eq := rfl
  surface := actualSurface m hm
  proper := actualProperSliceSurface m hm

include hm in theorem actual_seifert_genus_one_candidate :
    SurfaceGenus.SeifertGenusCandidate.{0} (OrientedDoubleTwistEmbedding.actualKnot m) 1 :=
  ⟨actualSeifertWitness m hm, actualSurface_hasHomologicalGenus_one m hm⟩

include hm in theorem actual_slice_genus_one_candidate :
    SurfaceGenus.SliceGenusCandidate.{0} (OrientedDoubleTwistEmbedding.actualKnot m) 1 :=
  ⟨actualSliceWitness m hm, actualSurface_hasHomologicalGenus_one m hm⟩

include hm in theorem actual_seifert_genus_le_one :
    SurfaceGenus.homologicalSeifertGenus.{0} (OrientedDoubleTwistEmbedding.actualKnot m) ≤ 1 :=
  SurfaceGenus.seifertGenus_le_candidate _ 1 (actual_seifert_genus_one_candidate m hm)

include hm in theorem actual_slice_genus_le_one :
    SurfaceGenus.homologicalSliceGenus.{0} (OrientedDoubleTwistEmbedding.actualKnot m) ≤ 1 :=
  SurfaceGenus.sliceGenus_le_candidate _ 1 (actual_slice_genus_one_candidate m hm)

include hm in theorem actual_seifert_genus_one_candidate_universe :
    SurfaceGenus.SeifertGenusCandidate.{u} (OrientedDoubleTwistEmbedding.actualKnot m) 1 :=
  SurfaceGenusUniverse.resizeSeifert_actual_candidate.{0,u}
    (actualSeifertWitness m hm) (actualSurface_hasHomologicalGenus_one m hm)

include hm in theorem actual_slice_genus_one_candidate_universe :
    SurfaceGenus.SliceGenusCandidate.{u} (OrientedDoubleTwistEmbedding.actualKnot m) 1 :=
  SurfaceGenusUniverse.resizeSlice_actual_candidate.{0,u}
    (actualSliceWitness m hm) (actualSurface_hasHomologicalGenus_one m hm)

include hm in theorem actual_seifert_genus_le_one_universe :
    SurfaceGenus.homologicalSeifertGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) ≤ 1 :=
  SurfaceGenus.seifertGenus_le_candidate _ 1 (actual_seifert_genus_one_candidate_universe m hm)

include hm in theorem actual_slice_genus_le_one_universe :
    SurfaceGenus.homologicalSliceGenus.{u} (OrientedDoubleTwistEmbedding.actualKnot m) ≤ 1 :=
  SurfaceGenus.sliceGenus_le_candidate _ 1 (actual_slice_genus_one_candidate_universe m hm)

end KnotHolonomy.Family.DoubleTwistSeifertGenusUpper
