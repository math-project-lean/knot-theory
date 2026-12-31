import KnotHolonomy.Handoff20261011.TargetPushOffSeparation
import KnotHolonomy.Family.KnotNormalOrientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Actual positive-normal frames for the target Seifert surface

All vectors are derivatives of the actual generated normal variation, chart,
whole-sphere pullback, and fixed reflection. Integer linking is separate.
-/
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.TargetPositivePushOffOrientation
open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.KnotType
open DoubleTwistSeifertPositiveBandSurface TargetSeifertPairing
open SurfaceLocalGeometry
open OrientedSphereChart (R3 E4 ambientMap ambientDerivative outwardFirstFrame)
open KnotNormalOrientation (rowFrame)

local instance : Fact (Module.finrank ℝ OrientedSphereChart.E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
variable (m : ℕ) (hm : 0 < m)
local instance : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
local instance : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm

variable (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3)

def ambientSlice (t : unitInterval) (x : R3) : E4 := Φ (t, OrientedSphereChart.embedding x)

theorem ambientSlice_contDiff (t : unitInterval) : ContDiff ℝ ∞ (ambientSlice Φ t) := by
  exact (contMDiff_coe_sphere.comp ((Φ.timeSlice t).contMDiff.comp
    OrientedSphereChart.embedding.contMDiff)).contDiff

theorem ambientSlice_joint_contMDiff :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, R3)) 𝓘(ℝ, E4) ∞
      (Function.uncurry (ambientSlice Φ)) := by
  exact contMDiff_coe_sphere.comp (Φ.contMDiff.comp
    (contMDiff_fst.prodMk (OrientedSphereChart.embedding.contMDiff.comp contMDiff_snd)))

theorem ambientSlice_mfderiv_normed_eq (t : unitInterval) (x : R3) :
    (mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, E4) (ambientSlice Φ t) x : R3 →L[ℝ] E4) =
      fderiv ℝ (ambientSlice Φ t) x := by
  ext v
  rw [mfderiv_eq_fderiv]
  rfl

theorem ambientSlice_mvfderiv_normed_eq (t : unitInterval) (x : R3) :
    (mvfderiv 𝓘(ℝ, R3) (ambientSlice Φ t) x : R3 →L[ℝ] E4) =
      fderiv ℝ (ambientSlice Φ t) x := by
  ext v
  rw [mvfderiv_eq_fderiv]
  rfl
theorem ambientSlice_fderiv_continuous (x : R3) :
    Continuous (fun t : unitInterval => fderiv ℝ (ambientSlice Φ t) x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h := (ambientSlice_joint_contMDiff Φ (t, x)).mfderiv
    (ambientSlice Φ) (fun _ : unitInterval => x) (m := 0)
    contMDiffAt_const (by simp)
  simpa only [inTangentCoordinates_model_space, ambientSlice_mfderiv_normed_eq] using h.continuousAt


def sphereSlice (t : unitInterval) (x : R3) : S3 := Φ (t, OrientedSphereChart.embedding x)

theorem sphereSlice_contMDiff (t : unitInterval) :
    ContMDiff 𝓘(ℝ, R3) (𝓡 3) ∞ (sphereSlice Φ t) :=
  (Φ.timeSlice t).contMDiff.comp OrientedSphereChart.embedding.contMDiff

theorem sphereSlice_mfderiv_injective (t : unitInterval) (x : R3) :
    Injective (mfderiv 𝓘(ℝ, R3) (𝓡 3) (sphereSlice Φ t) x) := by
  change Injective (mfderiv 𝓘(ℝ, R3) (𝓡 3)
    ((Φ.timeSlice t) ∘ OrientedSphereChart.embedding) x)
  rw [mfderiv_comp x ((Φ.timeSlice t).contMDiff.mdifferentiableAt (by simp))
    (OrientedSphereChart.embedding.contMDiff.mdifferentiableAt (by simp))]
  exact ((Φ.timeSlice t).mfderivToContinuousLinearEquiv (by simp)
    (OrientedSphereChart.embedding x)).injective.comp
    (OrientedSphereChart.embedding.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x)

theorem ambientSlice_mvfderiv_eq (t : unitInterval) (x : R3) :
    mvfderiv 𝓘(ℝ, R3) (ambientSlice Φ t) x =
      (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (sphereSlice Φ t x)).comp
        (mfderiv 𝓘(ℝ, R3) (𝓡 3) (sphereSlice Φ t) x) := by
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ (Subtype.val : S3 → E4) := contMDiff_coe_sphere
  exact mvfderiv_comp x (hv.mdifferentiableAt (by simp))
    ((sphereSlice_contMDiff Φ t).mdifferentiableAt (by simp))

theorem ambientSlice_fderiv_injective (t : unitInterval) (x : R3) :
    Injective (fderiv ℝ (ambientSlice Φ t) x) := by
  rw [← ambientSlice_mvfderiv_normed_eq]
  rw [ambientSlice_mvfderiv_eq]
  exact (injective_mvfderiv_subtypeVal_sphere (sphereSlice Φ t x)).comp
    (sphereSlice_mfderiv_injective Φ t x)

theorem ambientSlice_fderiv_range (t : unitInterval) (x : R3) :
    (fderiv ℝ (ambientSlice Φ t) x).range ≤ (ℝ ∙ ambientSlice Φ t x)ᗮ := by
  intro y hy
  rcases hy with ⟨v, rfl⟩
  have hv : (fderiv ℝ (ambientSlice Φ t) x) v ∈
      (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (sphereSlice Φ t x)).range := by
    refine ⟨(mfderiv 𝓘(ℝ, R3) (𝓡 3) (sphereSlice Φ t) x) v, ?_⟩
    have hEq := congrArg (fun L : R3 →L[ℝ] E4 => L v)
      (ambientSlice_mvfderiv_eq Φ t x).symm
    rw [ambientSlice_mvfderiv_normed_eq] at hEq
    convert! hEq using 1
  rwa [range_mvfderiv_subtypeVal] at hv

theorem ambientSlice_not_mem_fderiv_range (t : unitInterval) (x : R3) :
    ambientSlice Φ t x ∉ (fderiv ℝ (ambientSlice Φ t) x).range := by
  intro hx
  have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    (ambientSlice_fderiv_range Φ t x hx)
  have hn : ‖ambientSlice Φ t x‖ = 1 := norm_eq_of_mem_sphere (sphereSlice Φ t x)
  rw [real_inner_self_eq_norm_sq, hn] at h
  norm_num at h


def outwardFrame (t : unitInterval) (x : R3) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ![ambientSlice Φ t x j,
    fderiv ℝ (ambientSlice Φ t) x (Pi.single 0 1) j,
    fderiv ℝ (ambientSlice Φ t) x (Pi.single 1 1) j,
    fderiv ℝ (ambientSlice Φ t) x (Pi.single 2 1) j] i

theorem outwardFrame_det_ne_zero (t : unitInterval) (x : R3) :
    (outwardFrame Φ t x).det ≠ 0 := by
  let D := fderiv ℝ (ambientSlice Φ t) x
  have hD : LinearMap.ker D.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (ambientSlice_fderiv_injective Φ t x)
  have hV : LinearIndependent ℝ (fun i : Fin 3 => D (Pi.single i 1)) := by
    convert! (Pi.basisFun ℝ (Fin 3)).linearIndependent.map' D.toLinearMap hD using 1
    ext i
    simp [Pi.basisFun_apply]
  have hx : ambientSlice Φ t x ∉
      Submodule.span ℝ (range (fun i : Fin 3 => D (Pi.single i 1))) := by
    intro hx
    apply ambientSlice_not_mem_fderiv_range Φ t x
    apply (Submodule.span_le.mpr ?_) hx
    rintro y ⟨i, rfl⟩
    exact ⟨Pi.single i 1, rfl⟩
  have hF := hV.finCons hx
  have hC := hF.map' (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap
    (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).injective)
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_row
  convert hC using 1
  ext i j
  fin_cases i <;> rfl

theorem outwardFrame_continuous (x : R3) : Continuous (fun t => outwardFrame Φ t x) := by
  have hP : Continuous (fun t : unitInterval => ambientSlice Φ t x) :=
    (ambientSlice_joint_contMDiff Φ).continuous.comp (continuous_id.prodMk continuous_const)
  have hD := ambientSlice_fderiv_continuous Φ x
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i
  · exact (EuclideanSpace.proj j).continuous.comp hP
  all_goals exact (EuclideanSpace.proj j).continuous.comp (hD.clm_apply continuous_const)

theorem outwardFrame_zero (x : R3) :
    outwardFrame Φ 0 x = OrientedSphereChart.outwardFirstFrame x := by
  have h : ambientSlice Φ 0 = OrientedSphereChart.ambientMap := by
    funext y
    exact congrArg (Subtype.val : S3 → E4) (Φ.apply_zero (OrientedSphereChart.embedding y))
  unfold outwardFrame OrientedSphereChart.outwardFirstFrame
  rw [h]

theorem outwardFrame_det_pos (t : unitInterval) (x : R3) :
    0 < (outwardFrame Φ t x).det := by
  apply (isPreconnected_univ : IsPreconnected (univ : Set unitInterval)).lt_of_ne
    ((outwardFrame_continuous Φ x).matrix_det.continuousOn)
    (fun s _ => outwardFrame_det_ne_zero Φ s x)
    ⟨0, mem_univ _, ?_⟩ (mem_univ t)
  rw [outwardFrame_zero]
  exact OrientedSphereChart.outwardFirstFrame_det_pos x


/-- This is the actual surface orientation, with its generated cooriented atlas. -/
theorem surfaceOrientation_eq_generated :
    (DoubleTwistSeifertGenusUpper.actualSurface m hm).core.orientation =
      positiveCoorientedAtlas m hm := rfl

private theorem linearMap_apply_coordinates (A : R3 →L[ℝ] E4) (v : R3) :
    A v = v 0 • A (Pi.single 0 1) + v 1 • A (Pi.single 1 1) +
      v 2 • A (Pi.single 2 1) := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 +
      v 2 • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp

/-- Actual row frame change under any linear map, without injectivity or orientation hypotheses. -/
theorem rowFrame_linearMap_det (A : R3 →L[ℝ] E4) (p : E4) (N V T : R3) :
    (rowFrame p (A N) (A V) (A T)).det =
      (rowFrame p (A (Pi.single 0 1)) (A (Pi.single 1 1))
        (A (Pi.single 2 1))).det *
      Matrix.det ![N, V, T] := by
  let C : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![1, 0, 0, 0], ![0, N 0, N 1, N 2],
      ![0, V 0, V 1, V 2], ![0, T 0, T 1, T 2]]
  let B := rowFrame p (A (Pi.single 0 1)) (A (Pi.single 1 1))
    (A (Pi.single 2 1))
  have hframe : rowFrame p (A N) (A V) (A T) = C * B := by
    ext i j
    have hN := congrArg (fun z : E4 => z j) (linearMap_apply_coordinates A N)
    have hV := congrArg (fun z : E4 => z j) (linearMap_apply_coordinates A V)
    have hT := congrArg (fun z : E4 => z j) (linearMap_apply_coordinates A T)
    change _ = ∑ k : Fin 4, C i k * B k j
    fin_cases i <;> simp [rowFrame, C, B, Fin.sum_univ_succ, add_assoc] at *
    all_goals first | exact hN | exact hV | exact hT
  have hC : C.det = Matrix.det ![N, V, T] := by
    have hminor : C.submatrix Fin.succ Fin.succ = ![N, V, T] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_succ, Fin.succAbove_zero, hminor]
    simp [C]
  rw [hframe, Matrix.det_mul, hC, mul_comm]

/-- Specialization to the actual outward oriented sphere chart differential. -/
theorem ambientDerivative_rowFrame_det (x N V T : R3) :
    (rowFrame (ambientMap x) (ambientDerivative x N)
      (ambientDerivative x V) (ambientDerivative x T)).det =
      (outwardFirstFrame x).det * Matrix.det ![N, V, T] := by
  have hframe : rowFrame (ambientMap x) (ambientDerivative x (Pi.single 0 1))
      (ambientDerivative x (Pi.single 1 1)) (ambientDerivative x (Pi.single 2 1)) =
      outwardFirstFrame x := by
    ext i j
    simp [rowFrame, outwardFirstFrame]
  simpa only [hframe] using
    rowFrame_linearMap_det (ambientDerivative x) (ambientMap x) N V T

/-- Negating the normal (second) row changes the actual coordinate determinant sign. -/
theorem rowFrame_det_neg_normal (p N V T : E4) :
    (rowFrame p (-N) V T).det = -(rowFrame p N V T).det := by
  let B := rowFrame p N V T
  have hframe : rowFrame p (-N) V T = B.updateRow 1 (-(B 1)) := by
    ext i j
    fin_cases i <;> simp [B, rowFrame, Matrix.updateRow_apply]
  rw [hframe]
  simpa only [neg_one_smul, Matrix.updateRow_eq_self, neg_one_mul] using
    Matrix.det_updateRow_smul B 1 (-1 : ℝ) (B 1)


/-- Reflection reverses the ambient orientation and reversing the normal
reverses it a second time. Both signs are computed in actual E4 coordinates. -/
theorem mirror_reversed_normal_frame_det (x n v t : OrientedSphereChart.E4) :
    (KnotNormalOrientation.rowFrame
      (TwoTermRationalNumerator.ambientPlaneMirror x)
      (-(TwoTermRationalNumerator.ambientPlaneMirror n))
      (TwoTermRationalNumerator.ambientPlaneMirror v)
      (TwoTermRationalNumerator.ambientPlaneMirror t)).det =
      (KnotNormalOrientation.rowFrame x n v t).det := by
  rw [rowFrame_det_neg_normal]
  have hframe : KnotNormalOrientation.rowFrame
      (TwoTermRationalNumerator.ambientPlaneMirror x)
      (TwoTermRationalNumerator.ambientPlaneMirror n)
      (TwoTermRationalNumerator.ambientPlaneMirror v)
      (TwoTermRationalNumerator.ambientPlaneMirror t) =
      Matrix.of (fun i j : Fin 4 => (![1, 1, 1, -1] j : ℝ) *
        KnotNormalOrientation.rowFrame x n v t i j) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KnotNormalOrientation.rowFrame, TwoTermRationalNumerator.ambientPlaneMirror_apply]
  rw [hframe, Matrix.det_mul_row]
  norm_num [Fin.prod_univ_succ]

/-- The actual full Euclidean-chart-to-target ambient map. -/
def targetAmbientMap (x : Space) : OrientedSphereChart.E4 :=
  (TwoTermRationalNumerator.spherePlaneMirror
    ((originalSphereMotion m hm).final.symm (OrientedSphereChart.embedding x)) : S3)

/-- Its derivative is computed from the map itself. -/
def targetAmbientDerivative (x : Space) : Space →L[ℝ] OrientedSphereChart.E4 :=
  fderiv ℝ (targetAmbientMap m hm) x

theorem targetAmbientMap_contDiff : ContDiff ℝ ∞ (targetAmbientMap m hm) :=
  (contMDiff_coe_sphere.comp (TwoTermRationalNumerator.spherePlaneMirror.contMDiff.comp
    ((originalSphereMotion m hm).final.symm.contMDiff.comp
      OrientedSphereChart.embedding.contMDiff))).contDiff

@[simp] theorem targetAmbientMap_surface (p : PositiveCarrier m hm) :
    targetAmbientMap m hm (p : Space) =
      ((targetSeifertSurface m hm).embedding p : OrientedSphereChart.E4) := by
  rw [targetSeifertSurface_embedding, DoubleTwistSeifertSphereBridge.originalEmbedding_same_pullback]
  rfl

/-- The actual time derivative includes the literal negative raw time. -/
theorem targetNormalOffset_ambient_hasDerivAt (p : PositiveCarrier m hm) :
    HasDerivAt (fun ε : ℝ => (targetNormalOffset m hm ε p : OrientedSphereChart.E4))
      (-(targetAmbientDerivative m hm (p : Space) (positiveUnitNormal m hm p))) 0 := by
  have hraw : HasDerivAt (fun ε : ℝ => rawNormalOffset m hm (-ε) p)
      (-(positiveUnitNormal m hm p)) 0 := by
    simpa [rawNormalOffset] using
      (((hasDerivAt_id (0 : ℝ)).neg).smul_const (positiveUnitNormal m hm p)).const_add (p : Space)
  have hmap := (((targetAmbientMap_contDiff m hm).differentiable (by simp)).differentiableAt (x := (p : Space))).hasFDerivAt
  have hmap' : HasFDerivAt (targetAmbientMap m hm)
      (targetAmbientDerivative m hm (p : Space)) (rawNormalOffset m hm (-0) p) := by
    simpa [targetAmbientDerivative] using hmap
  have hcomp := hmap'.comp_hasDerivAt 0 hraw
  change HasDerivAt (targetAmbientMap m hm ∘ (fun ε : ℝ => rawNormalOffset m hm (-ε) p)) _ 0
  simpa only [targetAmbientDerivative, map_neg] using hcomp

/-- The actual whole-sphere final inverse applied to the actual oriented chart. -/
def pullbackAmbientMap (x : Space) : OrientedSphereChart.E4 :=
  ((originalSphereMotion m hm).final.symm (OrientedSphereChart.embedding x) : S3)

def pullbackAmbientDerivative (x : Space) : Space →L[ℝ] OrientedSphereChart.E4 :=
  fderiv ℝ (pullbackAmbientMap m hm) x

theorem pullbackAmbientMap_contDiff : ContDiff ℝ ∞ (pullbackAmbientMap m hm) :=
  (contMDiff_coe_sphere.comp ((originalSphereMotion m hm).final.symm.contMDiff.comp
    OrientedSphereChart.embedding.contMDiff)).contDiff

theorem targetAmbientMap_eq_mirror (x : Space) :
    targetAmbientMap m hm x =
      TwoTermRationalNumerator.ambientPlaneMirror (pullbackAmbientMap m hm x) := rfl

/-- The fixed reflection acts on the actual derivative, not on formal vectors. -/
theorem targetAmbientDerivative_eq_mirror (x v : Space) :
    targetAmbientDerivative m hm x v =
      TwoTermRationalNumerator.ambientPlaneMirror (pullbackAmbientDerivative m hm x v) := by
  have hsource := (((pullbackAmbientMap_contDiff m hm).differentiable (by simp)).differentiableAt
    (x := x)).hasFDerivAt
  have hmirror := TwoTermRationalNumerator.ambientPlaneMirror.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    (x := pullbackAmbientMap m hm x)
  have hcomp := hmirror.comp x hsource
  have htarget : HasFDerivAt (targetAmbientMap m hm)
      (TwoTermRationalNumerator.ambientPlaneMirror.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (pullbackAmbientMap m hm) x)) x := by
    convert! hcomp using 1
  have heq := congrArg (fun L => L v) htarget.fderiv
  exact heq
/-- The outward first standard frame after the literal full-sphere pullback. -/
def pullbackStandardFrame (x : Space) : Matrix (Fin 4) (Fin 4) ℝ :=
  KnotNormalOrientation.rowFrame (pullbackAmbientMap m hm x)
    (pullbackAmbientDerivative m hm x (Pi.single 0 1))
    (pullbackAmbientDerivative m hm x (Pi.single 1 1))
    (pullbackAmbientDerivative m hm x (Pi.single 2 1))
/-- Outward position, actual positive-time velocity, and the two actual chart
inverse tangent directions of the target surface. -/
def targetChartNormalFrame
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (p : PositiveCarrier m hm) : Matrix (Fin 4) (Fin 4) ℝ :=
  let A := fderivWithin ℝ
    (PositiveSurfaceSphereBridge.rawChartInverse (positiveNativeInclusion m hm) e)
    (e.extend (𝓡∂ 2)).target ((e.extend (𝓡∂ 2)) p)
  KnotNormalOrientation.rowFrame
    (targetAmbientMap m hm (p : Space))
    (-(targetAmbientDerivative m hm (p : Space) (positiveUnitNormal m hm p)))
    (targetAmbientDerivative m hm (p : Space) (A normalVector))
    (targetAmbientDerivative m hm (p : Space) (A tangentVector))


/-- The actual generated normal and actual inverse-chart surface tangents in
outward S3 orientation before the whole-sphere pullback. -/
def generatedSphereChartFrame
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (p : PositiveCarrier m hm) : Matrix (Fin 4) (Fin 4) ℝ :=
  let A := fderivWithin ℝ
    (PositiveSurfaceSphereBridge.rawChartInverse (positiveNativeInclusion m hm) e)
    (e.extend (𝓡∂ 2)).target ((e.extend (𝓡∂ 2)) p)
  rowFrame (ambientMap (p : Space))
    (ambientDerivative (p : Space) (positiveUnitNormal m hm p))
    (ambientDerivative (p : Space) (A normalVector))
    (ambientDerivative (p : Space) (A tangentVector))

theorem generatedSphereChartFrame_det
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (p : PositiveCarrier m hm) :
    (generatedSphereChartFrame m hm e p).det =
      (outwardFirstFrame (p : Space)).det *
        PositiveSurfaceSphereBridge.nativeChartDensity (positiveNativeInclusion m hm)
          (positiveUnitNormal m hm) e p := by
  exact ambientDerivative_rowFrame_det (p : Space) (positiveUnitNormal m hm p) _ _

/-- Actual surface orientation and outward ambient sphere orientation select
the generated unit normal positively at every chart point, including boundary. -/
theorem generatedSphereChartFrame_det_pos
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (p : PositiveCarrier m hm)
    (he : e ∈ (DoubleTwistSeifertGenusUpper.actualSurface m hm).core.orientation.charts)
    (hp : p ∈ e.source) : 0 < (generatedSphereChartFrame m hm e p).det := by
  rw [generatedSphereChartFrame_det]
  apply mul_pos (OrientedSphereChart.outwardFirstFrame_det_pos (p : Space))
  exact positiveCoorientedAtlas_density_pos m hm e p he hp

/-- Exact double sign calculation for the actual target frame. The remaining
factor is the actual full-sphere final inverse standard differential frame. -/
theorem targetChartNormalFrame_det
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (p : PositiveCarrier m hm) :
    (targetChartNormalFrame m hm e p).det =
      (pullbackStandardFrame m hm (p : Space)).det *
        PositiveSurfaceSphereBridge.nativeChartDensity (positiveNativeInclusion m hm)
          (positiveUnitNormal m hm) e p := by
  dsimp [targetChartNormalFrame]
  rw [targetAmbientMap_eq_mirror]
  simp_rw [targetAmbientDerivative_eq_mirror]
  rw [mirror_reversed_normal_frame_det]
  exact rowFrame_linearMap_det (pullbackAmbientDerivative m hm (p : Space))
    (pullbackAmbientMap m hm (p : Space)) (positiveUnitNormal m hm p) _ _


/-- The original whole-sphere motion starts at identity. Its actual final inverse
therefore preserves the outward S3 orientation, including every carrier point. -/
theorem pullbackStandardFrame_det_pos (x : Space) :
    0 < (pullbackStandardFrame m hm x).det := by
  have hslice : ambientSlice (originalSphereMotion m hm).symm 1 = pullbackAmbientMap m hm := by
    funext y
    rfl
  have hframe : outwardFrame (originalSphereMotion m hm).symm 1 x =
      pullbackStandardFrame m hm x := by
    unfold outwardFrame pullbackStandardFrame
    rw [hslice]
    rfl
  rw [← hframe]
  exact outwardFrame_det_pos (originalSphereMotion m hm).symm 1 x

/-- The actual positive-time normal velocity is positive relative to the
literal actual target Seifert orientation and outward ambient S3 orientation. -/
theorem targetChartNormalFrame_det_pos
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) NativeHalfSpace)
    (p : PositiveCarrier m hm)
    (he : e ∈ (DoubleTwistSeifertGenusUpper.actualSurface m hm).core.orientation.charts)
    (hp : p ∈ e.source) : 0 < (targetChartNormalFrame m hm e p).det := by
  rw [targetChartNormalFrame_det]
  exact mul_pos (pullbackStandardFrame_det_pos m hm (p : Space))
    (positiveCoorientedAtlas_density_pos m hm e p he hp)

/-- At every actual point a chart of the exact target surface orientation
makes the actual positive-time velocity an outward-positive four-frame. -/
theorem targetNormalOffset_positive_coorientation (p : PositiveCarrier m hm) :
    ∃ e ∈ (DoubleTwistSeifertGenusUpper.actualSurface m hm).core.orientation.charts,
      p ∈ e.source ∧ 0 < (targetChartNormalFrame m hm e p).det := by
  obtain ⟨e, he, hp⟩ := positiveCoorientedAtlas_covers m hm p
  exact ⟨e, he, hp, targetChartNormalFrame_det_pos m hm e p he hp⟩

/-- Literal inverse coordinates of the released oriented sphere chart. -/
def orientedChartCoordinates (w : S3) : Space :=
  OrientedSphereChart.targetCoordinates.symm ((stereographic' 3 SphereChart.northPole) w)

@[simp] theorem orientedChartCoordinates_embedding (x : Space) :
    orientedChartCoordinates (OrientedSphereChart.embedding x) = x := by
  unfold orientedChartCoordinates
  rw [OrientedSphereChart.embedding_apply, OrientedSphereChart.chartMap_stereographic]
  rw [(stereographic' 3 SphereChart.northPole).right_inv (by simp)]
  exact OrientedSphereChart.targetCoordinates.symm_apply_apply x

/-- Actual inverse of mirror, whole-sphere pullback, and the released chart. -/
def targetRawCoordinates (w : S3) : Space :=
  orientedChartCoordinates ((originalSphereMotion m hm).final
    (TwoTermRationalNumerator.spherePlaneMirror.symm w))

@[simp] theorem targetRawCoordinates_offset (ε : ℝ) (p : PositiveCarrier m hm) :
    targetRawCoordinates m hm (targetNormalOffset m hm ε p) =
      rawNormalOffset m hm (-ε) p := by
  unfold targetRawCoordinates targetNormalOffset
  rw [TwoTermRationalNumerator.spherePlaneMirror.symm_apply_apply,
    (originalSphereMotion m hm).final.apply_symm_apply, orientedChartCoordinates_embedding]

/-- A genuine chart readout calibrated by the actual generated normal slope.
The leading minus follows the target's reversed raw time and reflection. -/
def targetSignedChartReadout (a : PositiveAtlasIndex m hm)
    (p : PositiveCarrier m hm) (w : S3) : ℝ :=
  -(TargetPushOffSeparation.chartNormalSlope m hm a 0 p) *
    (positiveAmbientChart m hm a (targetRawCoordinates m hm w)) 0

/-- The value along the actual target curve is computed, not an input certificate. -/
theorem targetSignedChartReadout_offset (a : PositiveAtlasIndex m hm)
    (p q : PositiveCarrier m hm) (ε : ℝ) :
    targetSignedChartReadout m hm a p (targetNormalOffset m hm ε q) =
      -(TargetPushOffSeparation.chartNormalSlope m hm a 0 p) *
        TargetPushOffSeparation.chartNormalReadout m hm a (-ε) q := by
  unfold targetSignedChartReadout
  rw [targetRawCoordinates_offset]
  rfl

theorem targetSignedChartReadout_surface_zero (a : PositiveAtlasIndex m hm)
    (p q : PositiveCarrier m hm) (hq : (q : Space) ∈ positiveWorldOpen m hm a) :
    targetSignedChartReadout m hm a p ((targetSeifertSurface m hm).embedding q) = 0 := by
  rw [← targetNormalOffset_zero m hm q, targetSignedChartReadout_offset]
  have hfirst : TargetPushOffSeparation.chartNormalReadout m hm a 0 q = 0 := by
    simpa only [TargetPushOffSeparation.chartNormalReadout, rawNormalOffset_zero] using
      (((positiveAmbientChart_spec m hm a).2.2 _ hq).mp q.property).1
  simp only [neg_zero, hfirst, mul_zero]

/-- Actual positive-time readout derivative is the square of a nonzero
actual normal slope. -/
theorem targetSignedChartReadout_hasDerivAt (a : PositiveAtlasIndex m hm)
    (p : PositiveCarrier m hm) (hp : (p : Space) ∈ positiveWorldOpen m hm a) :
    HasDerivAt (fun ε : ℝ => targetSignedChartReadout m hm a p
      (targetNormalOffset m hm ε p))
      ((TargetPushOffSeparation.chartNormalSlope m hm a 0 p)^2) 0 := by
  let c := TargetPushOffSeparation.chartNormalSlope m hm a 0 p
  have hread := TargetPushOffSeparation.chartNormalReadout_hasDerivAt m hm a 0 p
    (by simpa only [rawNormalOffset_zero] using hp)
  have hread' : HasDerivAt (fun t : ℝ =>
      TargetPushOffSeparation.chartNormalReadout m hm a t p) c ((-id) 0) := by
    simpa only [Pi.neg_apply, id_eq, neg_zero, c] using hread
  have hcomp : HasDerivAt (fun ε : ℝ =>
      TargetPushOffSeparation.chartNormalReadout m hm a (-ε) p) (-c) 0 := by
    simpa only [Function.comp_def, c, Pi.neg_apply, id_eq, neg_zero, mul_neg, mul_one] using
      hread'.comp 0 (hasDerivAt_id (0 : ℝ)).neg
  have hmult := hcomp.const_mul (-c)
  have hfun : (fun ε : ℝ => targetSignedChartReadout m hm a p
      (targetNormalOffset m hm ε p)) = (fun ε : ℝ =>
        -c * TargetPushOffSeparation.chartNormalReadout m hm a (-ε) p) := by
    funext ε
    exact targetSignedChartReadout_offset m hm a p p ε
  rw [hfun]
  convert! hmult using 1; simp only [c]; ring

/-- Every actual carrier point has a positive-time interval whose target
curve lies on this calibrated positive chart side. -/
theorem targetNormalOffset_positive_chart_side (a : PositiveAtlasIndex m hm)
    (p : PositiveCarrier m hm) (hp : (p : Space) ∈ positiveWorldOpen m hm a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo 0 δ,
      0 < targetSignedChartReadout m hm a p (targetNormalOffset m hm ε p) := by
  let f : ℝ → ℝ := fun ε => targetSignedChartReadout m hm a p
    (targetNormalOffset m hm ε p)
  have hder := targetSignedChartReadout_hasDerivAt m hm a p hp
  have hc : TargetPushOffSeparation.chartNormalSlope m hm a 0 p ≠ 0 := by
    simpa only [TargetPushOffSeparation.chartNormalSlope, rawNormalOffset_zero] using
      TargetPushOffSeparation.ambientChart_normal_derivative_ne_zero m hm a p hp
  have hpos : 0 < (TargetPushOffSeparation.chartNormalSlope m hm a 0 p)^2 := sq_pos_of_ne_zero hc
  have hzero : f 0 = 0 := by
    change targetSignedChartReadout m hm a p (targetNormalOffset m hm 0 p) = 0
    rw [targetNormalOffset_zero]
    exact targetSignedChartReadout_surface_zero m hm a p p hp
  have hlim := hder.tendsto_slope_zero_right
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < f ε := by
    filter_upwards [hlim.eventually (eventually_gt_nhds hpos), self_mem_nhdsWithin] with ε hε hεpos
    have hquot : 0 < ε⁻¹ * f ε := by
      simpa only [f, zero_add, hzero, sub_zero, smul_eq_mul] using hε
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hεpos)).mp hquot
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  exact ⟨δ, hδ, fun ε hε => hsub hε⟩

/-- The actual positive normal curve has both an outward-positive frame and
positive chart-side values, and a small time interval avoids the entire same
actual target surface. No disjointness or orientation certificate is an input. -/
theorem targetNormalOffset_positive_push_off (p : PositiveCarrier m hm) :
    ∃ e ∈ (DoubleTwistSeifertGenusUpper.actualSurface m hm).core.orientation.charts,
      p ∈ e.source ∧ 0 < (targetChartNormalFrame m hm e p).det ∧
      ∃ a : PositiveAtlasIndex m hm, (p : Space) ∈ positiveWorldOpen m hm a ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ TargetPushOffSeparation.separationWidth m hm ∧
          ∀ ε ∈ Ioo 0 δ,
            0 < targetSignedChartReadout m hm a p (targetNormalOffset m hm ε p) ∧
            ∀ q : PositiveCarrier m hm,
              targetNormalOffset m hm ε p ≠ (targetSeifertSurface m hm).embedding q := by
  obtain ⟨e, he, hp, hframe⟩ := targetNormalOffset_positive_coorientation m hm p
  let a := positiveSelectedIndex m hm p
  have hsource : (p : Space) ∈ positiveWorldOpen m hm a :=
    positiveSelectedIndex_mem_worldOpen m hm p
  obtain ⟨δ, hδ, hside⟩ := targetNormalOffset_positive_chart_side m hm a p hsource
  let width := TargetPushOffSeparation.separationWidth m hm
  have hwidth : 0 < width := TargetPushOffSeparation.separationWidth_pos m hm
  refine ⟨e, he, hp, hframe, a, hsource, min δ width, lt_min hδ hwidth,
    min_le_right _ _, ?_⟩
  intro ε hε
  refine ⟨hside ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩, ?_⟩
  intro q
  exact TargetPushOffSeparation.targetNormalOffset_separated_from_surface m hm ε
    (by simpa only [abs_of_pos hε.1] using lt_of_lt_of_le hε.2 (min_le_right δ width))
    (ne_of_gt hε.1) p q

end KnotHolonomy.Handoff20261011.TargetPositivePushOffOrientation