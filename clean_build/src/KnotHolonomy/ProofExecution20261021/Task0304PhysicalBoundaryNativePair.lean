import KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertBoundaryChart
import KnotHolonomy.Geometry.SurfaceOuterCollarField
import KnotHolonomy.Geometry.SurfaceNativeDiskRecognition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

noncomputable section

universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304PhysicalBoundaryNativePair

open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceNativeDiskRecognition SurfaceOuterCollarField
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open Task0304PhysicalCompactSeifertBundle Task0304PhysicalSeifertBoundaryChart
open Manifold
open scoped Manifold ContDiff

private theorem real_covector_pair {V : Type u} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] ℝ) (theta W : V)
    (htheta : theta ≠ 0) (hzero : L theta = 0) (hpos : 0 < L W) :
    LinearIndependent ℝ ![theta, W] := by
  rw [linearIndependent_fin2]
  change W ≠ 0 ∧ ∀ a : ℝ, a • W ≠ theta
  constructor
  · intro hW
    apply ne_of_gt hpos
    rw [hW, map_zero]
  · intro a ha
    have hL := congrArg L ha
    rw [map_smul, hzero, smul_eq_mul] at hL
    have ha0 : a = 0 :=
      (mul_eq_zero.mp hL).resolve_right (ne_of_gt hpos)
    apply htheta
    rw [ha0, zero_smul] at ha
    exact ha.symm

theorem physical_boundary_native_pair (m : ℕ) (hm : 0 < m) (z : Circle) :
  letI := positiveChartedSpace m hm
  letI := positive_isManifold m hm
  let SF := physicalPositiveSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let p := positiveBoundaryCircle m hm z
  let WF := normalizedInwardField fF bcF p
  ∃ theta : TangentSpace boundaryModel p,
    mvfderiv boundaryModel (Subtype.val : PositiveCarrier m hm → Space) p theta =
      boundaryAngularTangent m hm z ∧
    LinearIndependent ℝ ![theta, WF] := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  let SF := physicalPositiveSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let p : PositiveCarrier m hm := positiveBoundaryCircle m hm z
  let WF : TangentSpace boundaryModel p := normalizedInwardField fF bcF p
  change ∃ theta : TangentSpace boundaryModel p,
    mvfderiv boundaryModel (Subtype.val : PositiveCarrier m hm → Space) p theta =
      boundaryAngularTangent m hm z ∧ LinearIndependent ℝ ![theta, WF]
  obtain ⟨a, theta, hsource, hmax, hJ, hzero⟩ :=
    physical_boundary_native_angular_data m hm z
  have hb : boundaryModel.IsBoundaryPoint p := by
    change p ∈ boundaryModel.boundary (PositiveCarrier m hm)
    rw [← positiveBoundaryCircle_range m hm]
    exact ⟨z, rfl⟩
  have hWpos :
      0 < (mvfderiv boundaryModel ((positiveNativeChart m hm a).extend boundaryModel)
        p WF) 0 :=
    normalizedInwardField_chart_normal_pos fF bcF
      (positiveNativeChart m hm a) hmax hsource hb
  have htheta : theta ≠ 0 := by
    intro ht
    apply boundaryAngularTangent_ne_zero m hm z
    rw [← hJ, ht, map_zero]
  let D : TangentSpace boundaryModel p →L[ℝ] Plane :=
    mvfderiv boundaryModel ((positiveNativeChart m hm a).extend boundaryModel) p
  let L : TangentSpace boundaryModel p →ₗ[ℝ] ℝ :=
    (normalCoordinate.comp D).toLinearMap
  have hLzero : L theta = 0 := by
    change (D theta) 0 = 0
    exact hzero
  have hLpos : 0 < L WF := by
    change 0 < (D WF) 0
    exact hWpos
  exact ⟨theta, hJ, real_covector_pair L theta WF htheta hLzero hLpos⟩

end KnotHolonomy.ProofExecution20261021.Task0304PhysicalBoundaryNativePair

end
