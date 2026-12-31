import KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
import KnotHolonomy.Geometry.SurfaceGenus
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304PhysicalOutwardFirstBoundary
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Family DoubleTwistSeifertPositiveBandSurface

private theorem inclusion_mvfderiv_injective
    (m : ℕ) (hm : 0 < m) (p : PositiveCarrier m hm) :
    letI := positiveChartedSpace m hm
    letI := positive_isManifold m hm
    Function.Injective
      (mvfderiv boundaryModel (Subtype.val : PositiveCarrier m hm → Space) p) := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  have hJ : Function.Injective
      (mfderiv boundaryModel 𝓘(ℝ, Space)
        (Subtype.val : PositiveCarrier m hm → Space) p) :=
    (positiveInclusion_isImmersionOfComplement m hm).mfderiv_injective (by simp) p
  intro a b hab
  apply hJ
  apply (NormedSpace.fromTangentSpace (p : Space)).injective
  exact hab

private theorem angular_curve_native_velocity
    {X : Type u} [TopologicalSpace X] [ChartedSpace HalfPlane X]
    [IsManifold boundaryModel ∞ X]
    (beta : Circle → X) (j : X → Space) (g : X → Plane)
    (hbeta : ContMDiff (𝓡 1) boundaryModel ∞ beta)
    (hj : ContMDiff boundaryModel 𝓘(ℝ, Space) ∞ j) (z : Circle)
    (hg : MDifferentiableAt boundaryModel 𝓘(ℝ, Plane) g (beta z)) :
    ∃ v : TangentSpace boundaryModel (beta z),
      mvfderiv boundaryModel j (beta z) v =
        deriv (fun t : ℝ => j (beta (z * Circle.exp t))) 0 ∧
      mvfderiv boundaryModel g (beta z) v =
        deriv (fun t : ℝ => g (beta (z * Circle.exp t))) 0 := by
  let c : ℝ → X := fun t => beta (z * Circle.exp t)
  have hc : ContMDiff 𝓘(ℝ, ℝ) boundaryModel ∞ c :=
    hbeta.comp (contMDiff_const.mul contMDiff_circleExp)
  have hzero : c 0 = beta z := by
    simp only [c, Circle.exp_zero, mul_one]
  let t0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
  let v : TangentSpace boundaryModel (beta z) :=
    mfderiv 𝓘(ℝ, ℝ) boundaryModel c 0 t0
  have hcD := hc.mdifferentiableAt (x := (0 : ℝ)) (by simp)
  have hjD := hj.mdifferentiableAt (x := beta z) (by simp)
  refine ⟨v, ?_, ?_⟩
  · have hchain := mvfderiv_comp_apply_of_eq (0 : ℝ) hjD hcD hzero t0
    simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, t0, v,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      Function.comp_def, c, deriv] using hchain.symm
  · have hchain := mvfderiv_comp_apply_of_eq (0 : ℝ) hg hcD hzero t0
    simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, t0, v,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      Function.comp_def, c, deriv] using hchain.symm

private theorem angular_deriv_eq_native
    {X : Type u} [TopologicalSpace X] [ChartedSpace HalfPlane X]
    [IsManifold boundaryModel ∞ X]
    (beta : Circle → X) (j : X → Space) (g : X → Plane)
    (hbeta : ContMDiff (𝓡 1) boundaryModel ∞ beta)
    (hj : ContMDiff boundaryModel 𝓘(ℝ, Space) ∞ j) (z : Circle)
    (hg : MDifferentiableAt boundaryModel 𝓘(ℝ, Plane) g (beta z))
    (hJ : Function.Injective (mvfderiv boundaryModel j (beta z)))
    (tau : TangentSpace boundaryModel (beta z))
    (hTau : mvfderiv boundaryModel j (beta z) tau =
      deriv (fun t : ℝ => j (beta (z * Circle.exp t))) 0) :
    deriv (fun t : ℝ => g (beta (z * Circle.exp t))) 0 =
      mvfderiv boundaryModel g (beta z) tau := by
  obtain ⟨v, hJv, hGv⟩ := angular_curve_native_velocity beta j g hbeta hj z hg
  have hv : v = tau := hJ (hJv.trans hTau.symm)
  exact hGv.symm.trans (congrArg (mvfderiv boundaryModel g (beta z)) hv)

private theorem written_tangent_eq_native
    (m : ℕ) (hm : 0 < m)
    (e : OpenPartialHomeomorph (PositiveCarrier m hm) HalfPlane) (z : Circle) :
    letI := positiveChartedSpace m hm
    letI := positive_isManifold m hm
    ∀ (tau : TangentSpace boundaryModel (positiveBoundaryCircle m hm z)),
      e ∈ (positiveCoorientedAtlas m hm).charts →
      positiveBoundaryCircle m hm z ∈ e.source →
      mvfderiv boundaryModel (Subtype.val : PositiveCarrier m hm → Space)
        (positiveBoundaryCircle m hm z) tau = boundaryAngularTangent m hm z →
      SurfaceGenus.boundaryWrittenTangent e (positiveBoundaryCircle m hm) z =
        mvfderiv boundaryModel (e.extend boundaryModel)
          (positiveBoundaryCircle m hm z) tau := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  intro tau he hp hTau
  have heInf : e ∈ IsManifold.maximalAtlas boundaryModel ∞ (PositiveCarrier m hm) :=
    (positiveCoorientedAtlas m hm).smooth he
  have hg : MDifferentiableAt boundaryModel 𝓘(ℝ, Plane)
      (e.extend boundaryModel) (positiveBoundaryCircle m hm z) :=
    (e.contMDiffAt_extend heInf hp).mdifferentiableAt (by simp)
  have hTauCurve :
      mvfderiv boundaryModel (Subtype.val : PositiveCarrier m hm → Space)
        (positiveBoundaryCircle m hm z) tau =
      deriv (fun t : ℝ => (Subtype.val : PositiveCarrier m hm → Space)
        (positiveBoundaryCircle m hm (z * Circle.exp t))) 0 := by
    change mvfderiv boundaryModel (Subtype.val : PositiveCarrier m hm → Space)
      (positiveBoundaryCircle m hm z) tau = boundaryAngularTangent m hm z
    exact hTau
  change deriv (fun t : ℝ => (e.extend boundaryModel)
      (positiveBoundaryCircle m hm (z * Circle.exp t))) 0 =
    mvfderiv boundaryModel (e.extend boundaryModel)
      (positiveBoundaryCircle m hm z) tau
  exact angular_deriv_eq_native (positiveBoundaryCircle m hm)
    (Subtype.val : PositiveCarrier m hm → Space) (e.extend boundaryModel)
    (positiveBoundaryCircle_contMDiff m hm) (positiveInclusion_contMDiff m hm) z hg
    (inclusion_mvfderiv_injective m hm (positiveBoundaryCircle m hm z)) tau hTauCurve

private theorem outward_first_det
    {X : Type u} [TopologicalSpace X] [ChartedSpace HalfPlane X]
    (e : OpenPartialHomeomorph X HalfPlane) (b : Circle → X) (z : Circle) :
    LinearMap.det (SurfaceGenus.outwardFirstFrame e b z).toLinearMap =
      -(SurfaceGenus.boundaryWrittenTangent e b z) 1 := by
  rw [det_eq_coordinate_formula]
  simp [SurfaceGenus.outwardFirstFrame, normalVector, tangentVector]

/-- The physical positive coorientation induces the literal original boundary clock. -/
theorem positive_native_outward_first_boundary (m : ℕ) (hm : 0 < m) :
  letI := positiveChartedSpace m hm
  letI := positive_isManifold m hm
  SurfaceGenus.OutwardFirstBoundaryOrientation
    (positiveCoorientedAtlas m hm) (positiveBoundaryCircle m hm) := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  intro z e he hp
  obtain ⟨tau, hTau, hNeg⟩ :=
    positiveCoorientedAtlas_originalAngular_negative m hm e z he hp
  have hWritten := written_tangent_eq_native m hm e z tau he hp hTau
  rw [outward_first_det, hWritten]
  exact neg_pos.mpr hNeg

end KnotHolonomy.ProofExecution20261021.Task0304PhysicalOutwardFirstBoundary
