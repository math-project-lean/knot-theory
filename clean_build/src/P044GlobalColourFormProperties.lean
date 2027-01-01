import P044GlobalColourSurface

/-! The actual global colour scalar is an alternating imaginary two-form;
its prescribed Chern normalization is a real alternating two-form.
These are properties of the same native construction, before any late a. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044GlobalColour
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020 NativeCoverCoefficientCurvature
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P044NativeSurface P044SurfaceExtension P044Recovery P044NativeScalar
open GP031045V2 GP031050
attribute [local instance] quotientTopology
local instance : NormedAddCommGroup (AdjointModel →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
local notation "V2" => EuclideanSpace ℝ (Fin 2)

theorem recovered_diagonal_zero (B : CoverCoefficients) (z : Model 4)
    (v : Fin 2 → Model 4) (hv : v 0 = v 1) : recoveredCoverTensor B z v = 0 := by
  rw [recoveredCoverTensor_apply, hv, coverOperatorCurvature_self]
  exact NativeAdjointCurvatureRecovery.curvatureRecovery.map_zero

theorem native_diagonal_zero (p : Completion.Surface d.disk) (v : Fin 2 → V2)
    (hv : v 0 = v 1) : nativeOriginalSurfaceCurvature x d n S hS p v = 0 := by
  rw [nativeOriginalSurfaceCurvature_apply]
  change modelMatrixZeroZeroCLM
    (recoveredCoverTensor (referenceCoverCoefficients S hS p)
      (surfaceCoordinate x d n S p p)
      (fun i => surfaceCoordinateDerivative x d n S p p (v i))) = 0
  have hzero := recovered_diagonal_zero (referenceCoverCoefficients S hS p)
    (surfaceCoordinate x d n S p p)
    (fun i => surfaceCoordinateDerivative x d n S p p (v i))
    (congrArg (surfaceCoordinateDerivative x d n S p p) hv)
  rw [hzero]
  exact modelMatrixZeroZeroCLM.map_zero

theorem native_pure_imaginary (p : Completion.Surface d.disk) (v : Fin 2 → V2) :
    (nativeOriginalSurfaceCurvature x d n S hS p v).re = 0 := by
  rw [nativeOriginalSurfaceCurvature_apply, modelMatrix_zero_zero]
  simp

theorem Omega_cp_diagonal_zero (y : Sigma x d n S) (v : Fin 2 → V2)
    (hv : v 0 = v 1) : Omega_cp x d n S hS y v = 0 := by
  classical
  unfold Omega_cp P044SurfaceExtension.extend
  split_ifs with hy
  · change -(nativeOriginalSurfaceCurvature x d n S hS (Classical.choose hy).val
      (fun i => surfaceSubtypeDerivative x d n S (Classical.choose hy)
        ((retainedTangentEquiv x d n S (Classical.choose hy)).symm (v i)))) = 0
    apply neg_eq_zero.mpr
    apply native_diagonal_zero x d n S hS
    rw [hv]
  · exact ContinuousMultilinearMap.zero_apply _

theorem Omega_cp_pure_imaginary (y : Sigma x d n S) (v : Fin 2 → V2) :
    (Omega_cp x d n S hS y v).re = 0 := by
  classical
  unfold Omega_cp P044SurfaceExtension.extend
  split_ifs with hy
  · change (-(nativeOriginalSurfaceCurvature x d n S hS (Classical.choose hy).val
      (fun i => surfaceSubtypeDerivative x d n S (Classical.choose hy)
        ((retainedTangentEquiv x d n S (Classical.choose hy)).symm (v i))))).re = 0
    rw [Complex.neg_re, native_pure_imaginary, neg_zero]
  · simp

/-- Actual alternating-law certificate for the unchanged global Chern form. -/
theorem c_form_diagonal_zero (y : Sigma x d n S) (v : Fin 2 → V2)
    (hv : v 0 = v 1) : c_form x d n S hS y v = 0 := by
  rw [normalization, Omega_cp_diagonal_zero x d n S hS y v hv]
  simp

/-- The same normalized global Chern form is real-valued. -/
theorem c_form_real (y : Sigma x d n S) (v : Fin 2 → V2) :
    (c_form x d n S hS y v).im = 0 := by
  rw [normalization]
  have hden : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by simp
  rw [hden, Complex.div_ofReal_im]
  simp [Complex.mul_im, Omega_cp_pure_imaginary x d n S hS y v]

#print axioms c_form_diagonal_zero
#print axioms c_form_real
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044GlobalColour
