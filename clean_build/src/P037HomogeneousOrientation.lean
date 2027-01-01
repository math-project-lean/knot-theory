import Incoming909ActualJacobian
import P015IncomingBoundaryOrientation

/-! The actual homogeneous branched cover has the original positive
normal-first boundary volume factor n on its regular locus. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
open Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingBallNative001 SourceActualIncomingCoverDerivative001

theorem homogeneous_radial_derivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (y : E) (hf : DifferentiableAt ℝ f y)
    (homogeneous : ∀ r : ℝ, 0 ≤ r → f (r • y) = r • f y) :
    fderiv ℝ f y y = f y := by
  have hc : HasDerivAt (fun r : ℝ => f (r • y)) (fderiv ℝ f y y) 1 := by
    have hf' : HasFDerivAt f (fderiv ℝ f y) ((1 : ℝ) • y) := by
      simpa only [one_smul] using hf.hasFDerivAt
    simpa only [Function.comp_def,id_eq,one_smul] using
      hf'.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const y)
  have he : (fun r : ℝ => f (r • y)) =ᶠ[𝓝 1] (fun r => r • f y) := by
    filter_upwards [eventually_gt_nhds (show (0:ℝ)<1 by norm_num)] with r hr
    exact homogeneous r hr.le
  have hl : HasDerivAt (fun r : ℝ => r • f y) (f y) 1 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const (f y)
  exact hc.unique (hl.congr_of_eventuallyEq he)

theorem incomingCover_differentiable (n : ℕ) (y : E4)
    (hy : unknotNormalReadout y ≠ 0) : DifferentiableAt ℝ (incomingNativeCover n) y := by
  have hc : incomingNormalCoordinate y ≠ 0 := by
    change Complex.orthonormalBasisOneI.repr.symm (unknotNormalReadout y) ≠ 0
    intro h
    apply hy
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    exact h.trans (map_zero _).symm
  exact (incomingNativeCover_hasFDerivAt n y hc).differentiableAt

theorem incomingCover_radial_derivative (n : ℕ) (y : E4)
    (hy : unknotNormalReadout y ≠ 0) :
    fderiv ℝ (incomingNativeCover n) y y = incomingNativeCover n y :=
  homogeneous_radial_derivative (incomingNativeCover n) y
    (incomingCover_differentiable n y hy)
    (fun r hr => incomingNativeCover_nonneg_smul n r hr y)

theorem physicalFourVolume_linear_map (L : E4 →L[ℝ] E4) (v : Fin 4 → E4) :
    physicalFourVolume (fun j => L (v j)) = L.toLinearMap.det * physicalFourVolume v := by
  let A := physicalFourVolume
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hA := AlternatingMap.eq_smul_basis_det b A.toAlternatingMap
  have h1 := congrArg (fun T : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ => T (L.toLinearMap ∘ v)) hA
  have h2 := congrArg (fun T : E4 [⋀^Fin 4]→ₗ[ℝ] ℝ => T v) hA
  change A (fun j => L (v j)) = A b * b.det (L.toLinearMap ∘ v) at h1
  change A v = A b * b.det v at h2
  change A (fun j => L (v j)) = L.toLinearMap.det * A v
  rw [h1,h2,Module.Basis.det_comp]
  ring

theorem incomingCover_normalFirst_volume (n : ℕ) (y : E4)
    (hy : unknotNormalReadout y ≠ 0) (v : Fin 3 → E4) :
    physicalFourVolume (Fin.cons (incomingNativeCover n y)
      (fun j => fderiv ℝ (incomingNativeCover n) y (v j))) =
      (n : ℝ) * physicalFourVolume (Fin.cons y v) := by
  have he : (Fin.cons (incomingNativeCover n y)
      (fun j => fderiv ℝ (incomingNativeCover n) y (v j))) =
      (fun j : Fin 4 => fderiv ℝ (incomingNativeCover n) y ((Fin.cons y v : Fin 4 → E4) j)) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact (incomingCover_radial_derivative n y hy).symm
    · rfl
  rw [he,physicalFourVolume_linear_map,incoming909_actual_cover_det n y hy]

#print axioms incomingCover_radial_derivative
#print axioms incomingCover_normalFirst_volume
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
