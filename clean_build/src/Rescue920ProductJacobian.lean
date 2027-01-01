import Rescue920CoverJacobian
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Rescue920.Native909
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

/-- Actual off-axis product differential, retaining the base factor. -/
theorem originalProductCover_hasFDerivAt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (u : V) (z : E2) (hz : z ≠ 0) :
    HasFDerivAt (fun q : V × E2 => (q.1,coverMap n q.2))
      ((ContinuousLinearMap.id ℝ V).prodMap (fderiv ℝ (coverMap n) z)) (u,z) := by
  have hq := ((coverMap_contDiffAt n hz).differentiableAt (by norm_num)).hasFDerivAt
  exact HasFDerivAt.prodMap (u,z) (hasFDerivAt_id u) hq

theorem originalProductCover_det {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n : ℕ) (u : V) (z : E2) (hz : z ≠ 0) :
    (fderiv ℝ (fun q : V × E2 => (q.1,coverMap n q.2)) (u,z)).toLinearMap.det = (n : ℝ) := by
  rw [(originalProductCover_hasFDerivAt n u z hz).fderiv]
  change ((LinearMap.id : V →ₗ[ℝ] V).prodMap (fderiv ℝ (coverMap n) z).toLinearMap).det = _
  rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul,originalCover_det_off_axis n z hz]


end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Rescue920.Native909
