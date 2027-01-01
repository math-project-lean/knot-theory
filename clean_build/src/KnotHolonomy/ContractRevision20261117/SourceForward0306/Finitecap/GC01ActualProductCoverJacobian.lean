import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NativeCoverJacobianChain
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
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

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapLocalNativeTube SourceActualCapNormalCharts

/-- SAME original source projection dictionary and its normal determinant.
The original full chart and tube, actual n, and normal coordinate are bound;
no arbitrary replacement power map or source orientation is an input. -/
theorem actualOriginalProjection_offAxisJacobian (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapSurface x) (a : CapFullChartDomain x d p) (ha : a.2.val ≠ 0) :
    capBranchedProjection x d n (capFullChartMap x d n p a) =
      capLocalNativeTube x d p (capFullLocalProductCover x d n p a) ∧
    (capFullLocalProductCover x d n p a).1 = a.1 ∧
    (capFullLocalProductCover x d n p a).2.val = coverMap n a.2.val ∧
    (fderiv ℝ (coverMap n) a.2.val).toLinearMap.det = (n : ℝ) ∧
    0 < (fderiv ℝ (coverMap n) a.2.val).toLinearMap.det :=
  ⟨capBranchedProjection_chart x d n p a,rfl,rfl,
    originalCover_det_off_axis n a.2.val ha,originalCover_det_positive n hn a.2.val ha⟩

/-- Concrete actual base model: original two-dimensional cap chart tangent
coordinates times the unchanged normal E2. -/
theorem actualCapProductCoordinate_det (n : ℕ)
    (u : KnotHolonomy.Geometry.SurfaceLocalGeometry.Plane) (z : E2) (hz : z ≠ 0) :
    (fderiv ℝ (fun q : KnotHolonomy.Geometry.SurfaceLocalGeometry.Plane × E2 =>
      (q.1,coverMap n q.2)) (u,z)).toLinearMap.det = (n : ℝ) :=
  originalProductCover_det n u z hz

#print axioms originalProductCover_hasFDerivAt
#print axioms originalProductCover_det
#print axioms actualOriginalProjection_offAxisJacobian
#print axioms actualCapProductCoordinate_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
