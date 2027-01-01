import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualNativeTransitionTangent
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapAxisCoverCompatibility
open KnotHolonomy.Geometry.SurfaceLocalGeometry

theorem actualRawProductCover_tangent (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) (ha : a.2.val ≠ 0) :
    mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p => (b.1.val,coverMap n b.2.val)) a =
      (ContinuousLinearMap.id ℝ E2).prodMap (fderiv ℝ (coverMap n) a.2.val) := by
  have hb : ContMDiff boundaryModel boundaryModel ∞
      (Subtype.val : capSmoothSurfaceOpen x d p → CapSurface x) := contMDiff_subtype_val
  have hz : ContMDiff (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2) ∞
      (Subtype.val : capSmoothNormalDisk x d → E2) := contMDiff_subtype_val
  have hq := ((coverMap_contDiffAt n ha).differentiableAt (by simp)).hasFDerivAt
  have hc := hq.hasMFDerivAt.comp a.2
    ((hz a.2).mdifferentiableAt (by simp)).hasMFDerivAt
  have hce : mfderiv (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2)
      (fun z : capSmoothNormalDisk x d => coverMap n z.val) a.2 =
      fderiv ℝ (coverMap n) a.2.val := by
    have hec : mfderiv (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2)
        (fun z : capSmoothNormalDisk x d => coverMap n z.val) a.2 =
        (fderiv ℝ (coverMap n) a.2.val).comp
          (mfderiv (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2)
            (Subtype.val : capSmoothNormalDisk x d → E2) a.2) := hc.mfderiv
    rw [actualCapNormalRestriction_mfderiv] at hec
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L => L v) hec
  have hh := ((hb a.1).mdifferentiableAt (by simp)).hasMFDerivAt.prodMap hc
  have he := hh.mfderiv
  change mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p => (b.1.val,coverMap n b.2.val)) a =
      (mfderiv boundaryModel boundaryModel
        (Subtype.val : capSmoothSurfaceOpen x d p → CapSurface x) a.1).prodMap
      (mfderiv (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2)
        (fun z : capSmoothNormalDisk x d => coverMap n z.val) a.2) at he
  rw [actualCapSurfaceRestriction_mfderiv,hce] at he
  exact he

theorem actualFullProductCover_tangent (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) (ha : a.2.val ≠ 0) :
    mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        (capFullLocalProductCover x d n p b : CapSmoothFullDomain x d p)) a =
      (ContinuousLinearMap.id ℝ E2).prodMap (fderiv ℝ (coverMap n) a.2.val) := by
  have hq0 : ContMDiffAt NativeCapProductModel NativeCapProductModel ∞
      (fun b : CapSmoothFullDomain x d p =>
        (capFullLocalProductCover x d n p b : CapSmoothFullDomain x d p)) a :=
    capFullLocalProductCover_smoothAt x d n p a ha
  have hq := hq0.mdifferentiableAt (by simp)
  have hr := (actualNativeRawRestriction_smooth x d p
    (capFullLocalProductCover x d n p a)).mdifferentiableAt (by simp)
  have hc := hr.hasMFDerivAt.comp a hq.hasMFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  have hchain := congrArg (fun L => L v) hc.mfderiv
  have hraw := congrArg (fun L => L v) (actualRawProductCover_tangent x d n p a ha)
  have hrid := congrArg
    (fun L => L ((mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        (capFullLocalProductCover x d n p b : CapSmoothFullDomain x d p)) a) v))
    (actualNativeRawRestriction_tangent x d p
      (capFullLocalProductCover x d n p a : CapSmoothFullDomain x d p))
  exact hrid.symm.trans (hchain.symm.trans hraw)

theorem actualFullProductCover_tangent_det (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) (ha : a.2.val ≠ 0) :
    (mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        (capFullLocalProductCover x d n p b : CapSmoothFullDomain x d p)) a).toLinearMap.det = (n : ℝ) := by
  have he := congrArg (fun L : (E2 × E2) →L[ℝ] (E2 × E2) => L.toLinearMap.det)
    (actualFullProductCover_tangent x d n p a ha)
  apply he.trans
  change ((LinearMap.id : E2 →ₗ[ℝ] E2).prodMap
    (fderiv ℝ (coverMap n) a.2.val).toLinearMap).det = _
  rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul,
    originalCover_det_off_axis n a.2.val ha]

#print axioms actualFullProductCover_tangent
#print axioms actualFullProductCover_tangent_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
