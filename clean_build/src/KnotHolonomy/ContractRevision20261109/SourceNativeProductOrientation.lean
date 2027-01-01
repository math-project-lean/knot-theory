import KnotHolonomy.ContractRevision20261109.SourceNativeCoverOrientation
import KnotHolonomy.ContractRevision20261109.SourceCapFullDiskSmoothTransition
import KnotHolonomy.ContractRevision20261109.SourceCapHalfspaceModel

/-!
Actual signed differentials in the SAME surface/normal product carrier.
The true unbranched projection has determinant n, and the actual full-disk
chart transition has determinant one, including its branch axis. The
latter uses the internally proved locally constant original deck phase.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff Matrix
namespace KnotHolonomy.ContractRevision20261109.SourceNativeProductOrientation
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry.SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapNativeCoverTransition SourceCapFullDiskSmoothTransition
open SourceCapLocalChartOverlap SourceCapHalfspaceModel SourceNativeCoverOrientation

theorem nativeNormalRotation_coordinate_zero (a : ℂ) (v : E2) :
    nativeNormalRotation a v 0=a.re*v 0-a.im*v 1 := by
  have h := congrArg Complex.re (nativeNormalRotation_complex a v)
  simpa [normalComplexCLM_coordinates,Complex.mul_re] using h

theorem nativeNormalRotation_coordinate_one (a : ℂ) (v : E2) :
    nativeNormalRotation a v 1=a.re*v 1+a.im*v 0 := by
  have h := congrArg Complex.im (nativeNormalRotation_complex a v)
  simpa [normalComplexCLM_coordinates,Complex.mul_im] using h

theorem nativeNormalRotation_det (a : ℂ) :
    (nativeNormalRotation a).det=Complex.normSq a := by
  let u : E2 := EuclideanSpace.single 0 1
  let v : E2 := EuclideanSpace.single 1 1
  have h := normalFrameDet_map (nativeNormalRotation a) u v
  simp only [normalFrameDet_eq,sourceFrameDet,Matrix.det_fin_two,
    Matrix.cons_val_zero,Matrix.cons_val_one] at h
  rw [nativeNormalRotation_coordinate_zero,nativeNormalRotation_coordinate_one,
    nativeNormalRotation_coordinate_zero,nativeNormalRotation_coordinate_one] at h
  have h' : a.re*a.re+a.im*a.im=(nativeNormalRotation a).det := by
    simpa [u,v] using h
  simpa only [Complex.normSq_apply] using h'.symm

theorem nativeNormalRotation_det_one (a : ℂ) (ha : ‖a‖=1) :
    (nativeNormalRotation a).det=1 := by
  rw [nativeNormalRotation_det,Complex.normSq_eq_norm_sq,ha,one_pow]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capNativeProductProjection (n : ℕ) (a : CapSurface x × E2) : CapSurface x × E2 :=
  (a.1,coverMap n a.2)

theorem capNativeProductProjection_mfderiv (n : ℕ) (a : CapSurface x × E2)
    (ha : a.2≠0) :
    mfderiv NativeCapProductModel NativeCapProductModel (capNativeProductProjection x n) a=
      (ContinuousLinearMap.id ℝ (TangentSpace boundaryModel a.1)).prodMap
        (fderiv ℝ (coverMap n) a.2) := by
  change mfderiv NativeCapProductModel NativeCapProductModel
    (Prod.map (id : CapSurface x→CapSurface x) (coverMap n)) a=_
  rw [mfderiv_prodMap mdifferentiableAt_id
    ((coverMap_contDiffAt n ha).differentiableAt (by simp)).mdifferentiableAt,
    mfderiv_id,mfderiv_eq_fderiv]
  rfl

theorem capNativeProductProjection_det (n : ℕ) (a : CapSurface x × E2)
    (ha : a.2≠0) :
    (mfderiv NativeCapProductModel NativeCapProductModel (capNativeProductProjection x n) a).det=(n:ℝ) := by
  rw [capNativeProductProjection_mfderiv x n a ha]
  change LinearMap.det ((LinearMap.id : TangentSpace boundaryModel a.1→ₗ[ℝ]_).prodMap
    (fderiv ℝ (coverMap n) a.2).toLinearMap)=(n:ℝ)
  rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul]
  exact actualNativeCover_det_fderiv n a.2 ha

theorem capFullDiskTransition_mfderiv (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (a : CapSurface x × E2) (ha : a.1∈capLocalChartOverlap x d p q) :
    mfderiv NativeCapProductModel NativeCapProductModel
      (capFullDiskSmoothTransition x d n hn p q) a=
      (ContinuousLinearMap.id ℝ (TangentSpace boundaryModel a.1)).prodMap
        (nativeNormalRotation (capTransitionPhaseExtended x d n hn p q a.1)) := by
  let L := nativeNormalRotation (capTransitionPhaseExtended x d n hn p q a.1)
  have he : (capFullDiskSmoothTransition x d n hn p q : (CapSurface x × E2)→(CapSurface x × E2))
      =ᶠ[𝓝 a] Prod.map (id : CapSurface x→CapSurface x) L := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (capTransitionPhaseExtended_eventually_eq x d n hn p q a.1 ha)] with b hb
    apply Prod.ext
    · rfl
    · change nativeNormalRotation (capTransitionPhaseExtended x d n hn p q b.1) b.2=L b.2
      rw [hb]
  rw [he.mfderiv_eq]
  rw [mfderiv_prodMap mdifferentiableAt_id L.differentiableAt.mdifferentiableAt,
    mfderiv_id,mfderiv_eq_fderiv,L.fderiv]
  rfl

theorem capFullDiskTransition_det_one (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (a : CapSurface x × E2) (ha : a.1∈capLocalChartOverlap x d p q) :
    (mfderiv NativeCapProductModel NativeCapProductModel
      (capFullDiskSmoothTransition x d n hn p q) a).det=1 := by
  rw [capFullDiskTransition_mfderiv x d n hn p q a ha]
  change LinearMap.det ((LinearMap.id : TangentSpace boundaryModel a.1→ₗ[ℝ]_).prodMap
    (nativeNormalRotation (capTransitionPhaseExtended x d n hn p q a.1)).toLinearMap)=1
  rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul]
  exact nativeNormalRotation_det_one _ (capTransitionPhaseExtended_norm x d n hn p q a.1 ha)

#print axioms capNativeProductProjection_det
#print axioms capFullDiskTransition_det_one
end KnotHolonomy.ContractRevision20261109.SourceNativeProductOrientation
