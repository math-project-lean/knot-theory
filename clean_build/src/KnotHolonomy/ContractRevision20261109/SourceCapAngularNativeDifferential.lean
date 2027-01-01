import KnotHolonomy.ContractRevision20261109.SourceCapAngularLocalHomotopy

/-! The same angular inverse readout in the ACTUAL positive native frame.
The varying base point contributes no extra normal derivative at the axis,
because its normal coordinate is zero there. No finite monodromy value is
introduced by this calculation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapAngularNativeDifferential
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapPositiveNormalCoordinates SourceActualCapLocalNativeTube
open SourceActualCurtainNormalRibbon SourceActualCapRadialCurtain
open SourceCapAngularNormalBox SourceCapAngularNormalDifferential SourceCapAngularInverseCoordinates
open SourceCapAngularLocalHomotopy SourceActualCapInteriorLocalDiffeomorph

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capPositiveNormalEquiv (p : CapSurface x) : (ℝ×ℝ)≃L[ℝ](ℝ×ℝ) :=
  (LinearEquiv.ofBijective (capPositiveNormalFrame x d p).toLinearMap
    (capPositiveNormalFrame_bijective x d p)).toContinuousLinearEquiv

theorem capPositiveNormalEquiv_apply (p : CapSurface x) (w : ℝ×ℝ) :
    capPositiveNormalEquiv x d p w=capPositiveNormalFrame x d p w := rfl

theorem capPositiveNormalEquiv_symm_apply (p : CapSurface x) (w : ℝ×ℝ) :
    (capPositiveNormalEquiv x d p).symm w=capPositiveNormalInverse x d p w := by
  apply (capPositiveNormalFrame_bijective x d p).1
  rw [capPositiveNormalInverse_right]
  exact (capPositiveNormalEquiv x d p).apply_symm_apply w

theorem capAngularNormalPoint_smooth (p : CapSurface x) :
    ContDiff ℝ ∞ (capAngularNormalPoint x d p) := by
  have hr:ContDiff ℝ ∞ (fun w:ℝ×ℝ=>capRadialScale x d p+w.1):=
    contDiff_const.add contDiff_fst
  have ht:ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E4) ∞
      (fun w:ℝ×ℝ=>curtainRibbonAmbient x d (p,w.2)):=
    (curtainRibbonAmbient_smooth x d).comp (contMDiff_const.prodMk contDiff_snd.contMDiff)
  exact hr.smul ht.contDiff

def capAngularInverseBase (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) (w : ℝ×ℝ) :
    CapSurface x := ((capSourceInteriorLocalDiffeo x d p hp).symm (capAngularNormalPoint x d p w)).1

theorem capAngularInverseBase_zero (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    capAngularInverseBase x d p hp 0=p := by
  unfold capAngularInverseBase
  rw [capAngularNormalPoint_axis,capSourceInteriorLocalDiffeo_inverse_axis]

theorem capAngularInverseBase_smoothAt (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    ContMDiffAt 𝓘(ℝ,ℝ×ℝ) boundaryModel ∞ (capAngularInverseBase x d p hp) 0 := by
  have hi:ContMDiffAt 𝓘(ℝ,E4) CapNormalModel ∞ (capSourceInteriorLocalDiffeo x d p hp).symm
      (capAngularNormalPoint x d p 0):=by
    rw [capAngularNormalPoint_axis]
    exact capSourceInteriorLocalDiffeo_inverse_smooth x d p hp
  exact (hi.comp 0 (capAngularNormalPoint_smooth x d p).contMDiff.contMDiffAt).fst

def capAngularNativeInverse (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) (w : ℝ×ℝ) : E2 :=
  nativeNormalPair.symm (capPositiveNormalInverse x d (capAngularInverseBase x d p hp w)
    (capAngularInverseCoordinates x d p hp w))

theorem capAngularNativeInverse_zero (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    capAngularNativeInverse x d p hp 0=0 := by
  rw [capAngularNativeInverse,capAngularInverseCoordinates_zero,map_zero,map_zero]

def capAngularNativeDerivative (p : CapSurface x) : (ℝ×ℝ)≃L[ℝ]E2 :=
  ((angularQuotientEquiv x d p).trans (capPositiveNormalEquiv x d p).symm).trans nativeNormalPair.symm

theorem capAngularNativeDerivative_apply (p : CapSurface x) (w : ℝ×ℝ) :
    capAngularNativeDerivative x d p w=
      nativeNormalPair.symm (capPositiveNormalInverse x d p (angularQuotientEquiv x d p w)) := by
  change nativeNormalPair.symm ((capPositiveNormalEquiv x d p).symm (angularQuotientEquiv x d p w))=_
  rw [capPositiveNormalEquiv_symm_apply]

theorem capAngularNativeInverse_hasFDerivAt (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    HasFDerivAt (capAngularNativeInverse x d p hp) (capAngularNativeDerivative x d p).toContinuousLinearMap 0 := by
  let A:ℝ×ℝ→(ℝ×ℝ)→L[ℝ](ℝ×ℝ):=fun w=>
    capPositiveNormalInverse x d (capAngularInverseBase x d p hp w)
  have hAs:ContMDiffAt 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) ∞ A 0:=
    ((capPositiveNormalInverse_smooth x d _).comp 0 (capAngularInverseBase_smoothAt x d p hp))
  have hAd:DifferentiableAt ℝ A 0:=hAs.contDiffAt.differentiableAt (by simp)
  have hh:=hAd.hasFDerivAt.clm_apply (capAngularInverseCoordinates_hasFDerivAt x d p hp)
  rw [capAngularInverseCoordinates_zero,map_zero,add_zero] at hh
  have hA0:A 0=capPositiveNormalInverse x d p:=by
    dsimp [A]
    rw [capAngularInverseBase_zero]
  rw [hA0] at hh
  have h:=nativeNormalPair.symm.toContinuousLinearMap.hasFDerivAt.comp (0:ℝ×ℝ) hh
  have he:nativeNormalPair.symm.toContinuousLinearMap.comp
      ((capPositiveNormalInverse x d p).comp (angularQuotientEquiv x d p).toContinuousLinearMap)=
      (capAngularNativeDerivative x d p).toContinuousLinearMap:=by
    apply ContinuousLinearMap.ext
    intro w
    exact (capAngularNativeDerivative_apply x d p w).symm
  rw [he] at h
  exact h

#print axioms capAngularNativeInverse_hasFDerivAt
end KnotHolonomy.ContractRevision20261109.SourceCapAngularNativeDifferential
