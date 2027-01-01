import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualNativePhaseLinear
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualNativeTransitionFreeze
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceActualCapNativeCoverTransition
open SourceCapNativeChartSmoothTransition SourceCapFullDiskSmoothTransition

theorem actualNativeRotationCoordinates_det (c : ℂ) :
    (actualNativeRotationCoordinates c).det = c.re ^ 2 + c.im ^ 2 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)),
    actualNativeRotationCoordinates_matrix,Matrix.det_fin_two]
  change c.re * c.re - (-c.im) * c.im = _
  ring

theorem actualNativeRotationLinear_det (c : ℂ) :
    (actualNativeRotationLinear c).toLinearMap.det = c.re ^ 2 + c.im ^ 2 := by
  have h := LinearMap.det_conj (actualNativeRotationLinear c).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ))
  change (actualNativeRotationCoordinates c).det = _ at h
  rw [← h,actualNativeRotationCoordinates_det]

theorem actualNativeRotationLinear_unit_det (c : ℂ) (hc : ‖c‖ = 1) :
    (actualNativeRotationLinear c).toLinearMap.det = 1 := by
  rw [actualNativeRotationLinear_det]
  have h := Complex.normSq_eq_norm_sq c
  rw [hc] at h
  simpa [Complex.normSq_apply,pow_two] using h

/-- The ORIGINAL phase attached to the SAME full native chart overlap,
including its axis, has positively oriented real normal differential. -/
theorem actualNativeTransition_normal_det_one (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapFullChartDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    (actualNativeRotationLinear
      (capTransitionPhaseExtended x d n hn p q a.1.val)).toLinearMap.det = 1 :=
  actualNativeRotationLinear_unit_det _
    (actualNativeTransition_phase_norm x d n hn p q a ha)


theorem actualNativeConstantCoordinate_hasFDerivAt (c : ℂ) (u z : E2) :
    HasFDerivAt (fun w : E2 × E2 => (w.1,nativeNormalRotation c w.2))
      ((ContinuousLinearMap.id ℝ E2).prodMap (actualNativeRotationLinear c)) (u,z) :=
  HasFDerivAt.prodMap (u,z) (hasFDerivAt_id u) (actualNativeRotation_hasFDerivAt c z)

theorem actualNativeTransition_four_det_one (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapFullChartDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    (((ContinuousLinearMap.id ℝ E2).prodMap (actualNativeRotationLinear
      (capTransitionPhaseExtended x d n hn p q a.1.val))).toLinearMap).det = 1 := by
  change ((LinearMap.id : E2 →ₗ[ℝ] E2).prodMap
    (actualNativeRotationLinear
      (capTransitionPhaseExtended x d n hn p q a.1.val)).toLinearMap).det = _
  rw [LinearMap.det_prodMap,LinearMap.det_id,
    actualNativeTransition_normal_det_one x d n hn p q a ha,one_mul]

#print axioms actualNativeConstantCoordinate_hasFDerivAt
#print axioms actualNativeTransition_four_det_one

#print axioms actualNativeRotationLinear_det
#print axioms actualNativeTransition_normal_det_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
