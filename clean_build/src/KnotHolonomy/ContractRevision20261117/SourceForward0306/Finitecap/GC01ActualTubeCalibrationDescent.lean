import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualNativeTransitionTangent
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCoveredTubePoint
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapNativeChartSmoothTransition SourceCapHalfspaceModel

def actualGlobalTubeAmbient (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x)
    (a : capSmoothNativeSource x d) : E4 :=
  (capNativeTubeDiffeomorph x d a).val.val

theorem actualGlobalTubeAmbient_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) :
    ContMDiff NativeCapProductModel (modelWithCornersSelf ℝ E4) ∞
      (actualGlobalTubeAmbient x d) := by
  have h : ContMDiff NativeCapProductModel (modelWithCornersEuclideanHalfSpace 4) ∞
      (fun a : capSmoothNativeSource x d => (capNativeTubeDiffeomorph x d a).val) :=
    contMDiff_subtype_val.comp (capNativeTubeDiffeomorph x d).contMDiff
  exact actualBall_inclusion_smooth.comp h

theorem actualLocalNativeParameter_tangent (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        (capLocalNativeParameter x d p b : capSmoothNativeSource x d)) a = ContinuousLinearMap.id ℝ (E2 × E2) := by
  have hi : ContMDiff NativeCapProductModel NativeCapProductModel ∞
      (Subtype.val : capSmoothNativeSource x d → CapSurface x × E2) := contMDiff_subtype_val
  have hp := (capLocalNativeParameter_smooth x d p a).mdifferentiableAt (by simp)
  have hc := ((hi (capLocalNativeParameter x d p a)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp a hp.hasMFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  have hchain := congrArg (fun L => L v) hc.mfderiv
  have hraw := congrArg (fun L => L v) (actualNativeRawRestriction_tangent x d p a)
  have hinc := congrArg
    (fun L => L ((mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        (capLocalNativeParameter x d p b : capSmoothNativeSource x d)) a) v))
    (openSubtype_mfderiv_identity NativeCapProductModel (capSmoothNativeSource x d)
      (capLocalNativeParameter x d p a : capSmoothNativeSource x d))
  exact hinc.symm.trans (hchain.symm.trans hraw)

theorem actualLocalTubeAmbient_tangent_global (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
      (fun b : CapSmoothFullDomain x d p => (capLocalNativeTube x d p b).val) a =
    mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
      (actualGlobalTubeAmbient x d) (capLocalNativeParameter x d p a : capSmoothNativeSource x d) := by
  have hg := (actualGlobalTubeAmbient_smooth x d
    (capLocalNativeParameter x d p a)).mdifferentiableAt (by simp)
  have hp := (capLocalNativeParameter_smooth x d p a).mdifferentiableAt (by simp)
  have hc := hg.hasMFDerivAt.comp a hp.hasMFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  have hchain := congrArg (fun L => L v) hc.mfderiv
  have hpv := congrArg
    (fun L => (mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
      (actualGlobalTubeAmbient x d)
        (capLocalNativeParameter x d p a : capSmoothNativeSource x d)) (L v))
    (actualLocalNativeParameter_tangent x d p a)
  exact hchain.trans hpv

/-- Actual canonical ambient sign is evaluated at the SAME covered point
(u,q_n(v)), not at v and not at a hypothetical differentiable axis projection. -/
def actualFilledChartCalibration (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) : ℝ :=
  actualTubeAmbientCalibration x d p (capFullLocalProductCover x d n p a)

theorem actualFilledChartCalibration_transition (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapSmoothFullDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    actualFilledChartCalibration x d n q (capNativeChartTransition x d n hn p q a) =
      actualFilledChartCalibration x d n p a := by
  have hpoint :
      (capLocalNativeParameter x d q (capFullLocalProductCover x d n q
        (capNativeChartTransition x d n hn p q a)) : capSmoothNativeSource x d) =
      (capLocalNativeParameter x d p (capFullLocalProductCover x d n p a) :
        capSmoothNativeSource x d) :=
    actualNativeTransition_coveredParameter_eq x d n hn p q a ha
  let P : ((E2 × E2) →L[ℝ] E4) → ℝ := fun L =>
    jacobianCalibration (L.toLinearMap.comp nativeCapModelCoordinates.symm.toLinearMap).det
  have hl := congrArg P (actualLocalTubeAmbient_tangent_global x d q
    (capFullLocalProductCover x d n q
      (capNativeChartTransition x d n hn p q a) : CapSmoothFullDomain x d q))
  have hr := congrArg P (actualLocalTubeAmbient_tangent_global x d p
    (capFullLocalProductCover x d n p a : CapSmoothFullDomain x d p))
  have hm := congrArg
    (fun z : capSmoothNativeSource x d => P
      (mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
        (actualGlobalTubeAmbient x d) z)) hpoint
  exact hl.trans (hm.trans hr.symm)

#print axioms actualLocalNativeParameter_tangent
#print axioms actualLocalTubeAmbient_tangent_global
#print axioms actualFilledChartCalibration_transition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
