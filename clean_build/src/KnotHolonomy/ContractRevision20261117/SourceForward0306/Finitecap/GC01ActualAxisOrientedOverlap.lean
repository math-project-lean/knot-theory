import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualAxisModelChain
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapFullModelDiffeomorph
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback
open SourceCapNativeChartSmoothTransition SourceCapAxisChartCompatibility

def actualAxisModelLinear (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapSmoothFullDomain x d p) : E4 →ₗ[ℝ] E4 :=
  (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
    (capAxisCoordinatePartialDiffeomorph x d n hn p q) (capFullModelEmbedding x d p a)).toLinearMap

theorem actualAxisModel_linear_chain (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapSmoothFullDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    (actualAxisModelLinear x d n hn p q a).comp (actualFullModelLinear x d p a) =
    (actualFullModelLinear x d q (capNativeChartTransition x d n hn p q a)).comp
      (nativeCapModelCoordinates.toLinearMap.comp
        ((mfderiv NativeCapProductModel NativeCapProductModel
          (fun b : CapSmoothFullDomain x d p =>
            (capNativeChartTransition x d n hn p q b : CapSmoothFullDomain x d q)) a).toLinearMap.comp
              nativeCapModelCoordinates.symm.toLinearMap)) := by
  apply LinearMap.ext
  intro v
  have h := actualAxisModel_tangent_chain x d n hn p q a ha (nativeCapModelCoordinates.symm v)
  have hs := nativeCapModelCoordinates.symm_apply_apply
    ((mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        (capNativeChartTransition x d n hn p q b : CapSmoothFullDomain x d q)) a)
      (nativeCapModelCoordinates.symm v))
  have hh := congrArg
    (fun w : E2 × E2 => (mfderiv NativeCapProductModel (modelWithCornersEuclideanHalfSpace 4)
      (fun b : CapSmoothFullDomain x d q => capFullModelEmbedding x d q b)
      (capNativeChartTransition x d n hn p q a : CapSmoothFullDomain x d q)) w) hs
  exact h.trans hh.symm

theorem actualAxisModel_det_chain (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapSmoothFullDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    (actualAxisModelLinear x d n hn p q a).det * (actualFullModelLinear x d p a).det =
      (actualFullModelLinear x d q (capNativeChartTransition x d n hn p q a)).det := by
  have he := congrArg LinearMap.det (actualAxisModel_linear_chain x d n hn p q a ha)
  have hc := LinearMap.det_conj
    (mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        (capNativeChartTransition x d n hn p q b : CapSmoothFullDomain x d q)) a).toLinearMap
    nativeCapModelCoordinates.toLinearEquiv
  have hcone := hc.trans (actualNativeTransition_tangent_det_one x d n hn p q a ha)
  calc
    _ = ((actualAxisModelLinear x d n hn p q a).comp (actualFullModelLinear x d p a)).det :=
      (LinearMap.det_comp _ _).symm
    _ = _ := he
    _ = (actualFullModelLinear x d q (capNativeChartTransition x d n hn p q a)).det *
        (nativeCapModelCoordinates.toLinearMap.comp
          ((mfderiv NativeCapProductModel NativeCapProductModel
            (fun b : CapSmoothFullDomain x d p =>
              (capNativeChartTransition x d n hn p q b : CapSmoothFullDomain x d q)) a).toLinearMap.comp
                nativeCapModelCoordinates.symm.toLinearMap)).det := LinearMap.det_comp _ _
    _ = _ := (congrArg
      (fun r => (actualFullModelLinear x d q (capNativeChartTransition x d n hn p q a)).det * r)
      hcone).trans (mul_one _)

/-- Original H4 chart sign includes the actual model Jacobian sign. No
arbitrary immersion/chart or its chosen normal complement is declared positive. -/
def actualAxisChartCalibration (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) : ℝ :=
  actualFilledChartCalibration x d n p a * jacobianCalibration (actualFullModelLinear x d p a).det

theorem actualAxisModel_calibrated_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (a : CapSmoothFullDomain x d p)
    (ha : a ∈ (capNativeChartTransition x d n hn p q).source) :
    0 < actualAxisChartCalibration x d n q (capNativeChartTransition x d n hn p q a) *
      (actualAxisModelLinear x d n hn p q a).det * actualAxisChartCalibration x d n p a := by
  have hp := calibrated_transition_positive
    (actualFullModelLinear x d p a).det
    (actualFullModelLinear x d q (capNativeChartTransition x d n hn p q a)).det
    (actualAxisModelLinear x d n hn p q a).det
    (actualFullModelJacobian_ne_zero x d p a)
    (actualFullModelJacobian_ne_zero x d q (capNativeChartTransition x d n hn p q a))
    (actualAxisModel_det_chain x d n hn p q a ha)
  have hs : actualFilledChartCalibration x d n p a ^ 2 = 1 :=
    jacobianCalibration_sq _
  have he :
      actualAxisChartCalibration x d n q (capNativeChartTransition x d n hn p q a) *
        (actualAxisModelLinear x d n hn p q a).det * actualAxisChartCalibration x d n p a =
      jacobianCalibration (actualFullModelLinear x d q (capNativeChartTransition x d n hn p q a)).det *
        (actualAxisModelLinear x d n hn p q a).det * jacobianCalibration (actualFullModelLinear x d p a).det := by
    unfold actualAxisChartCalibration
    rw [actualFilledChartCalibration_transition x d n hn p q a ha]
    calc
      _ = actualFilledChartCalibration x d n p a ^ 2 *
          (jacobianCalibration (actualFullModelLinear x d q (capNativeChartTransition x d n hn p q a)).det *
            (actualAxisModelLinear x d n hn p q a).det *
              jacobianCalibration (actualFullModelLinear x d p a).det) := by ring
      _ = _ := by rw [hs,one_mul]
  exact he.symm ▸ hp

#print axioms actualAxisModel_det_chain
#print axioms actualAxisModel_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
