import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCoveredCoordinateContinuity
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
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel

theorem actualFixedTubeDerivative_center (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x)
    (z : capSmoothNativeSource x d) :
    actualFixedTubeDerivative x d z z =
      mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
        (actualGlobalTubeAmbient x d) z := by
  have hs := (tangentBundleCore NativeCapProductModel (capSmoothNativeSource x d)).coordChange_self
    (achart NativeCapHalfspace z) z (mem_chart_source NativeCapHalfspace z)
  have ht := (tangentBundleCore (modelWithCornersSelf ℝ E4) E4).coordChange_self
    (achart E4 (actualGlobalTubeAmbient x d z)) (actualGlobalTubeAmbient x d z)
      (mem_chart_source E4 (actualGlobalTubeAmbient x d z))
  unfold actualFixedTubeDerivative
  rw [inTangentCoordinates_eq _ _ _ (mem_chart_source _ _) (mem_chart_source _ _)]
  apply ContinuousLinearMap.ext
  intro v
  have hm := congrArg
    (fun w : E2 × E2 =>
      ((tangentBundleCore (modelWithCornersSelf ℝ E4) E4).coordChange
        (achart E4 (actualGlobalTubeAmbient x d z))
        (achart E4 (actualGlobalTubeAmbient x d z)) (actualGlobalTubeAmbient x d z))
      ((mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
        (actualGlobalTubeAmbient x d) z) w)) (hs v)
  exact hm.trans (ht ((mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
    (actualGlobalTubeAmbient x d) z) v))

theorem actualCoveredFixedJacobian_center (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    actualCoveredFixedJacobian x d n p a a =
      actualTubeAmbientJacobian x d p (capFullLocalProductCover x d n p a) := by
  let P : ((E2 × E2) →L[ℝ] E4) → ℝ := fun L =>
    (L.comp nativeCapModelCoordinates.symm.toContinuousLinearMap).det
  have hl := congrArg P (actualFixedTubeDerivative_center x d (actualCoveredParameter x d n p a))
  have hr := congrArg P (actualLocalTubeAmbient_tangent_global x d p
    (capFullLocalProductCover x d n p a : CapSmoothFullDomain x d p))
  exact hl.trans hr.symm

theorem actualCoveredFixedJacobian_center_ne_zero (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    actualCoveredFixedJacobian x d n p a a ≠ 0 := by
  intro hz
  exact actualTubeAmbientJacobian_ne_zero x d p (capFullLocalProductCover x d n p a)
    ((actualCoveredFixedJacobian_center x d n p a).symm.trans hz)

/-- Actual local orientation sign in FIXED coordinates is constant near
every original full chart point, including its axis and boundary. -/
theorem actualCoveredFixedCalibration_locallyConstant (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a₀ : CapSmoothFullDomain x d p) :
    ∀ᶠ a in 𝓝 a₀, jacobianCalibration (actualCoveredFixedJacobian x d n p a₀ a) =
      actualFilledChartCalibration x d n p a₀ := by
  have hc := actualCoveredFixedJacobian_continuousAt x d n p a₀
  have hn := actualCoveredFixedJacobian_center_ne_zero x d n p a₀
  have he : ∀ᶠ a in 𝓝 a₀,
      jacobianCalibration (actualCoveredFixedJacobian x d n p a₀ a) =
      jacobianCalibration (actualCoveredFixedJacobian x d n p a₀ a₀) := by
    by_cases hp : 0 < actualCoveredFixedJacobian x d n p a₀ a₀
    · have hpos := hc.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds hp)
      filter_upwards [hpos] with a ha
      change 0 < actualCoveredFixedJacobian x d n p a₀ a at ha
      simp only [jacobianCalibration,if_pos ha,if_pos hp]
    · have hm : actualCoveredFixedJacobian x d n p a₀ a₀ < 0 :=
        lt_of_le_of_ne (le_of_not_gt hp) hn
      have hneg := hc.eventually ((isOpen_lt continuous_id continuous_const).mem_nhds hm)
      filter_upwards [hneg] with a ha
      change actualCoveredFixedJacobian x d n p a₀ a < 0 at ha
      simp only [jacobianCalibration,if_neg (not_lt_of_ge ha.le),if_neg hp]
  have hr : jacobianCalibration (actualCoveredFixedJacobian x d n p a₀ a₀) =
      actualFilledChartCalibration x d n p a₀ :=
    congrArg jacobianCalibration (actualCoveredFixedJacobian_center x d n p a₀)
  filter_upwards [he] with a ha
  exact ha.trans hr

#print axioms actualFixedTubeDerivative_center
#print axioms actualCoveredFixedJacobian_center_ne_zero
#print axioms actualCoveredFixedCalibration_locallyConstant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
