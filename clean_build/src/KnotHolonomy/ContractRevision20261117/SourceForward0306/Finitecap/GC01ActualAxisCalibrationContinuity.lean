import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualAxisCalibrationModelReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapFullModelDiffeomorph
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback
open SourceCapNativeChartSmoothTransition SourceCapAxisChartCompatibility



theorem actualModelTubeJacobian_continuousAt (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (z : EuclideanHalfSpace 4) (hz : z ∈ (capFullModelChart x d p).target) :
    ContinuousAt (fun y => (actualModelTubeLinear x d p y).det) z := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ E4
  let G := actualModelTubeAmbient x d p
  have hg : ContMDiffAt I J ∞ G z :=
    (actualModelTubeAmbient_smoothOn x d p z hz).contMDiffAt
      ((capFullModelChart x d p).open_target.mem_nhds hz)
  let f : EuclideanHalfSpace 4 → EuclideanHalfSpace 4 → E4 := fun _ y => G y
  have hf : ContMDiffAt (I.prod I) J ∞ (Function.uncurry f) (z,z) :=
    hg.comp (z,z) contMDiffAt_snd
  have hd := ContMDiffAt.mfderiv (m := 1) (n := ∞) f
    (fun y : EuclideanHalfSpace 4 => y) hf contMDiffAt_id (by simp)
  have he := inTangentCoordinates_model_space (I := I) (I' := J)
    (fun y : EuclideanHalfSpace 4 => y) G
    (fun y => mfderiv I J G y) z
  have hc := ContinuousLinearMap.continuous_det.continuousAt.comp hd.continuousAt
  dsimp only [f] at hc
  rw [he] at hc
  exact hc

/-- Actual chosen H4 axis-chart calibration is locally constant even at
branch-axis/boundary points; this is not merely a fixed-frame surrogate. -/
theorem actualAxisChartCalibration_locallyConstant (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a₀ : CapSmoothFullDomain x d p) :
    ∀ᶠ a in 𝓝 a₀, actualAxisChartCalibration x d n p a =
      actualAxisChartCalibration x d n p a₀ := by
  let Q := capFullLocalProductCover x d n p
  let Z : CapSmoothFullDomain x d p → EuclideanHalfSpace 4 :=
    fun a => capFullModelEmbedding x d p (Q a)
  let j : CapSmoothFullDomain x d p → ℝ :=
    fun a => (actualModelTubeLinear x d p (Z a)).det
  have hqa : Q a₀ ∈ (capFullModelChart x d p).source := by
    rw [capFullModelChart_source]
    trivial
  have hc : ContinuousAt j a₀ :=
    (actualModelTubeJacobian_continuousAt x d p (Z a₀)
      ((capFullModelChart x d p).map_source hqa)).comp
      ((capFullModelEmbedding x d p).continuous.continuousAt.comp Q.continuous.continuousAt)
  have hn : j a₀ ≠ 0 := actualModelTube_det_ne_zero x d p (Q a₀)
  have he : ∀ᶠ a in 𝓝 a₀, jacobianCalibration (j a) = jacobianCalibration (j a₀) := by
    by_cases hp : 0 < j a₀
    · have hpos := hc.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds hp)
      filter_upwards [hpos] with a ha
      change 0 < j a at ha
      simp only [jacobianCalibration,if_pos ha,if_pos hp]
    · have hm : j a₀ < 0 := lt_of_le_of_ne (le_of_not_gt hp) hn
      have hneg := hc.eventually ((isOpen_lt continuous_id continuous_const).mem_nhds hm)
      filter_upwards [hneg] with a ha
      change j a < 0 at ha
      simp only [jacobianCalibration,if_neg (not_lt_of_ge ha.le),if_neg hp]
  filter_upwards [he] with a ha
  exact (actualAxisCalibration_model_readback x d n p a).trans
    (ha.trans (actualAxisCalibration_model_readback x d n p a₀).symm)

#print axioms actualModelTubeJacobian_continuousAt
#print axioms actualAxisChartCalibration_locallyConstant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
