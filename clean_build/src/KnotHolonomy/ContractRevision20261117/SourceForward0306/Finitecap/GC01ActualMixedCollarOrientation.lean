import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedCollarDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryLiftOrientation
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


open SourceCapAxisCoverCompatibility

open SourceActualCapCyclicCover SourceCapCoverChartReadback SourceActualBallSmoothAtlas










private theorem three_calibrated_jacobians (a b c d B L O : ℝ)
    (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (hB : 0 < b * B * a) (hL : 0 < c * L * b) (hO : 0 < d * O * c) :
    0 < d * (O * (L * B)) * a := by
  have hp := mul_pos hO (mul_pos hL hB)
  have he : (d * O * c) * ((c * L * b) * (b * B * a)) =
      d * (O * (L * B)) * a * b ^ 2 * c ^ 2 := by ring
  rw [he,hb,hc,mul_one,mul_one] at hp
  exact hp

theorem actualMixedCollar_canonical_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p k : actualBoundary x d n hn) (q : CapFilledCarrier x d n)
    (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    ∀ C : CalibratedLocalBoundaryFlowChart (actualBoundary x d n hn) γ k.val
      (actualFilledPointCalibration x d n hn k.val),
    ∀ z : EuclideanSpace ℝ (Fin 4),
      tangentialProjectCLM4 z ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
        (actualBoundaryPartialChart x d n hn k)).source →
      ((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val ∈ C.domain →
      z.ofLp 0 ∈ Set.Ioo 0 C.time →
      γ (((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val,z.ofLp 0) ∈
        (capFilledChartAt x d n hn q).source →
      let b := ((actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)).val
      0 < actualFilledPointCalibration x d n hn q (γ (b,z.ofLp 0)) *
        (fderiv ℝ (actualMixedCollarFullCoordinateMap x d n hn p q γ) z).toLinearMap.det *
        actualFilledPointCalibration x d n hn p.val b := by
  letI := capFilledChartedSpace x d n hn
  dsimp only
  intro C z hz hb ht hq
  let I := modelWithCornersEuclideanHalfSpace 4
  let bcP := actualBoundaryPartialChart x d n hn p
  let bcK := actualBoundaryPartialChart x d n hn k
  let b := bcP.symm (tangentialProjectCLM4 z)
  let y := actualBoundaryChangeFull x d n hn p k z
  let v := γ (b.val,z.ofLp 0)
  let ck := capFilledChartAt x d n hn k.val
  let cq := capFilledChartAt x d n hn q
  let T := ck.symm.trans cq
  let B := fderiv ℝ (actualBoundaryChangeFull x d n hn p k) z
  let L := fderiv ℝ (C.chart : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) y
  let O : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv I I T (ck v)
  have hi := actualLocalCollar_image_originalInterior x d n hn k.val γ C.toLocalBoundaryFlowChart b.val ⟨hb,b.property⟩ (z.ofLp 0) ht
  have hleft : ck.symm (ck v) = v := ck.left_inv hi.1
  have hs : ck v ∈ T.source := ⟨ck.map_source hi.1,(congrArg (fun a => a ∈ cq.source) hleft).mpr hq⟩
  have hOp := actualFilledChartAt_calibrated_positive x d n hn k.val q (ck v) hs
  have hTv : T (ck v) = cq v := congrArg cq hleft
  have hO : 0 < actualFilledPointCalibration x d n hn q v * O.toLinearMap.det *
      actualFilledPointCalibration x d n hn k.val v := by
    have he := congrArg (fun u : EuclideanHalfSpace 4 => actualFilledCoordinateCalibration x d n q u *
      O.toLinearMap.det * actualFilledCoordinateCalibration x d n k.val (ck v)) hTv
    exact lt_of_lt_of_eq hOp he
  have hext : extChartAt I k.val b.val = tangentialInsertCLM4 (bcK b) :=
    (actualBoundaryPartialChart_forward_insert x d n hn k b hz.2).symm
  have hyenc : boundaryTimeEncode4 (extChartAt I k.val b.val) (z.ofLp 0) = y := by
    rw [hext]
    rfl
  have hLp := C.positive_jacobian b.val ⟨hb,b.property⟩ (z.ofLp 0) ⟨ht.1.le,ht.2⟩
  rw [hyenc] at hLp
  have hcal := C.calibration_transport b.val ⟨hb,b.property⟩ (z.ofLp 0) ⟨ht.1.le,ht.2⟩
  have hbsq : actualFilledPointCalibration x d n hn k.val b.val ^ 2 = 1 :=
    actualFilledCoordinateCalibration_sq x d n k.val _
  have hvsq : actualFilledPointCalibration x d n hn k.val v ^ 2 = 1 :=
    actualFilledCoordinateCalibration_sq x d n k.val _
  have hL : 0 < actualFilledPointCalibration x d n hn k.val v * L.toLinearMap.det *
      actualFilledPointCalibration x d n hn k.val b.val := by
    rw [hcal]
    have he : actualFilledPointCalibration x d n hn k.val b.val * L.toLinearMap.det *
        actualFilledPointCalibration x d n hn k.val b.val =
        actualFilledPointCalibration x d n hn k.val b.val ^ 2 * L.toLinearMap.det := by ring
    rw [he,hbsq,one_mul]
    exact hLp
  have hB := actualBoundaryChangeFull_canonical_positive x d n hn p k z hz
  have hp := three_calibrated_jacobians _ _ _ _ B.toLinearMap.det L.toLinearMap.det O.toLinearMap.det hbsq hvsq hB hL hO
  have hd : HasFDerivAt (actualMixedCollarFullCoordinateMap x d n hn p q γ) (O.comp (L.comp B)) z :=
    actualMixedCollar_threeMap_hasFDerivAt x d n hn p k q γ C.toLocalBoundaryFlowChart z hz hb ht hq
  have hD : (fderiv ℝ (actualMixedCollarFullCoordinateMap x d n hn p q γ) z).toLinearMap.det =
      O.toLinearMap.det * (L.toLinearMap.det * B.toLinearMap.det) := by
    have he := congrArg (fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A.toLinearMap.det) hd.fderiv
    exact he.trans (by simp [ContinuousLinearMap.coe_comp,LinearMap.det_comp])
  have he := congrArg (fun r : ℝ => actualFilledPointCalibration x d n hn q v * r *
    actualFilledPointCalibration x d n hn p.val b.val) hD.symm
  exact lt_of_lt_of_eq hp he

#print axioms actualMixedCollar_canonical_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
