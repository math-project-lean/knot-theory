import P015OutgoingBoundaryNormal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapCyclicCover
open SourceCapCoverChartReadback SourceCapTubeProjectionOrientation SourceActualBallSmoothAtlas
open GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def outgoingPhysicalChartInverse (p : CapFilledCarrier x d n) (z : EuclideanHalfSpace 4) : E4 :=
  capAmbientProjection x d n ((capFilledChartAt x d n hn p).symm z)

/-- On the actual ordinary-cover chart, the physical inverse is exactly the
original smooth ambient ball inverse. -/
theorem outgoingPhysicalCoverInverse_germ
    (e : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z∈(capFilledCoverChart x d n e).target) :
    outgoingPhysicalChartInverse x d n hn (capCoverInclusion x d n e) =ᶠ[𝓝 z]
      (fun u => (actualBallAmbientChart (capCoverBallProjection x d n e)).ambient.symm u.val) := by
  filter_upwards [(capFilledCoverChart x d n e).open_target.mem_nhds hz] with u hu
  exact (congrArg Subtype.val (capFilledCoverChart_projection_inverse x d n e u hu)).trans
    (actualBall_chart_inverse_value (capCoverBallProjection x d n e) u
      (capFilledCoverChart_target_subset x d n e hu))

theorem outgoingPhysicalCoverInverse_mfderiv
    (e : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z∈(capFilledCoverChart x d n e).target) :
    mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4)
      (outgoingPhysicalChartInverse x d n hn (capCoverInclusion x d n e)) z =
      fderiv ℝ (actualBallAmbientChart (capCoverBallProjection x d n e)).ambient.symm z.val := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let A := (actualBallAmbientChart (capCoverBallProjection x d n e)).ambient
  have hb := capFilledCoverChart_target_subset x d n e hz
  have ht : z.val∈A.target := by
    have hs := (capCoverBaseChart x d n e).map_target hb
    have hval := actualBall_chart_inverse_value (capCoverBallProjection x d n e) z hb
    have hback := (capCoverBaseChart x d n e).right_inv hb
    have ha := actualBall_chart_value (capCoverBallProjection x d n e)
      ((capCoverBaseChart x d n e).symm z) hs
    have hsrc : ((capCoverBaseChart x d n e).symm z).val∈A.source := by
      change _∈(chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n e)).source at hs
      rwa [actualBall_chart_source] at hs
    have heq : A ((capCoverBaseChart x d n e).symm z).val=z.val := ha.symm.trans
      (congrArg (fun a : EuclideanHalfSpace 4 => a.val) hback)
    exact heq ▸ A.map_source hsrc
  have hAi := (((actualBallAmbientChart (capCoverBallProjection x d n e)).smooth_symm z.val ht).contDiffAt
    (A.open_target.mem_nhds ht)).differentiableAt (by simp)
  have hI := ((I.contMDiff (n:=∞) z).mdifferentiableAt (by simp))
  have hc := hAi.hasFDerivAt.hasMFDerivAt.comp z hI.hasMFDerivAt
  have h := (hc.congr_of_eventuallyEq (outgoingPhysicalCoverInverse_germ x d n hn e z hz)).mfderiv
  rw [actualModelInclusion_tangent] at h
  exact h

theorem outgoingPhysicalCoverInverse_smoothAt
    (e : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z∈(capFilledCoverChart x d n e).target) :
    ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) (𝓡 4) ∞
      (outgoingPhysicalChartInverse x d n hn (capCoverInclusion x d n e)) z := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let A := (actualBallAmbientChart (capCoverBallProjection x d n e)).ambient
  have hb := capFilledCoverChart_target_subset x d n e hz
  have ht : z.val∈A.target := by
    have hs := (capCoverBaseChart x d n e).map_target hb
    have hback := (capCoverBaseChart x d n e).right_inv hb
    have ha := actualBall_chart_value (capCoverBallProjection x d n e)
      ((capCoverBaseChart x d n e).symm z) hs
    have hsrc : ((capCoverBaseChart x d n e).symm z).val∈A.source := by
      change _∈(chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n e)).source at hs
      rwa [actualBall_chart_source] at hs
    have heq : A ((capCoverBaseChart x d n e).symm z).val=z.val := ha.symm.trans
      (congrArg (fun a : EuclideanHalfSpace 4 => a.val) hback)
    exact heq ▸ A.map_source hsrc
  have hAi := ((actualBallAmbientChart (capCoverBallProjection x d n e)).smooth_symm z.val ht).contDiffAt
    (A.open_target.mem_nhds ht)
  exact (hAi.contMDiffAt.comp z (I.contMDiff (n:=∞) z)).congr_of_eventuallyEq
    (outgoingPhysicalCoverInverse_germ x d n hn e z hz)

/-- The original GC01 calibration agrees with the actual physical projection
orientation on the regular cover, including its boundary. -/
theorem outgoingPhysicalCoverInverse_calibrated_positive
    (e : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z∈(capFilledCoverChart x d n e).target) :
    0 < actualFilledCoordinateCalibration x d n (capCoverInclusion x d n e) z *
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4)
        (outgoingPhysicalChartInverse x d n hn (capCoverInclusion x d n e)) z).toLinearMap.det := by
  let A := (actualBallAmbientChart (capCoverBallProjection x d n e)).ambient
  let b := capBranchedProjection x d n ((capFilledCoverChart x d n e).symm z)
  have hs : b∈(capCoverBaseChart x d n e).source :=
    capFilledCoverChart_projection_source x d n e _ ((capFilledCoverChart x d n e).map_target hz)
  have hsrc : b.val∈A.source := by
    change b∈(chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n e)).source at hs
    rwa [actualBall_chart_source] at hs
  have hback : A b.val=z.val := by
    have h := capFilledCoverChart_projection_value x d n e _ ((capFilledCoverChart x d n e).map_target hz)
    have ha := actualBall_chart_value (capCoverBallProjection x d n e) b hs
    exact ha.symm.trans (congrArg (fun a : EuclideanHalfSpace 4 => a.val)
      (h.symm.trans ((capFilledCoverChart x d n e).right_inv hz)))
  have hD := smoothLocalChart_differential_leftInverse A
    (actualBallAmbientChart (capCoverBallProjection x d n e)).smooth
    (actualBallAmbientChart (capCoverBallProjection x d n e)).smooth_symm b.val hsrc
  have hl : (fderiv ℝ A.symm (A b.val)).toLinearMap.comp (fderiv ℝ A b.val).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact congrArg (fun L : E4 →L[ℝ] E4 => L v) hD
  have hd := congrArg LinearMap.det hl
  rw [LinearMap.det_comp,LinearMap.det_id,hback] at hd
  have hp := actualBallChart_calibration_positive (capCoverBallProjection x d n e) b.val hsrc
  change 0 < actualBallChartCalibration (capCoverBallProjection x d n e) b.val *
    (fderiv ℝ A b.val).toLinearMap.det at hp
  have hcp : actualFilledCoordinateCalibration x d n (capCoverInclusion x d n e) z =
      actualBallChartCalibration (capCoverBallProjection x d n e) b.val := rfl
  rw [hcp,outgoingPhysicalCoverInverse_mfderiv x d n hn e z hz]
  change 0 < actualBallChartCalibration (capCoverBallProjection x d n e) b.val *
    (fderiv ℝ A.symm z.val).toLinearMap.det
  have hc2 := jacobianCalibration_sq (actualBallChartJacobian (capCoverBallProjection x d n e) b.val)
  change actualBallChartCalibration (capCoverBallProjection x d n e) b.val ^ 2 = 1 at hc2
  have hm : (actualBallChartCalibration (capCoverBallProjection x d n e) b.val *
      (fderiv ℝ A.symm z.val).toLinearMap.det) *
      (actualBallChartCalibration (capCoverBallProjection x d n e) b.val *
        (fderiv ℝ A b.val).toLinearMap.det) = 1 := by
    calc
      _ = actualBallChartCalibration (capCoverBallProjection x d n e) b.val ^ 2 *
        ((fderiv ℝ A.symm z.val).toLinearMap.det * (fderiv ℝ A b.val).toLinearMap.det) := by ring
      _ = 1 := by rw [hc2,hd,one_mul]
  by_contra h
  have hnon := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hp.le
  rw [hm] at hnon
  norm_num at hnon

/-- Exact regular smoothness of every original full cap inverse chart. -/
theorem outgoingPhysicalChartInverse_smoothAt
    (p : CapFilledCarrier x d n) (z : EuclideanHalfSpace 4)
    (hz : z∈(capFilledChartAt x d n hn p).target)
    (hr : (capFilledChartAt x d n hn p).symm z∈range (capCoverInclusion x d n)) :
    ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) (𝓡 4) ∞
      (outgoingPhysicalChartInverse x d n hn p) z := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have hc : ContMDiffAt (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) ∞
      (capFilledChartAt x d n hn p).symm z :=
    (contMDiffOn_chart_symm (I:=modelWithCornersEuclideanHalfSpace 4) (n:=∞) (x:=p)).contMDiffAt
      ((capFilledChartAt x d n hn p).open_target.mem_nhds hz)
  exact (capAmbientProjection_smoothAt x d n hn _ hr).comp z hc

/-- Every original GC01 chart calibration has the true physical projection
sign on its whole regular target, even when the stored chart center lies on
the branch axis. -/
theorem outgoingPhysicalChartInverse_calibrated_positive
    (p : CapFilledCarrier x d n) (z : EuclideanHalfSpace 4)
    (hz : z∈(capFilledChartAt x d n hn p).target)
    (hr : (capFilledChartAt x d n hn p).symm z∈range (capCoverInclusion x d n)) :
    0 < actualFilledCoordinateCalibration x d n p z *
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4)
        (outgoingPhysicalChartInverse x d n hn p) z).toLinearMap.det := by
  obtain ⟨e,he⟩ := hr
  let C := capFilledChartAt x d n hn p
  let Q := capFilledCoverChart x d n e
  let T := C.symm.trans Q
  have hcover : C.symm z∈Q.source := by
    rw [←he]
    exact capFilledCoverChart_mem_source x d n e
  have hs : z∈T.source := ⟨hz,hcover⟩
  have ht : T z∈Q.target := (T.map_source hs).1
  have hT := (actualFilledChartAt_transition_smooth x d n hn p
    (capCoverInclusion x d n e)).contMDiffAt (T.open_source.mem_nhds hs)
  have hQ := outgoingPhysicalCoverInverse_smoothAt x d n hn e (T z) ht
  have heq : outgoingPhysicalChartInverse x d n hn p =ᶠ[𝓝 z]
      (outgoingPhysicalChartInverse x d n hn (capCoverInclusion x d n e) ∘ T) := by
    filter_upwards [T.open_source.mem_nhds hs] with a ha
    exact congrArg (capAmbientProjection x d n) (Q.left_inv ha.2).symm
  have hD := ((hQ.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (hT.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq heq
  have hd := congrArg (fun L : E4 →L[ℝ] E4 => L.toLinearMap.det) hD.mfderiv
  change (mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4)
      (outgoingPhysicalChartInverse x d n hn p) z).toLinearMap.det =
    ((mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4)
      (outgoingPhysicalChartInverse x d n hn (capCoverInclusion x d n e)) (T z)).toLinearMap.comp
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) T z).toLinearMap).det at hd
  rw [LinearMap.det_comp] at hd
  rw [hd]
  have hcal := actualFilledChartAt_calibrated_positive x d n hn p
    (capCoverInclusion x d n e) z hs
  have hphys := outgoingPhysicalCoverInverse_calibrated_positive x d n hn e (T z) ht
  have hsq := actualFilledCoordinateCalibration_sq x d n (capCoverInclusion x d n e) (T z)
  have hmul := mul_pos hphys hcal
  let c := actualFilledCoordinateCalibration x d n (capCoverInclusion x d n e) (T z)
  let a := actualFilledCoordinateCalibration x d n p z
  let D := (mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4)
    (outgoingPhysicalChartInverse x d n hn (capCoverInclusion x d n e)) (T z)).toLinearMap.det
  let A := (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) T z).toLinearMap.det
  change 0 < (c*D)*(c*A*a) at hmul
  change c^2=1 at hsq
  have hprod : (c*D)*(c*A*a)=a*(D*A) := by
    calc
      _ = c^2*(a*(D*A)) := by ring
      _ = _ := by rw [hsq,one_mul]
  exact hprod ▸ hmul

#print axioms outgoingPhysicalCoverInverse_calibrated_positive
#print axioms outgoingPhysicalChartInverse_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
