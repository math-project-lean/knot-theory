import P037IncomingRadialParameter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingTailCalibration
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open P037NativeAtlas P037IncomingGeometry P037IncomingAuxiliary P037IncomingShort
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (β : ℝ) (hβ : 0 < β) (hβw : β ≤ capAttachmentWidth x d)

include hβw

theorem tailChart_value (ia : IncomingChartIndex × ℝ) (q : ShortTail β) :
    P037IncomingShort.tailChart x d β hβ ia q =
      originalProductCoordinates.symm (incomingFixedBoundaryChart ia.1 q.1,q.2.val+ia.2) := by
  change P037IncomingGeometry.tailChart x d ia (tailInclusionDiffeomorph x d β hβ q) = _
  rw [tailInclusionDiffeomorph_value x d β hβ hβw]
  rfl

theorem tailChart_boundary_source (ia : IncomingChartIndex × ℝ) (q : ShortTail β)
    (hq : q ∈ (P037IncomingShort.tailChart x d β hβ ia).source) :
    q.1 ∈ (incomingFixedBoundaryChart ia.1).source := by
  have h := hq.2
  change tailInclusionDiffeomorph x d β hβ q ∈ (P037IncomingGeometry.tailChart x d ia).source at h
  rw [tailInclusionDiffeomorph_value x d β hβ hβw,P037IncomingGeometry.tailChart_source,
    Set.mem_preimage,P037ActualNative.incomingCylinderChartE4_source] at h
  exact h.1

theorem tailChart_coordinates (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (P037IncomingShort.tailChart x d β hβ ia).target) :
    originalProductCoordinates z =
      (incomingFixedBoundaryChart ia.1 ((P037IncomingShort.tailChart x d β hβ ia).symm z).1,
        ((P037IncomingShort.tailChart x d β hβ ia).symm z).2.val + ia.2) := by
  have h := (P037IncomingShort.tailChart x d β hβ ia).right_inv hz
  rw [tailChart_value x d β hβ hβw] at h
  have hp := congrArg originalProductCoordinates h
  rw [ContinuousLinearEquiv.apply_symm_apply] at hp
  exact hp.symm

theorem tailChart_boundary_target (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (P037IncomingShort.tailChart x d β hβ ia).target) :
    (originalProductCoordinates z).1 ∈ (incomingFixedBoundaryChart ia.1).target := by
  rw [tailChart_coordinates x d β hβ hβw ia z hz]
  exact (incomingFixedBoundaryChart ia.1).map_source
    (tailChart_boundary_source x d β hβ hβw ia _
      ((P037IncomingShort.tailChart x d β hβ ia).map_target hz))

theorem radius_positive (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (P037IncomingShort.tailChart x d β hβ ia).target) :
    0 < radius x d ia z := by
  rw [radius,tailChart_coordinates x d β hβ hβw ia z hz]
  simp only [Prod.snd,add_sub_cancel_right]
  exact tailRadius_pos x d (tailInclusion x d β hβw
    ((P037IncomingShort.tailChart x d β hβ ia).symm z))

theorem global_tail_parameter (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (P037IncomingShort.tailChart x d β hβ ia).target) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    P037GlobalCalibration.chartGlobal (𝓡 4) (P037IncomingCalibration.charts x d β hβ hβw)
      (radialDiffeomorph x d β hβ hβw) (.inr ia) z = parameter x d ia z := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  let q := (P037IncomingShort.tailChart x d β hβ ia).symm z
  have hq := tailChart_boundary_source x d β hβ hβw ia q
    ((P037IncomingShort.tailChart x d β hβ ia).map_target hz)
  change radialDiffeomorph x d β hβ hβw (tailPoint x d (tailInclusion x d β hβw q)) = _
  rw [radialDiffeomorph_tail]
  unfold parameter radius
  rw [tailChart_coordinates x d β hβ hβw ia z hz]
  simp only [Prod.fst,Prod.snd,add_sub_cancel_right]
  change tailRadius x d (tailInclusion x d β hβw q) • q.1.val =
    (1+q.2.val/(2*capAttachmentWidth x d)) •
      ((incomingFixedBoundaryChart ia.1).symm (incomingFixedBoundaryChart ia.1 q.1)).val
  rw [(incomingFixedBoundaryChart ia.1).left_inv hq]
  rfl

theorem global_tail_jacobian (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (P037IncomingShort.tailChart x d β hβ ia).target) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    P037GlobalCalibration.jacobian (𝓡 4) (P037IncomingCalibration.charts x d β hβ hβw)
      (radialDiffeomorph x d β hβ hβw) (.inr ia) z =
      -(1/(2*capAttachmentWidth x d)) * (radius x d ia z)^3 *
        incomingFixedOrientationCoefficient ia.1 (originalProductCoordinates z).1 := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  have he : P037GlobalCalibration.chartGlobal (𝓡 4)
      (P037IncomingCalibration.charts x d β hβ hβw)
      (radialDiffeomorph x d β hβ hβw) (.inr ia) =ᶠ[𝓝 z] parameter x d ia := by
    filter_upwards [(P037IncomingShort.tailChart x d β hβ ia).open_target.mem_nhds hz] with v hv
    exact global_tail_parameter x d β hβ hβw ia v hv
  unfold P037GlobalCalibration.jacobian
  rw [he.fderiv_eq (𝕜 := ℝ)]
  exact parameter_det x d ia z (tailChart_boundary_target x d β hβ hβw ia z hz)

/-- The original radial positive cap orientation is exactly minus the
original sphere/positive-time orientation on every real short-tail chart. -/
theorem coordinateSign_tail (ia : IncomingChartIndex × ℝ) (z : E4)
    (hz : z ∈ (P037IncomingShort.tailChart x d β hβ ia).target) :
    letI := P037IncomingShort.chartedSpace x d β hβ hβw
    P037GlobalCalibration.coordinateSign (𝓡 4)
      (P037IncomingCalibration.charts x d β hβ hβw)
      (radialDiffeomorph x d β hβ hβw) (.inr ia) z =
      -P037ProductCalibration.incomingCylinderSign ia z := by
  letI := P037IncomingShort.chartedSpace x d β hβ hβw
  let c := incomingFixedOrientationCoefficient ia.1 (originalProductCoordinates z).1
  let a := (1/(2*capAttachmentWidth x d)) * (radius x d ia z)^3
  have ha : 0 < a := mul_pos (div_pos zero_lt_one
    (mul_pos (by norm_num) (capAttachmentWidth_pos x d)))
    (pow_pos (radius_positive x d β hβ hβw ia z hz) 3)
  have hc : c ≠ 0 := incomingFixedOrientationCoefficient_ne_zero ia.1 _
    (tailChart_boundary_target x d β hβ hβw ia z hz)
  have he : P037GlobalCalibration.jacobian (𝓡 4)
      (P037IncomingCalibration.charts x d β hβ hβw)
      (radialDiffeomorph x d β hβ hβw) (.inr ia) z = -(a*c) := by
    rw [global_tail_jacobian x d β hβ hβw ia z hz]
    dsimp only [a,c]
    ring
  change (if 0 < P037GlobalCalibration.jacobian (𝓡 4)
      (P037IncomingCalibration.charts x d β hβ hβw)
      (radialDiffeomorph x d β hβ hβw) (.inr ia) z then 1 else -1) =
    -(if 0<c then 1 else -1)
  rw [he]
  by_cases hp : 0<c
  · have hn : ¬0< -(a*c) := not_lt_of_ge (neg_nonpos.mpr (mul_pos ha hp).le)
    simp only [if_pos hp,if_neg hn]
  · have hn : c<0 := lt_of_le_of_ne (le_of_not_gt hp) hc
    have hpos : 0 < -(a*c) := neg_pos.mpr (mul_neg_of_pos_of_neg ha hn)
    simp only [if_neg hp,if_pos hpos,neg_neg]

#print axioms global_tail_jacobian
#print axioms coordinateSign_tail
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingTailCalibration
