import P015OutgoingFixedParameterInjective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceInteriorEuclideanCharts
open KnotHolonomy.Dots.SharedGeometry
open GG41Product GG41ProductMeasure GG41OutgoingPhysicalMeasure

/-- A continuous nonvanishing actual signed Jacobian has the same strict sign
on the full source of a partial homeomorphism as on a dense target subset. -/
theorem partial_signed_negative_of_dense
    {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    (e : OpenPartialHomeomorph E M) (R : Set M) (hR : Dense R)
    (U : Set E) (hU : IsOpen U) (hsub : U ⊆ e.source)
    (c : E → ℝ) (w : E) (hw : w ∈ U) (hc : ContinuousAt c w) (hne : c w ≠ 0)
    (hreg : ∀ z ∈ U, e z ∈ R → c z < 0) : c w < 0 := by
  by_contra hn
  have hp : 0 < c w := lt_of_le_of_ne (le_of_not_gt hn) hne.symm
  have hnU := Filter.inter_mem (hU.mem_nhds hw) (hc (isOpen_Ioi.mem_nhds hp))
  obtain ⟨V,hVsub,hVo,hwV⟩ := mem_nhds_iff.mp hnU
  have hVe : V ⊆ e.source := fun z hz => hsub (hVsub hz).1
  obtain ⟨y,hyR,z,hzV,rfl⟩ := hR.exists_mem_open
    (e.isOpen_image_of_subset_source hVo hVe) ⟨e w,w,hwV,rfl⟩
  exact (not_lt_of_gt (hVsub hzV).2) (hreg z (hVsub hzV).1 hyR)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

/-- The actual fixed original product parameter followed by any genuine
original Euclidean interior cap chart. -/
def outgoingFixedOrientationChart (i : OutgoingChartIndex x d n hn)
    (p : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    OpenPartialHomeomorph E4 E4 := by
  letI := capFilledChartedSpace x d n hn
  exact (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i).trans
    (euclideanChart (modelWithCornersEuclideanHalfSpace 4) p)

/-- Literal GC01 target calibration, actual coordinate Jacobian, and literal
original normal-first boundary calibration with raw time placed last. -/
def outgoingFixedSignedJacobian (i : OutgoingChartIndex x d n hn)
    (p : CapFilledCarrier x d n) (w : E4) : ℝ := by
  letI := capFilledChartedSpace x d n hn
  let e := outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
  exact GC01.actualFilledCoordinateCalibration x d n p (capFilledChartAt x d n hn p (e w)) *
    (fderiv ℝ (outgoingFixedOrientationChart x d n S hn anchor B i p) w).toLinearMap.det *
      outgoingBoundaryOrientation x d n hn i.val (originalProductCoordinates w).1

include hS

theorem outgoingFixedOrientationChart_smooth (i : OutgoingChartIndex x d n hn)
    (p : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    ContDiffOn ℝ ∞ (outgoingFixedOrientationChart x d n S hn anchor B i p)
      (outgoingFixedOrientationChart x d n S hn anchor B i p).source := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  let e := outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
  let c := euclideanChart (modelWithCornersEuclideanHalfSpace 4) p
  have he := outgoingFixedCapParameter_smoothOn x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
    (sameOutgoingAcceptedProductCap_smooth x d n S hn anchor B hS)
  intro w hw
  have hc := (euclideanChart_smooth (modelWithCornersEuclideanHalfSpace 4) p).contMDiffAt
    (c.open_source.mem_nhds hw.2)
  have hf := he.contMDiffAt (e.open_source.mem_nhds hw.1)
  exact (hc.comp w hf).contDiffAt.contDiffWithinAt

theorem outgoingFixedSignedJacobian_continuousAt (i : OutgoingChartIndex x d n hn)
    (p : CapFilledCarrier x d n) (w : E4)
    (hw : letI := capFilledChartedSpace x d n hn
      w ∈ (outgoingFixedOrientationChart x d n S hn anchor B i p).source) :
    ContinuousAt (outgoingFixedSignedJacobian x d n S hn anchor B i p) w := by
  letI := capFilledChartedSpace x d n hn
  let e := outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
  let c := euclideanChart (modelWithCornersEuclideanHalfSpace 4) p
  let F := outgoingFixedOrientationChart x d n S hn anchor B i p
  have hcw : e w ∈ c.source := hw.2
  rw [euclideanChart_source] at hcw
  have hcap : ContinuousAt (fun z : E4 => capFilledChartAt x d n hn p (e z)) w :=
    (OpenPartialHomeomorph.continuousAt _ hcw.1).comp (e.continuousAt hw.1)
  have hsg := hcap.eventually (GC01.actualFilledCoordinateCalibration_locallyConstant x d n hn p
    (capFilledChartAt x d n hn p (e w)) ((capFilledChartAt x d n hn p).map_source hcw.1))
  have hs : ContinuousAt
      (fun z : E4 => GC01.actualFilledCoordinateCalibration x d n p (capFilledChartAt x d n hn p (e z))) w :=
    (tendsto_congr' hsg).mpr continuousAt_const
  have hwf : w ∈ outgoingFixedParameterSource x d n hn B.gamma i := by
    have hew : w ∈ (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i).source := hw.1
    rwa [outgoingFixedCapParameter_source] at hew
  have hboundary := (outgoingFixedParameterSource_mem x d n hn B.gamma i ⟨w,hwf⟩).1
  change (originalProductCoordinates w).1 ∈ (outgoingBoundaryChart x d n hn i.val).target at hboundary
  rw [outgoingBoundaryChart_target] at hboundary
  have hpr : Continuous (fun z : E4 => (originalProductCoordinates z).1) :=
    continuous_fst.comp originalProductCoordinates.continuous
  have hbs := hpr.continuousAt.eventually
    (GC01.actualBoundaryCoordinateCalibration_locallyConstant x d n hn i.val
      (originalProductCoordinates w).1 hboundary)
  have hb : ContinuousAt
      (fun z : E4 => outgoingBoundaryOrientation x d n hn i.val (originalProductCoordinates z).1) w :=
    (tendsto_congr' hbs).mpr continuousAt_const
  have hd : ContinuousAt (fun z : E4 => (fderiv ℝ F z).toLinearMap.det) w := by
    apply ContinuousLinearMap.continuous_det.continuousAt.comp
    exact ((outgoingFixedOrientationChart_smooth x d n S hn anchor B hS i p).fderiv_of_isOpen (m:=0)
      F.open_source (by simp)).continuousOn.continuousAt (F.open_source.mem_nhds hw)
  exact (hs.mul hd).mul hb

theorem outgoingFixedSignedJacobian_ne_zero (i : OutgoingChartIndex x d n hn)
    (p : CapFilledCarrier x d n) (w : E4)
    (hw : letI := capFilledChartedSpace x d n hn
      w ∈ (outgoingFixedOrientationChart x d n S hn anchor B i p).source) :
    outgoingFixedSignedJacobian x d n S hn anchor B i p w ≠ 0 := by
  letI := capFilledChartedSpace x d n hn
  let e := outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
  have hc : GC01.actualFilledCoordinateCalibration x d n p (capFilledChartAt x d n hn p (e w)) ≠ 0 := by
    intro h
    have hh := GC01.actualFilledCoordinateCalibration_sq x d n p (capFilledChartAt x d n hn p (e w))
    rw [h,zero_pow (by decide)] at hh
    exact zero_ne_one hh
  have hb : outgoingBoundaryOrientation x d n hn i.val (originalProductCoordinates w).1 ≠ 0 := by
    intro h
    have hh := outgoingBoundaryOrientation_sq x d n hn i.val (originalProductCoordinates w).1
    rw [h,zero_pow (by decide)] at hh
    exact zero_ne_one hh
  exact mul_ne_zero (mul_ne_zero hc
    (outgoingFixedCapParameter_coordinate_det_ne_zero x d n S hn anchor B hS i p w hw)) hb

/-- The signed orientation law for the actual accepted cap parameter extends
from the true regular cover to every native ramification-axis point. -/
theorem outgoingFixedSignedJacobian_negative_of_regular
    (i : OutgoingChartIndex x d n hn) (p : CapFilledCarrier x d n)
    (hreg : letI := capFilledChartedSpace x d n hn
      ∀ w ∈ (outgoingFixedOrientationChart x d n S hn anchor B i p).source,
        outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i w ∈
          range (capCoverInclusion x d n) →
        outgoingFixedSignedJacobian x d n S hn anchor B i p w < 0)
    (w : E4)
    (hw : letI := capFilledChartedSpace x d n hn
      w ∈ (outgoingFixedOrientationChart x d n S hn anchor B i p).source) :
    outgoingFixedSignedJacobian x d n S hn anchor B i p w < 0 := by
  letI := capFilledChartedSpace x d n hn
  let e := outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
  let F := outgoingFixedOrientationChart x d n S hn anchor B i p
  exact partial_signed_negative_of_dense e (range (capCoverInclusion x d n))
    (outgoingCap_regular_dense x d n) F.source F.open_source (fun _ hz => hz.1)
    (outgoingFixedSignedJacobian x d n S hn anchor B i p) w hw
    (outgoingFixedSignedJacobian_continuousAt x d n S hn anchor B hS i p w hw)
    (outgoingFixedSignedJacobian_ne_zero x d n S hn anchor B hS i p w hw) hreg

#print axioms outgoingFixedSignedJacobian_negative_of_regular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
