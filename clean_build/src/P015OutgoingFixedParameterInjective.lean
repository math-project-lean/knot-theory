import P015OutgoingFixedParameterMetric
import P015OutgoingFixedParameterInterior

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourcePositiveMetricGram
open KnotHolonomy.Dots.SharedGeometry
open GG41Original GG41Product GG41ProductMeasure GG41CollarMeasure
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
include hS

/-- The actual full fixed cap parameter has injective native derivative on
its entire accepted source, including every branch-axis point. -/
theorem outgoingFixedCapParameter_mfderiv_injective
    (i : OutgoingChartIndex x d n hn) (w : E4)
    (hw : w∈(outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i).source) :
    letI := capFilledChartedSpace x d n hn
    Injective (mfderiv (𝓡 4) (modelWithCornersEuclideanHalfSpace 4)
      (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i) w) := by
  letI := capFilledChartedSpace x d n hn
  let e := outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
  let D := mfderiv (𝓡 4) (modelWithCornersEuclideanHalfSpace 4) e w
  have htarget : (originalProductCoordinates w).1 ∈ (outgoingFixedBoundaryChart x d n hn i).target := by
    have hs : w ∈ outgoingFixedParameterSource x d n hn B.gamma i := by
      rwa [outgoingFixedCapParameter_source] at hw
    exact (outgoingFixedParameterSource_mem x d n hn B.gamma i ⟨w,hs⟩).1
  have hg := outgoingFixedBoundaryForm_positive_on_target x d n hn B.g B.cap_positive i
    (originalProductCoordinates w).1 htarget
  have hm := outgoingFixedCapParameterTensor_product x d n S hn anchor B hS i w hw
  intro u v huv
  by_contra huv'
  have hz : u-v≠0 := sub_ne_zero.mpr huv'
  have hcoord : originalProductCoordinates (u-v)≠0 := by
    intro h
    apply hz
    exact originalProductCoordinates.injective (by simpa using h)
  have hp := productForm_pos (outgoingFixedBoundaryForm x d n hn B.g i
    (originalProductCoordinates w).1) hg (originalProductCoordinates (u-v)) hcoord
  have he := congrArg (fun A : E4 →L[ℝ] E4 →L[ℝ] ℝ => A (u-v) (u-v)) hm
  change B.g (e w) (D (u-v)) (D (u-v)) =
    productForm (outgoingFixedBoundaryForm x d n hn B.g i (originalProductCoordinates w).1)
      (originalProductCoordinates (u-v)) (originalProductCoordinates (u-v)) at he
  have hd : D (u-v)=0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr huv
  rw [hd] at he
  simp only [map_zero] at he
  linarith

/-- Every actual original interior cap-coordinate readout has injective
ordinary four-dimensional derivative, including at the native branch axis. -/
theorem outgoingFixedCapParameter_coordinate_derivative_injective
    (i : OutgoingChartIndex x d n hn) (p : CapFilledCarrier x d n) (w : E4)
    (hw : letI := capFilledChartedSpace x d n hn
      w∈((outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i).trans
        (SourceInteriorEuclideanCharts.euclideanChart (modelWithCornersEuclideanHalfSpace 4) p)).source) :
    letI := capFilledChartedSpace x d n hn
    Injective (fderiv ℝ
      ((outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i).trans
        (SourceInteriorEuclideanCharts.euclideanChart (modelWithCornersEuclideanHalfSpace 4) p)) w) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
  let c := SourceInteriorEuclideanCharts.euclideanChart I p
  have hwe : w∈e.source := hw.1
  have hwc : e w∈c.source := hw.2
  have hs := outgoingFixedCapParameter_smoothOn x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
    (sameOutgoingAcceptedProductCap_smooth x d n S hn anchor B hS)
  have hF := (hs w hwe).contMDiffAt (e.open_source.mem_nhds hwe)
  have hc := hwc
  rw [SourceInteriorEuclideanCharts.euclideanChart_source] at hc
  have hm := actualCornerParameterTensor_coordinate_pullback I B.g p e w hF hc.1 hc.2
  have hi := outgoingFixedCapParameter_mfderiv_injective x d n S hn anchor B hS i w hwe
  let D : E4 →L[ℝ] E4 := fderiv ℝ (e.trans c) w
  let K : E4 →L[ℝ] E4 := mfderiv (𝓡 4) I e w
  intro u v huv
  by_contra huv'
  have hz : K (u-v)≠0 := by
    intro he
    apply huv'
    apply hi
    have hzero : K (u-v)=0 := he
    rw [map_sub] at hzero
    exact sub_eq_zero.mp hzero
  have hp := B.cap_positive (e w) (K (u-v)) hz
  have hd : D (u-v)=0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr huv
  have he := congrArg (fun A : E4 →L[ℝ] E4 →L[ℝ] ℝ => A (u-v) (u-v)) hm
  change B.g (e w) (K (u-v)) (K (u-v)) =
    SourceChartMetricDensity.metricChartTensor I B.g p
      (I.symm ((extChartAt I p) (e w))) (D (u-v)) (D (u-v)) at he
  rw [hd] at he
  simp only [map_zero] at he
  linarith

theorem outgoingFixedCapParameter_coordinate_det_ne_zero
    (i : OutgoingChartIndex x d n hn) (p : CapFilledCarrier x d n) (w : E4)
    (hw : letI := capFilledChartedSpace x d n hn
      w∈((outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i).trans
        (SourceInteriorEuclideanCharts.euclideanChart (modelWithCornersEuclideanHalfSpace 4) p)).source) :
    letI := capFilledChartedSpace x d n hn
    (fderiv ℝ
      ((outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i).trans
        (SourceInteriorEuclideanCharts.euclideanChart (modelWithCornersEuclideanHalfSpace 4) p)) w).toLinearMap.det ≠ 0 := by
  letI := capFilledChartedSpace x d n hn
  let D := fderiv ℝ
    ((outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i).trans
      (SourceInteriorEuclideanCharts.euclideanChart (modelWithCornersEuclideanHalfSpace 4) p)) w
  have hD : Injective D :=
    outgoingFixedCapParameter_coordinate_derivative_injective x d n S hn anchor B hS i p w hw
  let L : E4 ≃ₗ[ℝ] E4 := LinearEquiv.ofInjectiveEndo D.toLinearMap hD
  have h := (L.isUnit_det (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis).ne_zero
  rw [LinearMap.det_toMatrix] at h
  exact h

#print axioms outgoingFixedCapParameter_coordinate_det_ne_zero

#print axioms outgoingFixedCapParameter_coordinate_derivative_injective

#print axioms outgoingFixedCapParameter_mfderiv_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
