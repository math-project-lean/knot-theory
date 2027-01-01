import P015OutgoingOrientationExtension
import P015OutgoingProjectionCalibration

set_option maxHeartbeats 8000000

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceInteriorEuclideanCharts
open SourceCapTubeProjectionOrientation
open KnotHolonomy.Dots.SharedGeometry
open GG41Product GG41ProductMeasure GG41OutgoingPhysicalMeasure GC01
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)

/-- The physical projection of the literal accepted native fixed parameter. -/
def outgoingFixedPhysicalParameter (i : OutgoingChartIndex x d n hn) (w : E4) : E4 :=
  capAmbientProjection x d n
    (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i w)

include hS

/-- Ordinary physical derivative factors through the actual original native
interior coordinates. This equality is on the genuine regular cover and uses
the actual native parameter, with its unchanged accepted raw time. -/
theorem outgoingFixedPhysicalParameter_coordinate_derivative
    (i : OutgoingChartIndex x d n hn) (p : CapFilledCarrier x d n) (w : E4)
    (hw : letI := capFilledChartedSpace x d n hn
      w∈(outgoingFixedOrientationChart x d n S hn anchor B i p).source)
    (hr : outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i w∈
      range (capCoverInclusion x d n)) :
    fderiv ℝ (outgoingFixedPhysicalParameter x d n S hn anchor B i) w =
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4)
        (outgoingPhysicalChartInverse x d n hn p)
        (capFilledChartAt x d n hn p
          (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i w))).comp
      (fderiv ℝ (outgoingFixedOrientationChart x d n S hn anchor B i p) w) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
  let C := capFilledChartAt x d n hn p
  let g : E4 → EuclideanHalfSpace 4 := C ∘ e
  have hcw : e w∈(euclideanChart I p).source := hw.2
  rw [euclideanChart_source] at hcw
  have he : ContMDiffAt (𝓡 4) I ∞ e w :=
    (outgoingFixedCapParameter_smoothOn x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i
      (sameOutgoingAcceptedProductCap_smooth x d n S hn anchor B hS)).contMDiffAt
      (e.open_source.mem_nhds hw.1)
  have hc : ContMDiffAt I I ∞ C (e w) :=
    (contMDiffOn_chart (I:=I) (n:=∞) (x:=p)).contMDiffAt (C.open_source.mem_nhds hcw.1)
  have hg : ContMDiffAt (𝓡 4) I ∞ g w := hc.comp w he
  have hz : g w∈C.target := C.map_source hcw.1
  have hr' : C.symm (g w)∈range (capCoverInclusion x d n) := by
    change C.symm (C (e w))∈_
    rwa [C.left_inv hcw.1]
  have hP := outgoingPhysicalChartInverse_smoothAt x d n hn p (g w) hz hr'
  have heq : (outgoingPhysicalChartInverse x d n hn p ∘ g) =ᶠ[𝓝 w]
      outgoingFixedPhysicalParameter x d n S hn anchor B i := by
    filter_upwards [he.continuousAt.preimage_mem_nhds (C.open_source.mem_nhds hcw.1)] with z hz
    exact congrArg (capAmbientProjection x d n) (C.left_inv hz)
  have hD := (((hP.mdifferentiableAt (by simp)).hasMFDerivAt.comp w
      (hg.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq heq.symm).mfderiv
  rw [mfderiv_eq_fderiv] at hD
  have hF := (((I.contMDiff (n:=∞) (g w)).mdifferentiableAt (by simp)).hasMFDerivAt.comp w
    (hg.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [mfderiv_eq_fderiv,actualModelInclusion_tangent] at hF
  have hf : fderiv ℝ (outgoingFixedOrientationChart x d n S hn anchor B i p) w =
      mfderiv (𝓡 4) I g w := by
    change fderiv ℝ (I ∘ g) w = _
    change fderiv ℝ (I ∘ g) w = (ContinuousLinearMap.id ℝ E4).comp (mfderiv (𝓡 4) I g w) at hF
    simpa only [ContinuousLinearMap.id_comp] using hF
  rw [hf]
  exact hD

theorem outgoingFixedPhysicalParameter_coordinate_det
    (i : OutgoingChartIndex x d n hn) (p : CapFilledCarrier x d n) (w : E4)
    (hw : letI := capFilledChartedSpace x d n hn
      w∈(outgoingFixedOrientationChart x d n S hn anchor B i p).source)
    (hr : outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i w∈
      range (capCoverInclusion x d n)) :
    (fderiv ℝ (outgoingFixedPhysicalParameter x d n S hn anchor B i) w).toLinearMap.det =
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (𝓡 4)
        (outgoingPhysicalChartInverse x d n hn p)
        (capFilledChartAt x d n hn p
          (outgoingFixedCapParameter x d n hn B.gamma B.gamma_pos B.gamma_lt_width.le i w))).toLinearMap.det *
      (fderiv ℝ (outgoingFixedOrientationChart x d n S hn anchor B i p) w).toLinearMap.det := by
  rw [outgoingFixedPhysicalParameter_coordinate_derivative x d n S hn anchor B hS i p w hw hr]
  exact LinearMap.det_comp _ _

#print axioms outgoingFixedPhysicalParameter_coordinate_derivative
#print axioms outgoingFixedPhysicalParameter_coordinate_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
