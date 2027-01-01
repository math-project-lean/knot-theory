import KnotHolonomy.ContractRevision20261109.SourceActualCapNormalReadout
import KnotHolonomy.ContractRevision20261109.SourceSmoothLinearInverse

/-!
Parameter smoothness of the generated actual normal quotient coordinates.
In each original cap immersion chart, a proved invertible two-dimensional
transition identifies the same global coordinates. Smooth inversion is used
only after the actual invertibility has been established.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNormalCoordinateSmooth
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open SeifertRadialPushIn (ambient ambient_contMDiff)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCoorientation SourceActualCapNormalComplement SourceActualCapNormalReadout

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capNormalFrame_clm_smooth :
    ContMDiff boundaryModel 𝓘(ℝ,(ℝ × ℝ) →L[ℝ] E4) ∞ (capNormalFrame x d) := by
  have h1 := ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E4)
    (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.contMDiff.comp
      (ambient_contMDiff (sourceCapSphereEmbedding x d))
  have h2 := ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E4)
    (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.contMDiff.comp (capTransverse_smooth x d)
  exact h1.add h2

theorem capNormalChartReadout_clm_smoothAt (p q : CapSurface x)
    (hq : q∈(capSurfaceChart x d p).source) :
    ContMDiffAt boundaryModel 𝓘(ℝ,E4 →L[ℝ] ℂ) ∞ (capNormalChartReadout x d p) q := by
  have hc := (capAmbientChart_smooth x d p).1.contDiffAt
    ((capAmbientChart x d p).open_source.mem_nhds (capAmbientChart_maps_cap x d p q hq))
  have hd := (hc.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp q
    (sourceCap x d).map.contMDiff.contMDiffAt
  have hL : ContDiff ℝ ∞ ((ContinuousLinearMap.compL ℝ E4 (Plane × ℂ) ℂ)
      (ContinuousLinearMap.snd ℝ Plane ℂ)) :=
    ((ContinuousLinearMap.compL ℝ E4 (Plane × ℂ) ℂ)
      (ContinuousLinearMap.snd ℝ Plane ℂ)).contDiff
  exact hL.contMDiff.contMDiffAt.comp q hd

theorem capNormalChartTransition_clm_smoothAt (p q : CapSurface x)
    (hq : q∈(capSurfaceChart x d p).source) :
    ContMDiffAt boundaryModel 𝓘(ℝ,(ℝ × ℝ) →L[ℝ] ℂ) ∞ (capNormalChartTransition x d p) q := by
  have hL : ContDiff ℝ ∞
      (fun u : (E4 →L[ℝ] ℂ) × ((ℝ × ℝ) →L[ℝ] E4) => u.1.comp u.2) :=
    contDiff_fst.clm_comp contDiff_snd
  exact hL.contMDiff.contMDiffAt.comp q
    ((capNormalChartReadout_clm_smoothAt x d p q hq).prodMk_space
      (capNormalFrame_clm_smooth x d).contMDiffAt)

theorem capNormalChartTransition_isInvertible (p q : CapSurface x)
    (hq : q∈(capSurfaceChart x d p).source) :
    (capNormalChartTransition x d p q).IsInvertible := by
  exact ⟨(LinearEquiv.ofBijective (capNormalChartTransition x d p q).toLinearMap
    (capNormalChartTransition_bijective x d p q hq)).toContinuousLinearEquiv,rfl⟩

theorem capNormalCoordinates_chart_formula (p q : CapSurface x)
    (hq : q∈(capSurfaceChart x d p).source) :
    capNormalCoordinates x d q=
      (capNormalChartTransition x d p q).inverse.comp (capNormalChartReadout x d p q) := by
  apply ContinuousLinearMap.ext
  intro y
  change capNormalCoordinates x d q y=
    (capNormalChartTransition x d p q).inverse (capNormalChartReadout x d p q y)
  have h := capNormalChartReadout_coordinates x d p q hq y
  have hi := capNormalChartTransition_isInvertible x d p q hq
  rw [←h,hi.inverse_apply_self]

theorem capNormalCoordinates_smooth :
    ContMDiff boundaryModel 𝓘(ℝ,E4 →L[ℝ] (ℝ × ℝ)) ∞ (capNormalCoordinates x d) := by
  intro q
  have hq := capSurfaceChart_source x d q
  have hi := capNormalChartTransition_isInvertible x d q q hq
  have hInv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (capNormalChartTransition x d q q) :=
    SourceSmoothLinearInverse.invertibleLinearInverse_contDiffAt hi
  have hinv := hInv.contMDiffAt.comp q
    (capNormalChartTransition_clm_smoothAt x d q q hq)
  have hL : ContDiff ℝ ∞
      (fun u : (ℂ →L[ℝ] (ℝ × ℝ)) × (E4 →L[ℝ] ℂ) => u.1.comp u.2) :=
    contDiff_fst.clm_comp contDiff_snd
  have hcomp := hL.contMDiff.contMDiffAt.comp q
    (hinv.prodMk_space (capNormalChartReadout_clm_smoothAt x d q q hq))
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(capSurfaceChart x d q).open_source.mem_nhds hq] with r hr
  exact capNormalCoordinates_chart_formula x d q r hr

theorem capNormalCoordinates_joint_smooth :
    ContMDiff (boundaryModel.prod 𝓘(ℝ,E4)) 𝓘(ℝ,ℝ × ℝ) ∞
      (fun q : CapSurface x × E4 => capNormalCoordinates x d q.1 q.2) :=
  ((capNormalCoordinates_smooth x d).comp contMDiff_fst).clm_apply contMDiff_snd

#print axioms capNormalCoordinates_smooth
#print axioms capNormalCoordinates_joint_smooth
end KnotHolonomy.ContractRevision20261109.SourceActualCapNormalCoordinateSmooth
