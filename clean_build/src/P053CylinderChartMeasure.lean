import P053CylinderMetricDensity
import P053ProductChartMeasure

/-! Exact whole native cylinder chart measures for the same original
incoming and outgoing product metrics, with all original raw translates. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped Topology ENNReal ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CylinderMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open Geometry.GG41IncomingMeasure Geometry.GG41IncomingPhysicalMeasure Geometry.GG41OutgoingPhysicalMeasure
open Geometry.GG41IncomingCollarVolume
open P037ActualNative P037OriginalProduct P053CylinderDensity
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩
local instance : MeasurableSpace IncomingBoundary := borel _
local instance : BorelSpace IncomingBoundary := ⟨rfl⟩

 theorem incoming_boundary_map (i : IncomingChartIndex) :
    Measure.map (incomingFixedBoundaryChart i).symm
      ((volume.restrict (incomingFixedBoundaryChart i).target).withDensity
        (incomingFixedBoundaryDensity x d S hn i)) =
      (incomingBoundaryMeasure x d S hS hn).restrict (incomingFixedBoundaryChart i).source := by
  have hm := P053.NativeChartMeasure.map_inverse_of_image (incomingFixedBoundaryChart i)
    (incomingBoundaryMeasure x d S hS hn)
    (volume.withDensity (incomingFixedBoundaryDensity x d S hn i)) (by
      intro Q hQ hsub
      rw [withDensity_apply _ hQ]
      exact incomingBoundaryMeasure_fixedChart_gram_all x d S hS hn i Q hQ hsub)
  rw [restrict_withDensity (incomingFixedBoundaryChart i).open_target.measurableSet] at hm
  exact hm

 theorem outgoing_boundary_map (i : OutgoingChartIndex x d n hn) :
    Measure.map (outgoingFixedBoundaryChart x d n hn i).symm
      ((volume.restrict (outgoingFixedBoundaryChart x d n hn i).target).withDensity
        (outgoingFixedBoundaryDensity x d n hn G.g i)) =
      (sameOutgoingBoundaryMeasure x d n S hn anchor G).restrict
        (outgoingFixedBoundaryChart x d n hn i).source := by
  have hm := P053.NativeChartMeasure.map_inverse_of_image (outgoingFixedBoundaryChart x d n hn i)
    (sameOutgoingBoundaryMeasure x d n S hn anchor G)
    (volume.withDensity (outgoingFixedBoundaryDensity x d n hn G.g i)) (by
      intro Q hQ hsub
      rw [withDensity_apply _ hQ]
      exact sameOutgoingBoundaryMeasure_fixedChart_image x d n S hn anchor G i Q hQ hsub)
  rw [restrict_withDensity (outgoingFixedBoundaryChart x d n hn i).open_target.measurableSet] at hm
  exact hm

/-- The full incoming raw native chart has order one. Its quotient 1/n
normalization is kept in the later physical form, exactly once. -/
 theorem incoming_nativeChart_measure (ia : IncomingChartIndex × ℝ) :
    Measure.map (incomingCylinderNativeAtlas.projection ia)
      (P053.NativeChartMeasure.coordinateMeasure incomingCylinderNativeAtlas ia
        (fun z => (incomingCylinderNativeAtlas.order ia : ℝ)⁻¹ *
          I06956.metricDensity (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z)) =
      ((incomingBoundaryMeasure x d S hS hn).prod (volume : Measure ℝ)).restrict
        (incomingCylinderNativeAtlas.projection ia '' incomingCylinderNativeAtlas.domain ia) := by
  letI := incomingBoundaryMeasure_finite x d S hS hn
  letI : Nonempty IncomingBoundary := ⟨ia.1.val⟩
  have hm := P053.ProductChartMeasure.raw_inverse_parameter_measure (incomingFixedBoundaryChart ia.1)
    (incomingBoundaryMeasure x d S hS hn) (incomingFixedBoundaryDensity x d S hn ia.1)
    (incomingFixedBoundaryDensity_continuousOn x d S hS hn ia.1)
    (incoming_boundary_map x d n hn S hS ia.1) ia.2
    (fun z => ENNReal.ofReal (I06956.metricDensity (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z))
    (fun z hz => incoming_density x d n hn S hS ia z
      (by rw [incoming_domain]; exact hz))
  have hnrm : P053.NativeChartMeasure.coordinateMeasure incomingCylinderNativeAtlas ia
      (fun z => (incomingCylinderNativeAtlas.order ia : ℝ)⁻¹ *
        I06956.metricDensity (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z) =
      (volume.restrict (incomingCylinderNativeAtlas.domain ia)).withDensity
        (fun z => ENNReal.ofReal (I06956.metricDensity (P037CylinderMetric.incomingCylinder x d n hn S hS) ia z)) := by
    unfold P053.NativeChartMeasure.coordinateMeasure
    have ho : incomingCylinderNativeAtlas.order ia = 1 := rfl
    simp only [ho,Nat.cast_one,inv_one,one_mul]
  have hp : incomingCylinderNativeAtlas.projection ia =
      rawInverseParameter (incomingFixedBoundaryChart ia.1).symm ia.2 := by
    funext z
    rfl
  rw [incoming_footprint,hnrm,hp,incoming_domain]
  exact hm

/-- The outgoing raw native chart uses the same selected G.g and exact
sameOutgoingBoundaryMeasure, on its whole actual boundary-time footprint. -/
 theorem outgoing_nativeChart_measure (ia : OutgoingChartIndex x d n hn × ℝ) :
    Measure.map ((outgoingCylinderNativeAtlas x d n hn).projection ia)
      (P053.NativeChartMeasure.coordinateMeasure (outgoingCylinderNativeAtlas x d n hn) ia
        (fun z => ((outgoingCylinderNativeAtlas x d n hn).order ia : ℝ)⁻¹ *
          I06956.metricDensity (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) ia z)) =
      ((sameOutgoingBoundaryMeasure x d n S hn anchor G).prod (volume : Measure ℝ)).restrict
        ((outgoingCylinderNativeAtlas x d n hn).projection ia '' (outgoingCylinderNativeAtlas x d n hn).domain ia) := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor G
  letI : Nonempty (OutgoingBoundary x d n) := ⟨outgoingBoundaryHomeomorph x d n hn ia.1.val⟩
  have hm := P053.ProductChartMeasure.raw_inverse_parameter_measure (outgoingFixedBoundaryChart x d n hn ia.1)
    (sameOutgoingBoundaryMeasure x d n S hn anchor G) (outgoingFixedBoundaryDensity x d n hn G.g ia.1)
    (sameOutgoingFixedBoundaryDensity_continuousOn x d n S hn anchor G ia.1)
    (outgoing_boundary_map x d n hn S anchor G ia.1) ia.2
    (fun z => ENNReal.ofReal (I06956.metricDensity (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) ia z))
    (fun z hz => outgoing_density x d n hn S anchor G ia z
      (by rw [outgoing_domain]; exact hz))
  have hnrm : P053.NativeChartMeasure.coordinateMeasure (outgoingCylinderNativeAtlas x d n hn) ia
      (fun z => ((outgoingCylinderNativeAtlas x d n hn).order ia : ℝ)⁻¹ *
        I06956.metricDensity (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) ia z) =
      (volume.restrict ((outgoingCylinderNativeAtlas x d n hn).domain ia)).withDensity
        (fun z => ENNReal.ofReal (I06956.metricDensity (P037CylinderMetric.outgoingCylinder x d n hn S anchor G) ia z)) := by
    unfold P053.NativeChartMeasure.coordinateMeasure
    have ho : (outgoingCylinderNativeAtlas x d n hn).order ia = 1 := rfl
    simp only [ho,Nat.cast_one,inv_one,one_mul]
  have hp : (outgoingCylinderNativeAtlas x d n hn).projection ia =
      rawInverseParameter (outgoingFixedBoundaryChart x d n hn ia.1).symm ia.2 := by
    funext z
    rfl
  rw [outgoing_footprint,hnrm,hp,outgoing_domain]
  exact hm

#print axioms incoming_boundary_map
#print axioms outgoing_boundary_map
#print axioms incoming_nativeChart_measure
#print axioms outgoing_nativeChart_measure
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CylinderMeasure
end
