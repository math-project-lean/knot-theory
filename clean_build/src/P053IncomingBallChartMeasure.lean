import P053NativeChartMeasure
import P053LiftedChartMeasure
import P037IncomingAuxiliaryMetric
import P037IncomingAuxiliaryMeasure

/-! The original incoming full-ball chart, including its axis, has the
exact original native metric volume. Its open posting into the attached
cap retains this measure without a replacement measure assumption. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option maxRecDepth 4096
open Set Function Topology MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapChartMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourcePositiveMetricGram
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingPhysicalMeasure001
open Geometry.GG41Original Geometry.GG41IncomingMeasure Geometry.GG41CollarMeasure
open P037IncomingAuxiliary P037IncomingGeometry
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ActualIncomingNativeCap x d) := borel _
local instance : BorelSpace (ActualIncomingNativeCap x d) := ⟨rfl⟩

def incomingBallDensity (z : E4) : ℝ :=
  metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (actualParameterTensor (incomingGlobalTensor x d S hn) ballChart.symm z)

include hS in
theorem incoming_ball_inverse_measure :
    Measure.map ballChart.symm
      (((volume : Measure E4).withDensity
        (fun z => ENNReal.ofReal (incomingBallDensity x d n hn S z))).restrict ballChart.target) =
      (incomingActualMetricVolume x d S hn).restrict ballChart.source := by
  apply P053.NativeChartMeasure.map_inverse_of_image ballChart.toOpenPartialHomeomorph
  intro Q hQ hsub
  rw [withDensity_apply _ hQ]
  exact incomingActualMetricVolume_parameter_image x d S hS hn ballChart.symm Q hQ
    (ballChart.symm.injOn.mono hsub)
    (fun z hz => ballChart.symm.contMDiffOn_toFun.contMDiffAt
      (ballChart.symm.open_source.mem_nhds (hsub hz)))

theorem incoming_ball_density_native (z : E4) :
    NativeChartWeakJets.nativeMetricDensity (P037IncomingMetric.nativeMetric x d n hn S anchor G hS)
      (Sum.inl ()) z = incomingBallDensity x d n hn S z := rfl

include hS in
theorem incoming_ball_posted_measure :
    Measure.map (P037IncomingShort.charts x d G.gamma G.gamma_pos G.gamma_lt_width.le (Sum.inl ())).symm
      (((volume : Measure E4).withDensity
        (fun z => ENNReal.ofReal (incomingBallDensity x d n hn S z))).restrict ballChart.target) =
      (P037IncomingMeasure.nativeMeasure x d n hn S hS).restrict
        (P037IncomingShort.charts x d G.gamma G.gamma_pos G.gamma_lt_width.le (Sum.inl ())).source :=
  P053.LiftedChartMeasure.map_inverse_lift ballChart.toOpenPartialHomeomorph
    (capPoint x d) (capPoint_isOpenEmbedding x d)
    (incomingActualMetricVolume x d S hn) (P037IncomingMeasure.nativeMeasure x d n hn S hS)
    ((volume : Measure E4).withDensity (fun z => ENNReal.ofReal (incomingBallDensity x d n hn S z)))
    (P037IncomingMeasure.nativeMeasure_cap x d n hn S hS)
    (incoming_ball_inverse_measure x d n hn S hS)

theorem incoming_ball_atlas_measure :
    Measure.map
      ((P037IncomingShort.nativeAtlas x d G.gamma G.gamma_pos G.gamma_lt_width.le).projection (Sum.inl ()))
      (((volume : Measure E4).restrict
        ((P037IncomingShort.nativeAtlas x d G.gamma G.gamma_pos G.gamma_lt_width.le).domain (Sum.inl ()))).withDensity
        (fun z => ENNReal.ofReal (NativeChartWeakJets.nativeMetricDensity
          (P037IncomingMetric.nativeMetric x d n hn S anchor G hS) (Sum.inl ()) z))) =
      (P037IncomingMeasure.nativeMeasure x d n hn S hS).restrict
        (((P037IncomingShort.nativeAtlas x d G.gamma G.gamma_pos G.gamma_lt_width.le).projection (Sum.inl ())) ''
          ((P037IncomingShort.nativeAtlas x d G.gamma G.gamma_pos G.gamma_lt_width.le).domain (Sum.inl ()))) := by
  let e := P037IncomingShort.charts x d G.gamma G.gamma_pos G.gamma_lt_width.le (Sum.inl ())
  change Measure.map e.symm
    (((volume : Measure E4).restrict e.target).withDensity
      (fun z => ENNReal.ofReal (NativeChartWeakJets.nativeMetricDensity
        (P037IncomingMetric.nativeMetric x d n hn S anchor G hS) (Sum.inl ()) z))) =
    (P037IncomingMeasure.nativeMeasure x d n hn S hS).restrict (e.symm '' e.target)
  rw [e.symm_image_target_eq_source,← restrict_withDensity e.open_target.measurableSet]
  simp only [incoming_ball_density_native]
  exact incoming_ball_posted_measure x d n hn S anchor G hS

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapChartMeasure
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P053CapChartMeasure.incoming_ball_atlas_measure
