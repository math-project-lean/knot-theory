import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualChartCalibrationFamily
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





def actualFilledPointCalibration (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p b : CapFilledCarrier x d n) : ℝ :=
  actualFilledCoordinateCalibration x d n p (capFilledChartAt x d n hn p b)

theorem actualFilledPointCalibration_neighborhood (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    ∃ U : Set (CapFilledCarrier x d n), IsOpen U ∧ p ∈ U ∧
      U ⊆ (capFilledChartAt x d n hn p).source ∧
      ∀ b ∈ U, actualFilledPointCalibration x d n hn p b =
        actualFilledPointCalibration x d n hn p p := by
  letI := capFilledChartedSpace x d n hn
  let c := capFilledChartAt x d n hn p
  have hp : p ∈ c.source := mem_chart_source (EuclideanHalfSpace 4) p
  have he := c.continuousOn.continuousAt (c.open_source.mem_nhds hp)
  have hs := he.eventually (actualFilledCoordinateCalibration_locallyConstant x d n hn p (c p) (c.map_source hp))
  obtain ⟨U,hUs,hU,hpU⟩ := mem_nhds_iff.mp (Filter.inter_mem (c.open_source.mem_nhds hp) hs)
  exact ⟨U,hU,hpU,fun b hb => (hUs hb).1,fun b hb => (hUs hb).2⟩

#print axioms actualFilledPointCalibration_neighborhood
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
