import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryPartialChart
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Actual Euclidean-three topological atlas on the SAME original F boundary.
Smooth compatibility is a separate remaining material proof, not an input. -/
def actualBoundaryChartedSpace (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    ChartedSpace (Fin 3 → ℝ) (actualBoundary x d n hn) where
  atlas := range (actualBoundaryPartialChart x d n hn)
  chartAt := actualBoundaryPartialChart x d n hn
  mem_chart_source := actualBoundaryPartialChart_center x d n hn
  chart_mem_atlas p := ⟨p,rfl⟩

#print axioms actualBoundaryChartedSpace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
