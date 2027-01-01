import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01LinearAtlasTransport
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- The literal original F double, now in the standard ordered Euclidean
four-space. This only changes chart coordinates; not the quotient carrier,
original boundary, collar, or topology. Orientation is not asserted here. -/
def actualDoubleEuclideanChartedSpace (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    ChartedSpace (EuclideanSpace ℝ (Fin 4)) (ActualAuxiliaryDouble x d n hn) :=
  linearTransportChartedSpace tangentNormalSplit4.symm (actualDoubleSmoothChartedSpace x d n hn)

theorem actualDoubleEuclidean_isManifold (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := actualDoubleEuclideanChartedSpace x d n hn
    IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ∞
      (ActualAuxiliaryDouble x d n hn) :=
  linearTransport_isManifold tangentNormalSplit4.symm (actualDoubleSmoothChartedSpace x d n hn)
    (actualDouble_isManifold x d n hn)

/-- Actual consumer of the full smooth-atlas construction, on the SAME
literal quotient carrier as the previously proved topological properties. -/
theorem actualDouble_standard_smooth_exists (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (ActualAuxiliaryDouble x d n hn),
      letI := C
      IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ∞
        (ActualAuxiliaryDouble x d n hn) :=
  ⟨actualDoubleEuclideanChartedSpace x d n hn, actualDoubleEuclidean_isManifold x d n hn⟩

#print axioms actualDoubleEuclideanChartedSpace
#print axioms actualDoubleEuclidean_isManifold
#print axioms actualDouble_standard_smooth_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
