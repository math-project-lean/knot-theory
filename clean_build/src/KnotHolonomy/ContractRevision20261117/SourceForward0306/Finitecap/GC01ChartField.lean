import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01UnitInward
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Fixed original chart, not the discontinuously varying preferred chart. -/
def actualInwardChartDomain (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) : Set (EuclideanHalfSpace 4) :=
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let e := chartAt (EuclideanHalfSpace 4) p
  e.target ∩ e.symm ⁻¹' actualPositiveSpeedRegion x d n hn

theorem actualInwardChartDomain_open (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) : IsOpen (actualInwardChartDomain x d n hn p) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let e := chartAt (EuclideanHalfSpace 4) p
  exact e.symm.continuousOn.isOpen_inter_preimage e.open_target
    (actualPositiveSpeedRegion_open x d n hn)

/-- The actual halfspace vector coefficients of the normalized field in a fixed
original native chart. No extension off the halfspace is asserted here. -/
def actualInwardChartVector (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (q : EuclideanHalfSpace 4) : EuclideanSpace ℝ (Fin 4) :=
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) p
  (tangentSpaceCastModel I (e (e.symm q)))
    ((mfderivWithin I I e e.source (e.symm q))
      (actualNormalizedInwardVector x d n hn (e.symm q)))

theorem actualInwardChartDomain_boundary_center (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    (chartAt (EuclideanHalfSpace 4) p) p ∈ actualInwardChartDomain x d n hn p := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let e := chartAt (EuclideanHalfSpace 4) p
  have hps : p ∈ e.source := mem_chart_source (EuclideanHalfSpace 4) p
  refine ⟨e.map_source hps, ?_⟩
  change e.symm (e p) ∈ actualPositiveSpeedRegion x d n hn
  rw [e.left_inv hps]
  exact actualBoundary_subset_positiveSpeedRegion x d n hn hp

#print axioms actualInwardChartDomain_open
#print axioms actualInwardChartDomain_boundary_center
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
