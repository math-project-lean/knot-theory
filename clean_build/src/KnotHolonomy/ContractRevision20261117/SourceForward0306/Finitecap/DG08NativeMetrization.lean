import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ProjectedInteriorMargin
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Metrizable.Uniformity
open Set Topology TopologicalSpace
open scoped Manifold
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.FullContracts20261013 FloerObjects
open SourceCapBranchedCarrier SourceEndpointContracts
open SourceCapFilledCompact SourceCapFilledHausdorff
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
include hn in
theorem capFilled_metrizable : TopologicalSpace.MetrizableSpace (CapFilledCarrier x d n) := by
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI : SecondCountableTopology (EuclideanHalfSpace 4) := by
    unfold EuclideanHalfSpace
    infer_instance
  letI : SecondCountableTopology (CapFilledCarrier x d n) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) (CapFilledCarrier x d n)
  letI : WeaklyLocallyCompactSpace (CapFilledCarrier x d n) :=
    ⟨fun _ => ⟨univ,isCompact_univ,Filter.univ_mem⟩⟩
  letI : RegularSpace (CapFilledCarrier x d n) := inferInstance
  letI : T3Space (CapFilledCarrier x d n) := inferInstance
  exact metrizableSpace_of_t3_secondCountable _
#print axioms capFilled_metrizable
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
