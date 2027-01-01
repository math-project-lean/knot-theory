import DR01ActualIntersectionCarrier
import DR01ActualBoundaryLiftSmooth

noncomputable section
set_option autoImplicit false

open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The face of an actual open subset of the original filled carrier. -/
def actualOpenBoundary (V : TopologicalSpace.Opens (CapFilledCarrier x d n)) :
    TopologicalSpace.Opens (actualBoundary x d n hn) :=
  ⟨(Subtype.val : actualBoundary x d n hn → CapFilledCarrier x d n) ⁻¹' (V : Set _),
    V.isOpen.preimage continuous_subtype_val⟩

def localBoundaryInclusion (V : TopologicalSpace.Opens (CapFilledCarrier x d n)) :
    actualOpenBoundary x d n hn V → V :=
  fun b => ⟨b.val.val, b.property⟩

theorem localBoundaryInclusion_smooth (V : TopologicalSpace.Opens (CapFilledCarrier x d n)) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (modelWithCornersEuclideanHalfSpace 4) ∞
      (localBoundaryInclusion x d n hn V) := by
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let := actualBoundaryChartedSpace x d n hn
  apply (ContMDiff.subtypeVal_comp_iff V (localBoundaryInclusion x d n hn V)).mp
  exact (actualBoundary_inclusion_smooth x d n hn).comp contMDiff_subtype_val

#print axioms localBoundaryInclusion_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
