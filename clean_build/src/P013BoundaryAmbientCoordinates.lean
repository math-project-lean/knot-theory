import P013AmbientCoordinates
import P013BoundaryActualCoordinates
import P013BoundaryInteriorCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Set Function Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC01 P013SmoothPrism
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
  SourceActualCapInteriorModel SourceCapFilledChartedSpace

namespace P013Boundary

/-- The literal original positive-copy inclusion, with its original topology. -/
def actualFirstCopyInclusion
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) :
    C(CapFilledCarrier x d n,ActualAuxiliaryDouble x d n hn) :=
  ⟨inclusion (actualBoundary x d n hn) true,inclusion_continuous _ true⟩

/-- All actual cap points admit the open ambient coordinates required by
the original closed-simplex prism predicate. This theorem has no added
extension or chart-regularity premise. -/
theorem actualLocalAmbientCoordinates
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n) :
    let W := actualGC01Data x d n hn
    letI := W.atlas
    letI := capFilledChartedSpace x d n hn
    LocalAmbientCoordinates (𝓡∂ 4) (𝓘(ℝ,(Fin 3 → ℝ) × ℝ))
      (actualFirstCopyInclusion x d n hn) := by
  dsimp only
  intro a
  by_cases ha : a ∈ actualBoundary x d n hn
  · exact actualBoundary_localAmbientCoordinates x d n hn ⟨a,ha⟩
  · exact actualInterior_localAmbientCoordinates x d n hn a ha

#print axioms actualLocalAmbientCoordinates
end P013Boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306
