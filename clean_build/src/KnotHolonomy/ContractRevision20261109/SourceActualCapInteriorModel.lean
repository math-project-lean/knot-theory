import KnotHolonomy.ContractRevision20261109.SourceInteriorEuclideanCharts
import KnotHolonomy.ContractRevision20261109.SourceCapFilledPositiveOrientation
import KnotHolonomy.ContractRevision20261109.SourceCapFilledCompact

/-
The literal interior of the SAME actual filled cap has a Euclidean E4
smooth model. Its topology is the original open-subspace topology.
The identity change of model is a genuine diffeomorphism; the inclusion
into the original H4 cap is smooth. No new cap, normal map, or diagonal
class is supplied as an assumption.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Manifold Topology
open scoped Manifold ContDiff Topology
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorModel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapFilledPositiveOrientation SourceCapFilledCompact
open SourceCapFilledHausdorff SourceInteriorEuclideanCharts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def capInteriorOpen : TopologicalSpace.Opens (CapFilledCarrier x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact interiorOpen (𝓡∂ 4)

theorem capInteriorOpen_mem (p : CapFilledCarrier x d n) :
    letI := capFilledChartedSpace x d n hn
    p ∈ capInteriorOpen x d n hn ↔ (𝓡∂ 4).IsInteriorPoint p := Iff.rfl

def capInteriorEuclideanChartedSpace : ChartedSpace E4 (capInteriorOpen x d n hn) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact interiorEuclideanChartedSpace (𝓡∂ 4)

theorem capInteriorEuclideanIsManifold :
    letI := capInteriorEuclideanChartedSpace x d n hn
    IsManifold 𝓘(ℝ,E4) ∞ (capInteriorOpen x d n hn) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact interiorEuclideanIsManifold (𝓡∂ 4)

def capInteriorModelDiffeomorph :
    letI := capFilledChartedSpace x d n hn
    letI := capInteriorEuclideanChartedSpace x d n hn
    (capInteriorOpen x d n hn) ≃ₘ^∞⟮𝓘(ℝ,E4),(𝓡∂ 4)⟯ (capInteriorOpen x d n hn) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : BoundarylessManifold (𝓡∂ 4) (capInteriorOpen x d n hn) :=
    interior_boundaryless (𝓡∂ 4) (M := CapFilledCarrier x d n)
  exact euclideanModelDiffeomorph (𝓡∂ 4)

theorem capInteriorModelDiffeomorph_value (p : capInteriorOpen x d n hn) :
    letI := capFilledChartedSpace x d n hn
    letI := capInteriorEuclideanChartedSpace x d n hn
    capInteriorModelDiffeomorph x d n hn p = p := rfl

theorem capInterior_inclusion_smooth :
    letI := capFilledChartedSpace x d n hn
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContMDiff 𝓘(ℝ,E4) (𝓡∂ 4) ∞
      (Subtype.val : capInteriorOpen x d n hn → CapFilledCarrier x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact contMDiff_subtype_val.comp (capInteriorModelDiffeomorph x d n hn).contMDiff

theorem capInterior_t2Space : T2Space (capInteriorOpen x d n hn) := by
  letI := capFilled_t2Space x d n
  infer_instance

include hn in
theorem capFilled_secondCountable : SecondCountableTopology (CapFilledCarrier x d n) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilled_compactSpace x d n hn
  letI : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {v : E4 | 0 ≤ v 0})
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4)
    (CapFilledCarrier x d n)

theorem capInterior_secondCountable : SecondCountableTopology (capInteriorOpen x d n hn) := by
  letI := capFilled_secondCountable x d n hn
  infer_instance

#print axioms capInteriorEuclideanIsManifold
#print axioms capInteriorModelDiffeomorph
#print axioms capInterior_inclusion_smooth
#print axioms capInterior_secondCountable
end KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorModel
