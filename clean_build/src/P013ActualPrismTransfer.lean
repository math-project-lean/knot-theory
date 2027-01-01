import P013BoundaryAmbientCoordinates
import P013HalfspaceChartChangeInterface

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
open GC01 P013SmoothPrism P013Boundary
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
  SourceActualCapInteriorModel SourceCapFilledChartedSpace

namespace P013Actual

/-- Transfer the same original ambient homotopy to the actual filled cap.
The boundary extension and every chart change are proved from the original
actual geometry; they are not premises of this theorem. -/
theorem actualChartPrismExtension
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    {X : Type} [TopologicalSpace X]
    (ι : C(X,CapFilledCarrier x d n)) (h : C(unitInterval × X,X))
    (A : ActualAuxiliaryDouble x d n hn × ℝ → ActualAuxiliaryDouble x d n hn)
    (U : Set (ActualAuxiliaryDouble x d n hn × ℝ)) :
    let W := actualGC01Data x d n hn
    letI := W.atlas
    letI := capFilledChartedSpace x d n hn
    let B := actualBoundary x d n hn
    IsOpen U →
    (∀ q : unitInterval × X, (inclusion B true (ι q.2),q.1.val) ∈ U) →
    ContMDiffOn ((𝓘(ℝ,(Fin 3 → ℝ) × ℝ)).prod 𝓘(ℝ,ℝ))
      (𝓘(ℝ,(Fin 3 → ℝ) × ℝ)) ∞ A U →
    (∀ q : unitInterval × X, A (inclusion B true (ι q.2),q.1.val) =
      inclusion B true (ι (h q))) →
    ChartPrismExtension (𝓡∂ 4) ι h := by
  dsimp only
  letI := (actualGC01Data x d n hn).atlas
  letI := capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  intro hU hUpt hA hread
  exact P013SmoothPrism.chartPrismExtension_of_ambient (𝓡∂ 4)
    (𝓘(ℝ,(Fin 3 → ℝ) × ℝ)) (actualFirstCopyInclusion x d n hn)
    (actualLocalAmbientCoordinates x d n hn) halfspaceChartChangeExtensions
    ι h A U hU hUpt hA hread

#print axioms actualChartPrismExtension
end P013Actual
end KnotHolonomy.ContractRevision20261117.SourceForward0306
