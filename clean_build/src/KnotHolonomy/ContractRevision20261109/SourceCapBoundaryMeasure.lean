import KnotHolonomy.ContractRevision20261109.SourceCornerBoundaryNullMeasure
import KnotHolonomy.ContractRevision20261109.SourceHalfSpaceNullMeasure
import KnotHolonomy.ContractRevision20261109.SourceCapBranchCoordinates
import KnotHolonomy.ContractRevision20261109.SourceCapFilledCompact
import KnotHolonomy.ContractRevision20261109.SourceFiniteCoverQuotientMeasure

/-! The intrinsic boundary of the actual filled cap is null for its SAME metric measure. The full half-space cap is retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCapBoundaryMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceCapFilledHausdorff SourceCapFilledCompact
open SourceCornerChartMeasure SourceCornerChartNullMeasure SourceCapBranchCoordinates
open SourceFiniteCoverQuotientMeasure SourceCornerBoundaryNullMeasure SourceHalfSpaceNullMeasure

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem capIntrinsicBoundaryMeasure_zero :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
    letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
    let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    ∀ g : ∀ z : CapFilledCarrier x d n,
        TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z →L[ℝ] ℝ,
      ∀ σ : Measure (CapFilledCarrier x d n),
        (∀ p,σ.restrict (chartAt (EuclideanHalfSpace 4) p).source=
          cornerChartMeasure (𝓡∂ 4) volume b g p)→
        σ ((𝓡∂ 4).boundary (CapFilledCarrier x d n))=0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : MeasurableSpace (CapFilledCarrier x d n) := borel _
  letI : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
  letI := capFilled_t2Space x d n
  letI := capFilled_compactSpace x d n hn
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  dsimp only
  intro g σ hσ
  exact measure_intrinsic_boundary_zero (𝓡∂ 4) volume b g σ hσ
    actualHalfspace_frontier_measure_zero

#print axioms capIntrinsicBoundaryMeasure_zero
end KnotHolonomy.ContractRevision20261109.SourceCapBoundaryMeasure
