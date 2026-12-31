import KnotHolonomy.ProofExecution20261113.OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows
import KnotHolonomy.ProofExecution20261113.OriginalTrueEndSliceHasABoundedDifferenceNearEachMissingPoint

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000
open KnotHolonomy.Family.KnotComplement
open OriginalTrueEndSliceHasABoundedDifferenceNearEachMissingPoint
open OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTrueEndSliceDifferenceIsGloballyBoundedInThePhysicalConeFrame

universe u

theorem every_actual_smooth_core_has_bounded_square_integrable_relative_rows_on_the_same_end_slice :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < (ν : ℝ) → S.GeometryConditions →
    ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection E)
      (H : ASDClosedGraph.TwoForm E), sameNativeSmoothPrototype S a A H →
    ∀ (R : EndRestrictionOutput S (coreConnection S a))
      (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
      let k := ASDGeometry.endKnot (K := K) side
      let Z := R.connection side r hr
      let b := S.boundary side
      let α := fun p => formRows ν Z p - formRows ν b p
      let μ := endBaseVolume K ν side
      Continuous α ∧ ∃ M : ℝ, 0 ≤ M ∧ (∀ p, ‖α p‖ ≤ M) ∧
        MemLp α 2 μ ∧ MemLp α ⊤ μ := by
  intro K disk ν omega S G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν hS a A H hA R side r hr k Z b α μ
  have hlocal :=
    each_actual_boundary_knot_point_has_an_open_sphere_neighborhood_controlling_the_original_core_restriction
      S hS a A H hA R side r hr
  have hrows :=
    the_same_continuous_smooth_physical_difference_is_bounded_and_square_integrable_from_local_axis_control
      k ν hν Z b
  exact ⟨hrows.1, hrows.2 hlocal⟩

end KnotHolonomy.ProofExecution20261113.OriginalTrueEndSliceDifferenceIsGloballyBoundedInThePhysicalConeFrame
