import KnotHolonomy.ProofExecution20261113.OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms
import KnotHolonomy.ProofExecution20261113.OriginalTrueEndSliceDifferenceIsGloballyBoundedInThePhysicalConeFrame
import KnotHolonomy.ProofExecution20261113.OriginalActualRelativeChargesIntegrateToTheTrueFlatCubic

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
open OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms
open OriginalTrueEndSliceDifferenceIsGloballyBoundedInThePhysicalConeFrame
open OriginalActualRelativeChargesIntegrateToTheTrueFlatCubic
set_option maxHeartbeats 13500000

namespace KnotHolonomy.ProofExecution20261113.OriginalActualEndCorrectionIsTheTrueFlatCubicOnEachPhysicalSlice

universe u

theorem the_actual_end_charge_correction_reduces_to_the_flat_cubic_with_square_integrable_minors :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < (ν : ℝ) → S.GeometryConditions → S.BoundaryIsFlat →
    ∀ (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection E)
      (H : ASDClosedGraph.TwoForm E), sameNativeSmoothPrototype S a A H →
    ∀ (R : EndRestrictionOutput S (coreConnection S a))
      (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
      let k := ASDGeometry.endKnot (K := K) side
      let Z := R.connection side r hr
      let b := S.boundary side
      ∀ C : SmoothConnection k,
      let μ := endBaseVolume K ν side
      (∀ y, spatialRows ν C y = 0) →
      MemLp (spatialRows ν Z) 2 μ →
      MemLp (fun y => formRows ν Z y - formRows ν C y) 2 μ →
      MemLp (quadraticRows ν Z C) 2 μ →
      let β := fun y => formRows ν C y - formRows ν b y
      let W := fun y => inner ℝ (β y) (quadraticRows ν C b y)
      let J := fun (D : SmoothConnection k) y =>
        inner ℝ (formRows ν Z y - formRows ν D y)
          (spatialRows ν Z y - (1/3 : ℝ) • quadraticRows ν Z D y)
      MemLp β 2 μ ∧ MemLp (quadraticRows ν C b) 2 μ ∧
      Integrable (J b) μ ∧ Integrable (J C) μ ∧ Integrable W μ ∧
      (∫ y, J b y ∂μ) - (∫ y, J C y ∂μ) = -(1/3 : ℝ) * ∫ y, W y ∂μ := by
  intro K disk ν omega S G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν hS hflat a A H hA R side r hr k Z b C μ hC hZ hd hQ β W J
  obtain ⟨_, M, hM, hbound, ha, _⟩ :=
    every_actual_smooth_core_has_bounded_square_integrable_relative_rows_on_the_same_end_slice
      S hν hS a A H hA R side r hr
  have hdetect :=
    the_original_cone_frame_detects_every_matrix_entry_and_both_full_native_curvature_slots
      k ν (Nat.cast_pos.mp hν)
  have hb : ∀ y, spatialRows ν b y = 0 := (hdetect.2.2.2.2 b).mpr (hflat side)
  obtain ⟨hβ, hCb, hJb, hJC, _, hW, hdiff, hcubic⟩ :=
    the_actual_relative_charge_difference_is_the_integral_of_the_same_flat_cubic
      k ν Z b C hν hb hC hZ ha hd hQ M hM (Eventually.of_forall hbound)
  exact ⟨hβ, hCb, hJb, hJC, hW, hdiff.trans hcubic⟩

end KnotHolonomy.ProofExecution20261113.OriginalActualEndCorrectionIsTheTrueFlatCubicOnEachPhysicalSlice
