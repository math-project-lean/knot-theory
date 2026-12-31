import KnotHolonomy.ProofExecution20261113.OriginalTheLiteralZeroSlotHasItsTwelveSquareIntegrableAxisCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalOneChosenAxisCorrectionHasItsLiteralNativeZeroSlotAndNorm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 178000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
open OriginalASDMeasuredPRO002AxisHigherNativeWeakReads
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead

open OriginalTheLiteralZeroSlotHasItsTwelveSquareIntegrableAxisCoordinates
open OriginalOneChosenAxisCorrectionHasItsLiteralNativeZeroSlotAndNorm
namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenAxisCorrectionEntersThePhysicalTwelveRowSystem

universe u

theorem the_same_chosen_axis_correction_enters_the_physical_twelve_row_system :
∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
    ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      let F := fun q : P => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
      let e := fun q : P => CovariantSobolev.metricFrame g q
      ∀ (j : ASDAdjoint.CovariantTensor E 0)
        (y : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) (d : ℝ),
        (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
        (∀ᵐ q ∂μ, ∀ i, T q ![e q i] = y q i • j q 0) →
        (∀ᵐ q ∂μ, ‖F q‖ ^ 2 = d ^ 2 * ‖y q‖ ^ 2) ∧
        MemLp F 2 μ ∧
        ∀ (s : Completion.Surface disk) (_q0 : P) (center : V) (L : V ≃L[ℝ] V)
          (W : Set V),
          let C := S.atlas.charts s
          let U := ASDGeometry.uniformizingSource G ν C.chart
          let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
          let coord := fun z : V => center + L z
          let What := coord ⁻¹' W
          let flatHat := (volume : Measure V).restrict What
          IsOpen W → IsCompact (closure W) → closure W ⊆ U →
          let θ := actualOriginalNativeTensorRawCoverRead E C 1 T
          let u := fun z : V => tensorBodyRead
            ((θ (coord z)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
          MemLp u 2 flatHat ∧
          ContDiffOn ℝ ∞ u (coord ⁻¹' Off) ∧
          ∀ (z : V) (r : Fin 3 × Fin 4), u z r =
            (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
              (θ (coord z) (fun _ => L (EuclideanSpace.basisFun (Fin 4) ℝ r.2)))
              (Fin.cast color_dimension.symm r.1) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel _
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g A D hGeom hFrame hν T hT F e j y d hj hTj
  obtain ⟨hsq, hmem, x, hx⟩ :=
    one_chosen_axis_correction_has_its_literal_native_zero_slot_and_norm
      S hGeom hFrame hν T hT j y d hj hTj
  refine ⟨hsq, hmem, ?_⟩
  intro s q0 center L W C U Off coord What flatHat hW hCompact hWU
  exact the_literal_zero_slot_has_its_twelve_square_integrable_axis_coordinates
    S hν hGeom s q0 center L W hW hCompact hWU T hT x hx

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let A := S.reference.val.val
    let D := S.nativeAdjoint
    S.GeometryConditions → ActualSourceFrameReads S → 0 < ν →
    ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      let F := fun q : P => CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
      let e := fun q : P => CovariantSobolev.metricFrame g q
      ∀ (j : ASDAdjoint.CovariantTensor E 0)
        (y : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) (d : ℝ),
        (∀ᵐ q ∂μ, ‖j q 0‖ = d) →
        (∀ᵐ q ∂μ, ∀ i, T q ![e q i] = y q i • j q 0) →
        (∀ᵐ q ∂μ, ‖F q‖ ^ 2 = d ^ 2 * ‖y q‖ ^ 2) ∧
        MemLp F 2 μ ∧
        ∀ (s : Completion.Surface disk) (_q0 : P) (center : V) (L : V ≃L[ℝ] V)
          (W : Set V),
          let C := S.atlas.charts s
          let U := ASDGeometry.uniformizingSource G ν C.chart
          let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
          let coord := fun z : V => center + L z
          let What := coord ⁻¹' W
          let flatHat := (volume : Measure V).restrict What
          IsOpen W → IsCompact (closure W) → closure W ⊆ U →
          let θ := actualOriginalNativeTensorRawCoverRead E C 1 T
          let u := fun z : V => tensorBodyRead
            ((θ (coord z)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
          MemLp u 2 flatHat ∧
          ContDiffOn ℝ ∞ u (coord ⁻¹' Off) ∧
          ∀ (z : V) (r : Fin 3 × Fin 4), u z r =
            (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
              (θ (coord z) (fun _ => L (EuclideanSpace.basisFun (Fin 4) ℝ r.2)))
              (Fin.cast color_dimension.symm r.1) := the_same_chosen_axis_correction_enters_the_physical_twelve_row_system.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameChosenAxisCorrectionEntersThePhysicalTwelveRowSystem
