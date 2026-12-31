import KnotHolonomy.ProofExecution20261113.OriginalEitherPhysicalChartTurnsTheActualMatrixPatchIntoOneCauchyCore
import KnotHolonomy.ProofExecution20261113.OriginalOneStrongCenterKeepsAllItsFiniteReadingsOnASmallerBall

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalAllTheActualClosedGaugeRepresentativesHaveTheSamePhysicalCompactJetBounds
set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheActualSmoothOrbifoldCoreBoundsEachSlotOfTheSameClosedPhysicalConnection OriginalActedMatrixReadingsInTheTrueLiftGiveTheStrongUnscaledNativeOrderedGerms OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 1310000000
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalEitherPhysicalChartTurnsTheActualMatrixPatchIntoOneCauchyCore
open OriginalOneStrongCenterKeepsAllItsFiniteReadingsOnASmallerBall

namespace KnotHolonomy.ProofExecution20261113.OriginalOneMovingStrongMatrixReadingRulesOutTheChosenBadCenter

universe u

theorem one_moving_strong_matrix_reading_rules_out_the_chosen_bad_center :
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
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let M := Completion.Ambient disk
    let X := Model 4
    let e := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)
    let T := fun i : I => Sum.elim
      (fun (a : P) (H : ASDAdjoint.CovariantTensor E 1) (z : X) =>
        (continuousMultilinearCurryFin1 ℝ X ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H z))
      (fun s (H : ASDAdjoint.CovariantTensor E 1) =>
        originalActualOffAxisCoverTensor E J (S.atlas.charts s) 1 H) i
    S.GeometryConditions → 0 < ν → S.order = 4 →
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X) (O : Set X),
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      Metric.closedBall (ctr i) R ⊆ valid i →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
      IsOpen O → 0 ∈ O → O ⊆ Metric.ball (0 : X) (1 / 8) →
      (∀ a : P, i = .inl a →
        Metric.closedBall (ctr i) R ⊆ AdjointTensorChartReadout.chartDomain E J a) →
      ∀ (u : ℕ → S.Configuration) (H : ℕ → ASDAdjoint.CovariantTensor E 1),
        (∀ n, ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (u n) (H n)) →
        ∀ (ρQ : Quaternion ℝ →L[ℝ] Matrix2) (B : Fin 4 → ℕ → X → Quaternion ℝ),
        (∀ j, StrongReadAt 3 (0 : X) (B j)) →
        (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict O, ∀ j,
          matrixRead (T i (H n) (α z) (fun _ => t • L (e j))) = ρQ (B j n z)) →
        ¬ (∀ Z : Set M, base i ∈ interior Z →
          ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
            N ≤ m → N ≤ n →
            eLpNorm (fun p => (u m).val j p - (u n).val j p)
              2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel P
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g A₀ D₀ k I C base ctr valid M X e T hG hν hOrder i L t R α O
    haxis hvalid ht hα hball hO hzero hsmall hDomain u H hPhys ρQ B hStrong hMatrix hbad
  obtain ⟨δ, hδ, hsub, _, hmap⟩ :=
    one_strong_center_keeps_all_its_finite_readings_on_a_smaller_ball
      (Quaternion ℝ) 3 (0 : X) (Metric.mem_ball_self zero_lt_one) B hStrong O hO hzero
  have hδO : Metric.ball (0 : X) δ ⊆ O :=
    fun _ hz => (hsub (Metric.ball_subset_closedBall hz)).1
  have hm : ∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.ball (0 : X) δ), ∀ j,
      matrixRead (T i (H n) (α z) (fun _ => t • L (e j))) = ρQ (B j n z) :=
    fun n => ae_restrict_of_ae_restrict_of_subset hδO (hMatrix n)
  obtain ⟨Z, hbase, _, hCauchy⟩ :=
    either_physical_chart_turns_the_actual_matrix_patch_into_one_cauchy_core
      S hG hν hOrder i L t R α (Metric.ball (0 : X) δ) haxis hvalid ht hα hball
      Metric.isOpen_ball (Metric.mem_ball_self hδ) (hδO.trans hsmall) hDomain
      u H (fun j n z => ρQ (B j n z)) hPhys (hmap Matrix2 ρQ) hm
  exact hbad Z hbase hCauchy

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
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let I := P ⊕ Completion.Surface disk
    let C := fun s => (S.atlas.charts s).chart
    let base := fun i : I => Sum.elim (fun a : P => a.val) (Completion.surfaceMap disk) i
    let ctr := fun i : I => Sum.elim (fun a : P => extChartAt (𝓡 4) a a)
      (fun s => (C s).chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (extChartAt (𝓡 4) a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s)) i
    let M := Completion.Ambient disk
    let X := Model 4
    let e := fun j : Fin 4 => EuclideanSpace.single j (1 : ℝ)
    let T := fun i : I => Sum.elim
      (fun (a : P) (H : ASDAdjoint.CovariantTensor E 1) (z : X) =>
        (continuousMultilinearCurryFin1 ℝ X ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H z))
      (fun s (H : ASDAdjoint.CovariantTensor E 1) =>
        originalActualOffAxisCoverTensor E J (S.atlas.charts s) 1 H) i
    S.GeometryConditions → 0 < ν → S.order = 4 →
    ∀ (i : I) (L : X ≃L[ℝ] X) (t R : ℝ) (α : X ≃ₜ X) (O : Set X),
      (∀ s, i = .inr s → ASDGeometry.normalProjection (ctr i) = 0) →
      Metric.closedBall (ctr i) R ⊆ valid i →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
      IsOpen O → 0 ∈ O → O ⊆ Metric.ball (0 : X) (1 / 8) →
      (∀ a : P, i = .inl a →
        Metric.closedBall (ctr i) R ⊆ AdjointTensorChartReadout.chartDomain E J a) →
      ∀ (u : ℕ → S.Configuration) (H : ℕ → ASDAdjoint.CovariantTensor E 1),
        (∀ n, ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (u n) (H n)) →
        ∀ (ρQ : Quaternion ℝ →L[ℝ] Matrix2) (B : Fin 4 → ℕ → X → Quaternion ℝ),
        (∀ j, StrongReadAt 3 (0 : X) (B j)) →
        (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict O, ∀ j,
          matrixRead (T i (H n) (α z) (fun _ => t • L (e j))) = ρQ (B j n z)) →
        ¬ (∀ Z : Set M, base i ∈ interior Z →
          ¬ (∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
            N ≤ m → N ≤ n →
            eLpNorm (fun p => (u m).val j p - (u n).val j p)
              2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε)) := one_moving_strong_matrix_reading_rules_out_the_chosen_bad_center.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneMovingStrongMatrixReadingRulesOutTheChosenBadCenter
