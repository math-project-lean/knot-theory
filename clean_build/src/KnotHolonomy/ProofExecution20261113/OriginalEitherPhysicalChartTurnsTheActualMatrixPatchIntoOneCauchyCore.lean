import KnotHolonomy.ProofExecution20261113.OriginalOneSmallPhysicalWindowRetainsAllNormalizedLiftsAfterEveryFurtherRestriction
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryLocalStrongMatrixLiftsGiveThePhysicalConfigurationCauchyEstimate
import KnotHolonomy.ProofExecution20261113.OriginalFullAxisLocalStrongMatrixLiftsGiveThePhysicalConfigurationCauchyEstimate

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
open OriginalOneSmallPhysicalWindowRetainsAllNormalizedLiftsAfterEveryFurtherRestriction
open OriginalOrdinaryLocalStrongMatrixLiftsGiveThePhysicalConfigurationCauchyEstimate
open OriginalFullAxisLocalStrongMatrixLiftsGiveThePhysicalConfigurationCauchyEstimate

namespace KnotHolonomy.ProofExecution20261113.OriginalEitherPhysicalChartTurnsTheActualMatrixPatchIntoOneCauchyCore

universe u

theorem either_physical_chart_turns_the_actual_matrix_patch_into_one_cauchy_core :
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
      ∀ (u : ℕ → S.Configuration) (H : ℕ → ASDAdjoint.CovariantTensor E 1)
        (c₀ : Fin 4 → ℕ → X → Matrix2),
        (∀ n, ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (u n) (H n)) →
        (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c₀ j)) →
        (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict O, ∀ j,
          matrixRead (T i (H n) (α z) (fun _ => t • L (e j))) = c₀ j n z) →
        ∃ Z : Set M, base i ∈ interior Z ∧ IsCompact Z ∧
          ∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
            N ≤ m → N ≤ n →
            eLpNorm (fun p => (u m).val j p - (u n).val j p)
              2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε := by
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
    haxis hvalid ht hα hball hO hzero hsmall hDomain u H c₀ hPhys hStrong hMatrix
  obtain ⟨Z, hbase, hZ, _, hcuts, _⟩ :=
    one_small_physical_window_retains_all_normalized_lifts_after_every_further_restriction
      S hG hν i L t R α O haxis hvalid ht hα hball hO hzero hsmall
  obtain ⟨hY, hsurj, hYO⟩ := hcuts Z hZ (Set.Subset.refl Z)
  have hunit : O ⊆ Metric.ball (0 : X) 1 :=
    hsmall.trans (Metric.ball_subset_ball (by norm_num))
  have hImage : α '' O ⊆ Metric.ball (ctr i) R :=
    (Set.image_mono (hunit.trans Metric.ball_subset_closedBall)).trans hball
  have hR : 0 < R :=
    lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp (hImage ⟨0, hzero, rfl⟩))
  let scale : X ≃L[ℝ] X :=
    (LinearEquiv.smulOfNeZero ℝ X t ht.ne').toContinuousLinearEquiv
  let A := scale.trans L
  have hlin : ∀ z, α z = ctr i + A z := by
    intro z
    rw [hα, map_add, L.apply_symm_apply]
    rfl
  have hA : ∀ z, A z = t • L z := by
    intro z
    change L (t • z) = t • L z
    exact map_smul L t z
  have hk : k = 3 := by
    change S.order - 1 = 3
    rw [hOrder]
  have hread : ∀ z ∈ O, ∀ j, StrongReadAt k z (c₀ j) := by
    rw [hk]
    exact hStrong
  let r : Fin 4 → X → ASDAdjoint.AdjointModel := fun _ _ => 0
  have hr : ∀ j, ContDiffOn ℝ ∞ (r j) O := fun _ => contDiff_const.contDiffOn
  have hm : ∀ n, ∀ᵐ z ∂(volume : Measure X).restrict O, ∀ j,
      matrixRead (T i (H n) (α z) (fun _ => A (e j)) + r j z) = c₀ j n z := by
    intro n
    filter_upwards [hMatrix n] with z hz
    intro j
    simp only [r, add_zero, hA]
    exact hz j
  refine ⟨Z, hbase, hZ, ?_⟩
  intro j ε hε
  cases i with
  | inl a =>
    obtain ⟨N, hN⟩ :=
      the_actual_ordinary_acted_connection_has_all_unweighted_native_slots_cauchy_over_the_same_compact_patch
        S hG a R α A Z O (hDomain a rfl) hZ hY hsurj hYO hO hunit hImage hlin
        u H c₀ r hPhys hread hr hm j ε hε
    exact ⟨N, fun m n hm' hn => hN m hm' n hn⟩
  | inr s =>
    obtain ⟨N, hN⟩ :=
      the_actual_branched_acted_connection_has_all_unweighted_native_slots_cauchy_over_the_same_compact_patch
        S hG hν s (ctr (.inr s)) R α A Z O (haxis s rfl) hR hvalid hZ hY hsurj hYO
        hO hunit hImage hlin u H c₀ r hPhys hread hr hm j ε hε
    exact ⟨N, fun m n hm' hn => hN m hm' n hn⟩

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
      ∀ (u : ℕ → S.Configuration) (H : ℕ → ASDAdjoint.CovariantTensor E 1)
        (c₀ : Fin 4 → ℕ → X → Matrix2),
        (∀ n, ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (u n) (H n)) →
        (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c₀ j)) →
        (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict O, ∀ j,
          matrixRead (T i (H n) (α z) (fun _ => t • L (e j))) = c₀ j n z) →
        ∃ Z : Set M, base i ∈ interior Z ∧ IsCompact Z ∧
          ∀ j : Fin (k+1), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
            N ≤ m → N ≤ n →
            eLpNorm (fun p => (u m).val j p - (u n).val j p)
              2 (μ.restrict ((fun p : P => p.val) ⁻¹' Z)) < ENNReal.ofReal ε := either_physical_chart_turns_the_actual_matrix_patch_into_one_cauchy_core.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEitherPhysicalChartTurnsTheActualMatrixPatchIntoOneCauchyCore
