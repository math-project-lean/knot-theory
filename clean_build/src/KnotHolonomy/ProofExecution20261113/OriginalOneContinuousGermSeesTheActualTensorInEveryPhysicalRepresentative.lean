import KnotHolonomy.ProofExecution20261113.OriginalEveryNormalizedGermReadsItsFullPhysicalTensorAtAllNativeOrders

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead (anchoredHomRead)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots (fullTensorCoefficients)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalEveryOrdinaryConnectionChartReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts
open OriginalEveryFullAxisWindowReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts
open OriginalAllAffineWordsAndScalesShareOneContinuousRead

local notation "Word₄" => List (Fin 4)
local notation "Form₄" => ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel
local notation "flat₄" => Measure.restrict (volume : Measure V)

open OriginalEveryNormalizedGermReadsItsFullPhysicalTensorAtAllNativeOrders

namespace KnotHolonomy.ProofExecution20261113.OriginalOneContinuousGermSeesTheActualTensorInEveryPhysicalRepresentative

universe u

theorem one_continuous_germ_sees_the_actual_tensor_in_every_physical_representative :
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
    let X := originalNativeSobolevSubmodule S 1 k
    let x := fun a : S.Configuration => (⟨a.val, by
      change a.val ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
      rw [show (X : Set (ASDDomains.JetSpace μ 1 k)) = _ from
        originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k]
      exact a.property⟩ : X)
    S.GeometryConditions → 0 < ν →
    ∀ (i : P ⊕ Completion.Surface disk) (R : ℝ),
    let charts := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let τ := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let ctr := fun j : P ⊕ Completion.Surface disk => Sum.elim
      (fun a : P => χ a a)
      (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
    let valid := fun j : P ⊕ Completion.Surface disk => Sum.elim
      (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (τ a).baseSet))
      (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
    let D := Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
    let read := fun (j : P ⊕ Completion.Surface disk)
        (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
      Sum.elim (fun a : P =>
        (continuousMultilinearCurryFin1 ℝ V ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H z))
        (fun s => originalActualOffAxisCoverTensor E J (charts s) 1 H z) j
    0 < R → Metric.closedBall (ctr i) R ⊆ valid i →
    (∀ᵐ z ∂flat₄ (Metric.ball (ctr i) R), z ∈ D) →
    ∀ P₁ : V ≃L[ℝ] V,
    let α := fun z : V => ctr i + P₁ z
    α '' Metric.closedBall 0 1 ⊆ Metric.ball (ctr i) R →
    ∀ (u : ℕ → S.Configuration) (t : ℕ → ℝ),
      Tendsto (fun n => x (u n)) atTop (𝓝 0) →
      Tendsto (fun n => t n • x (u n)) atTop (𝓝 0) →
      ∃ G : ℕ → V → FullRead 1,
        (∀ n, Continuous (G n) ∧
          ∀ H : ASDAdjoint.CovariantTensor E 1,
            ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (u n) H →
            G n =ᵐ[flat₄ (Metric.closedBall (0 : V) (1 / 4))]
              (fun z => fullTensorCoefficients 1
                ((read i H (α z)).compContinuousLinearMap
                  (fun _ => P₁.toContinuousLinearMap)))) ∧
        TendstoUniformly G (fun _ => 0) atTop ∧
        StrongReadAt 3 (0 : V) G ∧
        StrongReadAt 3 (0 : V) (fun n z => t n • G n z) ∧
        TendstoUniformlyOn (fun n z => t n • G n z) (fun _ => 0)
          atTop (Metric.ball (0 : V) (1 / 4)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g A₀ D₀ k X x hG hν i R charts χ τ ctr valid D read hR hvalid hD P₁ α hα u t hu ht
  obtain ⟨Λ, _, hval, hscale⟩ :=
    every_normalized_germ_reads_its_full_physical_tensor_at_all_native_orders
      S hG hν i R hR hvalid hD P₁ hα
  obtain ⟨F, hrep, hunif, hstrong, hscaled, hon⟩ :=
    hscale (fun n => x (u n)) t hu ht
  have hr : (1 / 4 : ℝ) = (1 / 2) / 2 := by norm_num
  rw [hr]
  refine ⟨F, ?_, hunif, hstrong, hscaled, hon⟩
  intro n
  refine ⟨(hrep n).1, ?_⟩
  intro H hphys
  have hsub : Metric.closedBall (0 : V) ((1 / 2) / 2) ⊆ Metric.ball (0 : V) (1 / 2) :=
    Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) / 2 < 1 / 2)
  exact (hrep n).2.trans (ae_mono (Measure.restrict_mono hsub le_rfl)
    (hval (u n) H hphys))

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
    let X := originalNativeSobolevSubmodule S 1 k
    let x := fun a : S.Configuration => (⟨a.val, by
      change a.val ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
      rw [show (X : Set (ASDDomains.JetSpace μ 1 k)) = _ from
        originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k]
      exact a.property⟩ : X)
    S.GeometryConditions → 0 < ν →
    ∀ (i : P ⊕ Completion.Surface disk) (R : ℝ),
    let charts := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let τ := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
    let ctr := fun j : P ⊕ Completion.Surface disk => Sum.elim
      (fun a : P => χ a a)
      (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
    let valid := fun j : P ⊕ Completion.Surface disk => Sum.elim
      (fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (τ a).baseSet))
      (fun s => ASDGeometry.uniformizingSource G ν (charts s).chart) j
    let D := Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDAdjoint.OffAxisSource (G := G) ν (charts s).chart) i
    let read := fun (j : P ⊕ Completion.Surface disk)
        (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
      Sum.elim (fun a : P =>
        (continuousMultilinearCurryFin1 ℝ V ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H z))
        (fun s => originalActualOffAxisCoverTensor E J (charts s) 1 H z) j
    0 < R → Metric.closedBall (ctr i) R ⊆ valid i →
    (∀ᵐ z ∂flat₄ (Metric.ball (ctr i) R), z ∈ D) →
    ∀ P₁ : V ≃L[ℝ] V,
    let α := fun z : V => ctr i + P₁ z
    α '' Metric.closedBall 0 1 ⊆ Metric.ball (ctr i) R →
    ∀ (u : ℕ → S.Configuration) (t : ℕ → ℝ),
      Tendsto (fun n => x (u n)) atTop (𝓝 0) →
      Tendsto (fun n => t n • x (u n)) atTop (𝓝 0) →
      ∃ G : ℕ → V → FullRead 1,
        (∀ n, Continuous (G n) ∧
          ∀ H : ASDAdjoint.CovariantTensor E 1,
            ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) (u n) H →
            G n =ᵐ[flat₄ (Metric.closedBall (0 : V) (1 / 4))]
              (fun z => fullTensorCoefficients 1
                ((read i H (α z)).compContinuousLinearMap
                  (fun _ => P₁.toContinuousLinearMap)))) ∧
        TendstoUniformly G (fun _ => 0) atTop ∧
        StrongReadAt 3 (0 : V) G ∧
        StrongReadAt 3 (0 : V) (fun n z => t n • G n z) ∧
        TendstoUniformlyOn (fun n z => t n • G n z) (fun _ => 0)
          atTop (Metric.ball (0 : V) (1 / 4)) := one_continuous_germ_sees_the_actual_tensor_in_every_physical_representative.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneContinuousGermSeesTheActualTensorInEveryPhysicalRepresentative
