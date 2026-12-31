import KnotHolonomy.ProofExecution20261113.OriginalAllAffineWordsAndScalesShareOneContinuousRead
import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryConnectionChartReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts
import KnotHolonomy.ProofExecution20261113.OriginalEveryFullAxisWindowReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameAffineReadAcceptsEveryPhysicalRepresentativeInEitherWindow

universe u

theorem the_same_affine_read_accepts_every_physical_representative_in_either_window :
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
    S.GeometryConditions → 0 < ν → k = 3 →
    ∀ (W : Set V) (c : V) (L : V ≃L[ℝ] V)
      (T : ASDAdjoint.CovariantTensor E 1 → V → Form₄),
    let O := Metric.ball (0 : V) (1 / 2)
    IsOpen W → IsCompact (closure W) → O ⊆ (fun z => c + L z) ⁻¹' W →
    ((∃ a : P,
        let χ := extChartAt (𝓡 4) a
        let θ := fun z : V => χ a + z
        let U := AdjointTensorChartReadout.chartDomain E J a
        c = 0 ∧ closure W ⊆ θ ⁻¹' U ∧
        T = fun (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
          (continuousMultilinearCurryFin1 ℝ V ASDAdjoint.AdjointModel).symm
            (anchoredHomRead ASDAdjoint.AdjointModel a H (θ z))) ∨
      (∃ (s : Completion.Surface disk) (q : V → P),
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
        closure W ⊆ U ∧
        (∀ᵐ z ∂flat₄ W, ∃ h : z ∈ Off, q z = ASDAdjoint.coverPoint ν C.chart ⟨z,h⟩) ∧
        T = fun (H : ASDAdjoint.CovariantTensor E 1) =>
          originalActualOffAxisCoverTensor E J C 1 H)) →
    ∃ Λ : Word₄ → X →L[ℝ] Lp (FullRead 1) 2 (flat₄ O),
      (∀ y : X, OrderedWeakJets O 3 (fun l => Λ l y)) ∧
      (∀ (u : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
        ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) u H →
        (fun z => Λ [] (x u) z) =ᵐ[flat₄ O] fun z =>
          fullTensorCoefficients 1 ((T H (c + L z)).compContinuousLinearMap
            (fun _ => L.toContinuousLinearMap))) ∧
      ∀ (u : ℕ → X) (t : ℕ → ℝ),
        Tendsto u atTop (𝓝 0) →
        Tendsto (fun n => t n • u n) atTop (𝓝 0) →
        ∃ G : ℕ → V → FullRead 1,
          (∀ n, Continuous (G n) ∧
            G n =ᵐ[flat₄ (Metric.closedBall (0 : V) ((1 / 2) / 2))]
              (fun z => Λ [] (u n) z)) ∧
          TendstoUniformly G (fun _ => 0) atTop ∧
          StrongReadAt 3 (0 : V) G ∧
          StrongReadAt 3 (0 : V) (fun n z => t n • G n z) ∧
          TendstoUniformlyOn (fun n z => t n • G n z) (fun _ => 0)
            atTop (Metric.ball (0 : V) ((1 / 2) / 2)) := by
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
  intro μ g A₀ D₀ k X x hG hν hk W c L T O hW hc hO hwindow
  have hread :
      ∃ R : Word₄ → X →L[ℝ] Lp (FullRead 1) 2 (flat₄ W),
        (∀ y : X, OrderedWeakJets W k (fun l => R l y)) ∧
        ∀ (u : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
          ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) u H →
          (fun z => R [] (x u) z) =ᵐ[flat₄ W] fun z => fullTensorCoefficients 1 (T H z) := by
    rcases hwindow with ⟨a, _, hs, hT⟩ | ⟨s, q, hs, hq, hT⟩
    · obtain ⟨R, _, _, hw, hz, _⟩ :=
        the_original_ordinary_tensor_and_all_smooth_core_jets_use_one_bounded_family_of_unscaled_ordered_reads
          S hG a W ∅ 0 hW hc hs isCompact_empty (empty_subset W)
      rw [hT]
      exact ⟨R, hw, hz⟩
    · obtain ⟨R, _, _, hw, hz, _⟩ :=
        the_original_full_cover_tensor_and_all_smooth_core_jets_use_one_bounded_family_of_unscaled_ordered_reads
          S hG hν s W ∅ 0 q hW hc hs isCompact_empty (empty_subset W) hq
      rw [hT]
      exact ⟨R, hw, hz⟩
  obtain ⟨R, hw, hz⟩ := hread
  have hw₃ (y : X) : OrderedWeakJets W 3 (fun l => R l y) := by
    rw [← hk]
    exact hw y
  obtain ⟨Λ, hΛ, hval, hscale⟩ :=
    all_affine_words_and_scales_share_one_continuous_read X W c L hW hO R hw₃
  refine ⟨Λ, hΛ, ?_, hscale⟩
  intro u H hphys
  exact hval (x u) (T H) (hz u H hphys)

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
    S.GeometryConditions → 0 < ν → k = 3 →
    ∀ (W : Set V) (c : V) (L : V ≃L[ℝ] V)
      (T : ASDAdjoint.CovariantTensor E 1 → V → Form₄),
    let O := Metric.ball (0 : V) (1 / 2)
    IsOpen W → IsCompact (closure W) → O ⊆ (fun z => c + L z) ⁻¹' W →
    ((∃ a : P,
        let χ := extChartAt (𝓡 4) a
        let θ := fun z : V => χ a + z
        let U := AdjointTensorChartReadout.chartDomain E J a
        c = 0 ∧ closure W ⊆ θ ⁻¹' U ∧
        T = fun (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
          (continuousMultilinearCurryFin1 ℝ V ASDAdjoint.AdjointModel).symm
            (anchoredHomRead ASDAdjoint.AdjointModel a H (θ z))) ∨
      (∃ (s : Completion.Surface disk) (q : V → P),
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
        closure W ⊆ U ∧
        (∀ᵐ z ∂flat₄ W, ∃ h : z ∈ Off, q z = ASDAdjoint.coverPoint ν C.chart ⟨z,h⟩) ∧
        T = fun (H : ASDAdjoint.CovariantTensor E 1) =>
          originalActualOffAxisCoverTensor E J C 1 H)) →
    ∃ Λ : Word₄ → X →L[ℝ] Lp (FullRead 1) 2 (flat₄ O),
      (∀ y : X, OrderedWeakJets O 3 (fun l => Λ l y)) ∧
      (∀ (u : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
        ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) u H →
        (fun z => Λ [] (x u) z) =ᵐ[flat₄ O] fun z =>
          fullTensorCoefficients 1 ((T H (c + L z)).compContinuousLinearMap
            (fun _ => L.toContinuousLinearMap))) ∧
      ∀ (u : ℕ → X) (t : ℕ → ℝ),
        Tendsto u atTop (𝓝 0) →
        Tendsto (fun n => t n • u n) atTop (𝓝 0) →
        ∃ G : ℕ → V → FullRead 1,
          (∀ n, Continuous (G n) ∧
            G n =ᵐ[flat₄ (Metric.closedBall (0 : V) ((1 / 2) / 2))]
              (fun z => Λ [] (u n) z)) ∧
          TendstoUniformly G (fun _ => 0) atTop ∧
          StrongReadAt 3 (0 : V) G ∧
          StrongReadAt 3 (0 : V) (fun n z => t n • G n z) ∧
          TendstoUniformlyOn (fun n z => t n • G n z) (fun _ => 0)
            atTop (Metric.ball (0 : V) ((1 / 2) / 2)) := the_same_affine_read_accepts_every_physical_representative_in_either_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameAffineReadAcceptsEveryPhysicalRepresentativeInEitherWindow
