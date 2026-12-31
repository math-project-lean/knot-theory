import KnotHolonomy.ProofExecution20261113.OriginalTheSameOrdinaryOrFullCoverWindowReadsEveryPhysicalOrder
import KnotHolonomy.ProofExecution20261113.OriginalTheReflectedZeroWordIsOneSmoothRepresentativeOnASingleWindow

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
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead (anchoredHomRead)
local notation "V" => EuclideanSpace ℝ (Fin 4)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (oneReadTwelve)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots (fullTensorCoefficients)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalTheSameOrdinaryOrFullCoverWindowReadsEveryPhysicalOrder
open OriginalTheReflectedZeroWordIsOneSmoothRepresentativeOnASingleWindow

local notation "Form₄" => ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) ASDAdjoint.AdjointModel
local notation "flat₄" => Measure.restrict (volume : Measure V)

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReadOnTheSameOrdinaryOrFullCoverWindow

universe u

theorem one_smooth_read_on_the_same_ordinary_or_full_cover_window :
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
    S.GeometryConditions → 0 < ν →
    ∀ m : ℕ, 4 ≤ m → ∀ H : ASDAdjoint.CovariantTensor E 1,
    (∀ k : ℕ, m ≤ k →
      ∃ x : ASDDomains.Sobolev E J S.atlas g μ A₀ D₀ 1 k,
        ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x H) →
    ∀ t : ℝ, 0 < t → ∀ (c : V)
      (T : ASDAdjoint.CovariantTensor E 1 → V → Form₄),
    let W := Metric.ball c (3 * t)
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
    let σ := oneReadTwelve color_dimension
    let Y := fun z => σ (fullTensorCoefficients 1 (T H (c + z)))
    ∃ s : ℝ, 0 < s ∧ s < t ∧
      let D := Metric.ball (0 : V) s
      ∃ f : V → EuclideanSpace ℝ (Fin 3 × Fin 4),
        (f =ᵐ[flat₄ D] Y) ∧ ContDiffOn ℝ ∞ f D ∧
        (∀ g : V → EuclideanSpace ℝ (Fin 3 × Fin 4),
          ContinuousOn g D → (g =ᵐ[flat₄ D] Y) → Set.EqOn g f D) := by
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
  intro μ g A₀ D₀ hG hν m hm H horders t ht c T W hwindow σ Y
  have hall := the_same_ordinary_or_full_cover_window_reads_every_physical_order
    S hG hν m hm H horders t ht c T hwindow
  refine the_reflected_zero_word_is_one_smooth_representative_on_a_single_window t ht Y ?_
  intro n
  obtain ⟨jets, hw, hz⟩ := hall n
  exact ⟨jets, hw, ae_restrict_of_ae (s := Metric.closedBall (0 : V) t) hz⟩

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
    S.GeometryConditions → 0 < ν →
    ∀ m : ℕ, 4 ≤ m → ∀ H : ASDAdjoint.CovariantTensor E 1,
    (∀ k : ℕ, m ≤ k →
      ∃ x : ASDDomains.Sobolev E J S.atlas g μ A₀ D₀ 1 k,
        ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x H) →
    ∀ t : ℝ, 0 < t → ∀ (c : V)
      (T : ASDAdjoint.CovariantTensor E 1 → V → Form₄),
    let W := Metric.ball c (3 * t)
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
    let σ := oneReadTwelve color_dimension
    let Y := fun z => σ (fullTensorCoefficients 1 (T H (c + z)))
    ∃ s : ℝ, 0 < s ∧ s < t ∧
      let D := Metric.ball (0 : V) s
      ∃ f : V → EuclideanSpace ℝ (Fin 3 × Fin 4),
        (f =ᵐ[flat₄ D] Y) ∧ ContDiffOn ℝ ∞ f D ∧
        (∀ g : V → EuclideanSpace ℝ (Fin 3 × Fin 4),
          ContinuousOn g D → (g =ᵐ[flat₄ D] Y) → Set.EqOn g f D) := one_smooth_read_on_the_same_ordinary_or_full_cover_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReadOnTheSameOrdinaryOrFullCoverWindow
