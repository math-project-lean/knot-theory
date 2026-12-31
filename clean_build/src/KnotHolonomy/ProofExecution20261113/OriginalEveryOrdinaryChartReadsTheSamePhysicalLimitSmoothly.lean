import KnotHolonomy.ProofExecution20261113.OriginalTheMetricReadDetectsTheActualRankOneLimitAtEveryOrdinaryPoint
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothReadOnTheSameOrdinaryOrFullCoverWindow
import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryConnectionChartReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts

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
open OriginalASDRegularSourcePRO002RealizationDifferentialRows (NativeCoordinate)
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead (BodyValue)
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (oneReadTwelve)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots (fullTensorCoefficients)
open OriginalOneSmoothReadOnTheSameOrdinaryOrFullCoverWindow
open OriginalTheMetricReadDetectsTheActualRankOneLimitAtEveryOrdinaryPoint
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private columns_value from
  KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryConnectionChartReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryChartReadsTheSamePhysicalLimitSmoothly

universe u

private theorem twelve_columns (X : BodyHom) :
    oneReadTwelve color_dimension (fullTensorCoefficients 1
      ((continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel).symm X)) =
    bodyHomRead X := by
  rw [← columns_value X]
  change oneReadTwelve color_dimension
    ((oneReadTwelve color_dimension).symm (bodyHomRead X)) = _
  exact LinearIsometryEquiv.apply_symm_apply _ _

theorem every_ordinary_chart_reads_the_same_physical_limit_smoothly :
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
    let C (T : ASDAdjoint.CovariantTensor E 1) (q : P) : NativeCoordinate 1 :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
    let ε := fun i : ℕ => 1 / ((i : ℝ) + 1)
    ∀ B : ℕ → ASDAdjoint.CovariantTensor E 1,
    (∀ i, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (B i)) →
    (∀ i q, ‖C (B i) q - C H q‖ ≤ ε i) →
    ∀ a : P,
    ∃ s : ℝ, 0 < s ∧ ContDiffOn ℝ ∞
      (fun z => anchoredHomRead ASDAdjoint.AdjointModel a H (extChartAt (𝓡 4) a a + z))
      (Metric.ball 0 s) := by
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
  intro μ g A₀ D₀ hG hν m hm H hPhys C ε B hB hlim a
  let χ := extChartAt (𝓡 4) a
  let θ := fun z : Model 4 => χ a + z
  let U := AdjointTensorChartReadout.chartDomain E J a
  have hχ : a ∈ χ.source := mem_extChartAt_source a
  have h0 : (0 : Model 4) ∈ θ ⁻¹' U := by
    change χ a + 0 ∈ U
    rw [add_zero]
    refine ⟨χ.map_source hχ, ?_⟩
    change χ.symm (χ a) ∈ (trivializationAt ASDAdjoint.AdjointModel
      (ASDAdjoint.Fiber E) a).baseSet
    rw [χ.left_inv hχ]
    exact FiberBundle.mem_baseSet_trivializationAt ASDAdjoint.AdjointModel _ a
  have hθ : Continuous θ := continuous_const.add continuous_id
  have ho : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ho.preimage hθ).mem_nhds h0)
  let t := r / 3
  have ht : 0 < t := div_pos hr (by norm_num)
  have hW : closure (Metric.ball (0 : Model 4) (3 * t)) ⊆ θ ⁻¹' U := by
    rw [show 3 * t = r by dsimp [t]; ring]
    exact (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans hrU
  let T := fun (K : ASDAdjoint.CovariantTensor E 1) (z : Model 4) =>
    (continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel).symm
      (anchoredHomRead ASDAdjoint.AdjointModel a K (θ z))
  obtain ⟨s, hs, hst, f, hf, hdiff, _⟩ :=
    one_smooth_read_on_the_same_ordinary_or_full_cover_window
      S hG hν m hm H hPhys t ht 0 T (Or.inl ⟨a, rfl, hW, rfl⟩)
  let D := Metric.ball (0 : Model 4) s
  let A := fun z => anchoredHomRead ASDAdjoint.AdjointModel a H (θ z)
  have hD : D ⊆ θ ⁻¹' U := by
    have hst' : s ≤ 3 * t := by linarith
    exact (Metric.ball_subset_ball hst').trans (subset_closure.trans hW)
  have hae : f =ᵐ[volume.restrict D] fun z => bodyHomRead (A z) := by
    filter_upwards [hf] with z hz
    change f z = oneReadTwelve color_dimension
      (fullTensorCoefficients 1 (T H (0 + z))) at hz
    rw [zero_add] at hz
    exact hz.trans (twelve_columns (A z))
  have heq : EqOn A (fun z => bodyHomReturn (f z)) D := by
    intro z hz
    exact the_metric_read_detects_the_actual_rank_one_limit_at_every_ordinary_point
      S H B hB hlim a s hD f hdiff.continuousOn hae z hz
  have hcomp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (L : BodyValue →L[ℝ] F) : ContDiffOn ℝ ∞ (fun z => L (f z)) D :=
    L.contDiff.comp_contDiffOn hdiff
  have hret : ContDiffOn ℝ ∞ (fun z => bodyHomReturn (f z)) D :=
    hcomp (F := BodyHom) bodyHomReturn
  exact ⟨s, hs, hret.congr (fun _ hz => heq hz)⟩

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
    let C (T : ASDAdjoint.CovariantTensor E 1) (q : P) : NativeCoordinate 1 :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (T q)
    let ε := fun i : ℕ => 1 / ((i : ℝ) + 1)
    ∀ B : ℕ → ASDAdjoint.CovariantTensor E 1,
    (∀ i, CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (B i)) →
    (∀ i q, ‖C (B i) q - C H q‖ ≤ ε i) →
    ∀ a : P,
    ∃ s : ℝ, 0 < s ∧ ContDiffOn ℝ ∞
      (fun z => anchoredHomRead ASDAdjoint.AdjointModel a H (extChartAt (𝓡 4) a a + z))
      (Metric.ball 0 s) := every_ordinary_chart_reads_the_same_physical_limit_smoothly.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryChartReadsTheSamePhysicalLimitSmoothly
