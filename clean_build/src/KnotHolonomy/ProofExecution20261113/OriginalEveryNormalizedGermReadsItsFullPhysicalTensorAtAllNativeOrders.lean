import KnotHolonomy.ProofExecution20261113.OriginalAllAffineWordsAndScalesShareOneContinuousRead
import KnotHolonomy.ProofExecution20261113.OriginalTheSameAffineReadAcceptsEveryPhysicalRepresentativeInEitherWindow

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

open OriginalTheSameAffineReadAcceptsEveryPhysicalRepresentativeInEitherWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryNormalizedGermReadsItsFullPhysicalTensorAtAllNativeOrders

universe u

theorem every_normalized_germ_reads_its_full_physical_tensor_at_all_native_orders :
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
    let O := Metric.ball (0 : V) (1 / 2)
    ∃ Λ : Word₄ → X →L[ℝ] Lp (FullRead 1) 2 (flat₄ O),
      (∀ y : X, OrderedWeakJets O 3 (fun l => Λ l y)) ∧
      (∀ (u : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
        ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) u H →
        (fun z => Λ [] (x u) z) =ᵐ[flat₄ O] fun z =>
          fullTensorCoefficients 1 ((read i H (α z)).compContinuousLinearMap
            (fun _ => P₁.toContinuousLinearMap))) ∧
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
  intro μ g A₀ D₀ k X x hG hν i R charts χ τ ctr valid D read hR hvalid hD P₁ α hα O
  have hk : 3 ≤ k := by
    have horder : 4 ≤ S.order := hG.order_admissible
    change 3 ≤ S.order - 1
    omega
  have hunit : O ⊆ Metric.closedBall (0 : V) 1 := by
    intro z hz
    exact Metric.mem_closedBall.mpr
      (le_trans (Metric.mem_ball.mp hz).le (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hsmall (z : V) (hz : z ∈ O) : α z ∈ Metric.ball (ctr i) R :=
    hα ⟨z, hunit hz, rfl⟩
  let Window := fun (W : Set V) (c : V)
      (T : ASDAdjoint.CovariantTensor E 1 → V → Form₄) =>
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
          originalActualOffAxisCoverTensor E J C 1 H))
  have hchoose :
      ∃ (W : Set V) (c : V) (T : ASDAdjoint.CovariantTensor E 1 → V → Form₄),
        IsOpen W ∧ IsCompact (closure W) ∧
        O ⊆ (fun z => c + P₁ z) ⁻¹' W ∧
        Window W c T ∧
        ∀ H z, T H (c + P₁ z) = read i H (α z) := by
    cases i with
    | inl a =>
      let W := Metric.ball (0 : V) R
      let θ := fun z : V => χ a a + z
      let T := fun (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
        (continuousMultilinearCurryFin1 ℝ V ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H (θ z))
      have hdist (z : V) : dist (θ z) (χ a a) = dist z 0 := by
        exact (congrArg (dist (θ z)) (add_zero (χ a a)).symm).trans
          (dist_add_left _ _ _)
      have hcl : closure W ⊆ Metric.closedBall (0 : V) R :=
        closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
      have hsub : closure W ⊆ θ ⁻¹' AdjointTensorChartReadout.chartDomain E J a := by
        intro z hz
        apply hvalid
        exact Metric.mem_closedBall.mpr
          ((hdist z).le.trans (Metric.mem_closedBall.mp (hcl hz)))
      have hmap : O ⊆ (fun z => (0 : V) + P₁ z) ⁻¹' W := by
        intro z hz
        change (0 : V) + P₁ z ∈ Metric.ball (0 : V) R
        rw [zero_add, Metric.mem_ball, ← hdist]
        exact Metric.mem_ball.mp (hsmall z hz)
      refine ⟨W, 0, T, Metric.isOpen_ball,
        (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl,
        hmap, Or.inl ⟨a, rfl, hsub, rfl⟩, ?_⟩
      intro H z
      rw [zero_add]
      rfl
    | inr s =>
      let C := charts s
      let c := ctr (.inr s)
      let W := Metric.ball c R
      let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      have hOff : ∀ᵐ z ∂flat₄ W, z ∈ Off := hD
      have hpos : (volume : Measure V) W ≠ 0 :=
        (Metric.isOpen_ball.measure_pos (volume : Measure V)
          ⟨c, Metric.mem_ball_self hR⟩).ne'
      obtain ⟨z₀, _, hz₀⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos hOff
      let q₀ : P := ASDAdjoint.coverPoint ν C.chart ⟨z₀, hz₀⟩
      let q : V → P := fun z =>
        if h : z ∈ Off then ASDAdjoint.coverPoint ν C.chart ⟨z, h⟩ else q₀
      have hq : ∀ᵐ z ∂flat₄ W,
          ∃ h : z ∈ Off, q z = ASDAdjoint.coverPoint ν C.chart ⟨z, h⟩ := by
        filter_upwards [hOff] with z hz
        exact ⟨hz, dite_eq_left hz⟩
      have hcl : closure W ⊆ Metric.closedBall c R :=
        closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
      have hsub : closure W ⊆ ASDGeometry.uniformizingSource G ν C.chart :=
        hcl.trans hvalid
      exact ⟨W, c, (fun H => originalActualOffAxisCoverTensor E J C 1 H),
        Metric.isOpen_ball,
        (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl,
        (fun {z} hz => hsmall z hz), Or.inr ⟨s, q, hsub, hq, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨W, c, T, hW, hc, hO, hwindow, heq⟩ := hchoose
  by_cases hthree : k = 3
  · obtain ⟨Λ, hΛ, hval, hscale⟩ :=
      the_same_affine_read_accepts_every_physical_representative_in_either_window
        S hG hν hthree W c P₁ T hW hc hO hwindow
    refine ⟨Λ, hΛ, ?_, hscale⟩
    intro u H hphys
    filter_upwards [hval u H hphys] with z hz
    change Λ [] (x u) z = fullTensorCoefficients 1
      ((read i H (α z)).compContinuousLinearMap (fun _ => P₁.toContinuousLinearMap))
    rw [← heq H z]
    exact hz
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
  obtain ⟨B, hw, hz⟩ := hread
  have hw₃ (y : X) : OrderedWeakJets W 3 (fun l => B l y) := by
    intro word j hlen
    exact hw y word j (lt_of_lt_of_le hlen hk)
  obtain ⟨Λ, hΛ, hval, hscale⟩ :=
    all_affine_words_and_scales_share_one_continuous_read X W c P₁ hW hO B hw₃
  refine ⟨Λ, hΛ, ?_, hscale⟩
  intro u H hphys
  filter_upwards [hval (x u) (T H) (hz u H hphys)] with z h
  change Λ [] (x u) z = fullTensorCoefficients 1
    ((read i H (α z)).compContinuousLinearMap (fun _ => P₁.toContinuousLinearMap))
  rw [← heq H z]
  exact h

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
    let O := Metric.ball (0 : V) (1 / 2)
    ∃ Λ : Word₄ → X →L[ℝ] Lp (FullRead 1) 2 (flat₄ O),
      (∀ y : X, OrderedWeakJets O 3 (fun l => Λ l y)) ∧
      (∀ (u : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
        ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) u H →
        (fun z => Λ [] (x u) z) =ᵐ[flat₄ O] fun z =>
          fullTensorCoefficients 1 ((read i H (α z)).compContinuousLinearMap
            (fun _ => P₁.toContinuousLinearMap))) ∧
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
            atTop (Metric.ball (0 : V) ((1 / 2) / 2)) := every_normalized_germ_reads_its_full_physical_tensor_at_all_native_orders.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryNormalizedGermReadsItsFullPhysicalTensorAtAllNativeOrders
