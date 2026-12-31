import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryOrientationReadsEveryPositivePhysicalProjection
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartsKeepExactLocalEnergyAndPhysicalComponentBounds
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameRecoversItsActualReferenceOneForm
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakCoefficientsAreTheActualAffineRows
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakPartialRowsReadTheSameNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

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
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 1400000
set_option maxHeartbeats 28000000
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryOrientationReadsEveryPositivePhysicalProjection
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartsKeepExactLocalEnergyAndPhysicalComponentBounds
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFrameRecoversItsActualReferenceOneForm
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakCoefficientsAreTheActualAffineRows
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakPartialRowsReadTheSameNativeCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryOpenWindowsKeepExactEnergyAndZeroPositiveRows

universe u

private theorem orientedBallInsideOpenSet :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    S.GeometryConditions →
    ∀ Ω : Set (ASDGeometry.Complement G), IsOpen Ω →
    ∀ a : ASDGeometry.Complement G, a ∈ Ω →
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let g := ASDGeometry.chartMetricGram G S.metricData.metric a
      let row := fun (H : ASDClosedGraph.TwoForm E) (z : Model 4) (i j : Fin 4) =>
        T.continuousLinearMapAt ℝ (χ.symm z) (H (χ.symm z) ![chartFrame a z i, chartFrame a z j])
      ∃ (R σ : ℝ), 0 < R ∧ Metric.closedBall (χ a) R ⊆ U ∧
        MapsTo χ.symm (Metric.closedBall (χ a) R) Ω ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ (L : Model 4 ≃L[ℝ] Model 4) (H : ASDClosedGraph.TwoForm E) (z : Model 4),
          let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
          let gL := Pᵀ * (g z * P)
          let FL := fun (Y : ASDClosedGraph.TwoForm E) (i j : Fin 4) =>
            ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • row Y z a b
          0 < σ * P.det → z ∈ Metric.closedBall (χ a) R →
          ∀ l : Fin 6, positiveProjectedPair gL (nativePairRead (FL H)) l =
            FL (ASDClosedGraph.selfDualPart E S.metricData.metric H)
              (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro hG Ω hΩ a ha χ T U gram row
  obtain ⟨R₀, σ, hR₀, hU, hσ, orient⟩ :=
    the_actual_ordinary_chart_reads_the_original_self_dual_part_in_every_positive_linear_frame
      S hG a
  have hsrc : a ∈ χ.source := mem_extChartAt_source a
  have ht := (isOpen_extChartAt_target a).mem_nhds (χ.map_source hsrc)
  have hi : ContinuousAt χ.symm (χ a) :=
    (continuousOn_extChartAt_symm a).continuousAt ht
  have hpre : χ.symm ⁻¹' Ω ∈ 𝓝 (χ a) := by
    apply hi.preimage_mem_nhds
    apply hΩ.mem_nhds
    rwa [χ.left_inv hsrc]
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (Metric.closedBall_mem_nhds (χ a) hR₀) hpre)
  refine ⟨R, σ, hR, fun _ hz => hU (hsub hz).1, fun _ hz => (hsub hz).2, hσ, ?_⟩
  intro L H z P gL FL hdet hz
  exact orient L H z hdet (hsub hz).1

private theorem exactMassOnEverySubwindow :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let _E := S.bundle
    let J := S.adjoint
    let _V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ Ω : Set (ASDGeometry.Complement G),
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      ∀ (K : Set (Model 4)), MapsTo χ.symm K Ω →
      ∀ (f : ℕ → Lp ActualReadVector 2 S.measure) (E₀ : ℝ),
        (∀ n, ∀ Q ⊆ Ω, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂S.measure) ≤ E₀) →
      ∀ raw : ℕ → Model 4 → ℝ,
        (∀ n (W : Set (Model 4)), MeasurableSet W → W ⊆ K →
          (∫ z in W, raw n z) = (∫ q in χ.source ∩ χ ⁻¹' W, ‖f n q‖ ^ 2 / 2 ∂S.measure)) →
        ∀ n (W : Set (Model 4)), MeasurableSet W → W ⊆ K →
          χ.source ∩ χ ⁻¹' W ⊆ Ω ∧ (∫ z in W, raw n z) ≤ E₀ := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro Ω a χ K hKΩ f E₀ hmass raw hraw n W hW hWK
  have hQ : χ.source ∩ χ ⁻¹' W ⊆ Ω := by
    intro q hq
    have hmem : χ.symm (χ q) ∈ Ω := hKΩ (hWK hq.2)
    rwa [χ.left_inv hq.1] at hmem
  refine ⟨hQ, ?_⟩
  rw [hraw n W hW hWK]
  exact hmass n _ hQ

private theorem pullZeroSelfDualReading :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let _V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    S.GeometryConditions →
    ∀ Ω : Set (ASDGeometry.Complement G),
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      ∀ (K : Set (Model 4)), IsCompact K → K ⊆ χ.target → MapsTo χ.symm K Ω →
      ∀ F : ℕ → ASDClosedGraph.TwoForm E,
        (∀ n, ∀ᵐ q ∂S.measure, q ∈ Ω → readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q = 0) →
        ∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict K,
          ‖readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) (χ.symm z)‖ ≤ 0 := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG Ω a χ K hK hKχ hKΩ F hself n
  have transfer :=
    (the_same_physical_ordinary_chart_transfers_all_null_sets_and_compact_moments
      S hG a K hK hKχ).1
  let H := ASDClosedGraph.selfDualPart E S.metricData.metric (F n)
  have hpull := transfer (fun q => q ∈ Ω → readOriginalFullCurvature S H q = 0) (hself n)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Model 4))) hK.measurableSet,
    hpull] with z hz hpoint
  have hz₀ : readOriginalFullCurvature S H (χ.symm z) = 0 := hpoint (hKΩ hz)
  change ‖readOriginalFullCurvature S H (χ.symm z)‖ ≤ 0
  rw [hz₀, norm_zero]

theorem the_same_open_ordinary_window_reads_the_exact_local_mass_and_vanishing_positive_components :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    S.GeometryConditions →
    ∀ Ω : Set (ASDGeometry.Complement G), IsOpen Ω →
    ∀ a : ASDGeometry.Complement G, a ∈ Ω →
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      ∀ (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 S.measure) (E₀ : ℝ),
        (∀ n, (fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
        (∀ n, ∀ Q ⊆ Ω, (∫ q in Q, ‖f n q‖ ^ 2 / 2 ∂S.measure) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂S.measure, q ∈ Ω → readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q = 0) →
        let c := χ a
        ∃ (R sgn₀ : ℝ) (g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ),
          let K := Metric.closedBall c R
          0 < R ∧ K ⊆ U ∧ MapsTo χ.symm K Ω ∧ (sgn₀ = 1 ∨ sgn₀ = -1) ∧
          Measurable g ∧ (∀ z, (g z).PosDef) ∧
          (∀ i j, ContDiffOn ℝ ∞ (fun z => g z i j) χ.target) ∧
          (∀ z ∈ χ.target, g z = ASDGeometry.chartMetricGram G S.metricData.metric a z) ∧
          ∀ (A : ℕ → Fin 4 → Model 4 → V) (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
          (∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict K, ∀ i j,
            curvatureRow (fun i => A n i z) (fun i j => D n i j z) i j =
              T.continuousLinearMapAt ℝ (χ.symm z)
                (F n (χ.symm z) ![chartFrame a z i, chartFrame a z j])) →
          let raw := fun n => nativeObservedEnergyDensity g (A n) (D n)
          (∀ n, IntegrableOn (raw n) K (volume : Measure (Model 4))) ∧
          (∀ n, (∫ z in K, raw n z) ≤ E₀) ∧
          (∀ n (W : Set (Model 4)), MeasurableSet W → W ⊆ K →
            (∫ z in W, raw n z) = (∫ q in χ.source ∩ χ ⁻¹' W, ‖f n q‖ ^ 2 / 2 ∂S.measure)) ∧
          (∀ L : E4 ≃L[ℝ] E4,
            let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
            let h := fun x : E4 => Pᵀ * (g (L x) * P)
            0 < sgn₀ * P.det → P.det = LinearMap.det L.toLinearEquiv.toLinearMap → h (L.symm c) = 1 →
            ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure E4).restrict K,
              let F := curvatureRow (fun i => A n i x) (fun i j => D n i j x)
              let FL := fun (i j : Fin 4) => ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b
              ∀ l : Fin 6, ‖positiveProjectedPair (Pᵀ * (g x * P)) (nativePairRead FL) l‖ ≤ 0) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG Ω hΩ a ha χ T U F f E₀ hf hmass hself c
  obtain ⟨R, σ, hR, hKU, hKΩ, hσ, orient⟩ :=
    orientedBallInsideOpenSet S hG Ω hΩ a ha
  let K := Metric.closedBall (χ a) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKχ : K ⊆ χ.target := hKU.trans inter_subset_left
  obtain ⟨g,hgm,hgp,hgs,hg,windows⟩ :=
    the_same_ordinary_physical_chart_keeps_its_exact_energy_and_all_linear_component_bounds S hG a
  obtain ⟨energy,components⟩ := windows K hK hKU
  refine ⟨R, σ, g, ?_⟩
  intro K'
  refine ⟨hR, hKU, hKΩ, hσ, hgm, hgp, hgs, hg, ?_⟩
  intro A D rows raw
  have localEnergy (n : ℕ) :=
    energy (F n) (f n) (A n) (D n) (hf n) (rows n)
  have exactRead (n : ℕ) (W : Set (Model 4)) (hw : MeasurableSet W) (hsub : W ⊆ K) :=
    (localEnergy n W hw hsub).2.1
  have bound := exactMassOnEverySubwindow S Ω a K hKΩ f E₀ hmass raw exactRead
  have hpull := pullZeroSelfDualReading S hG Ω a K hK hKχ hKΩ F hself
  let H := fun n => ASDClosedGraph.selfDualPart E S.metricData.metric (F n)
  refine ⟨fun n => (localEnergy n K hK.measurableSet (Subset.refl K)).1,
    fun n => (bound n K hK.measurableSet (Subset.refl K)).2, exactRead, ?_⟩
  intro L P h hdet _hP _hnorm n
  obtain ⟨B₀, _hB₀, hcomp⟩ := components P
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Model 4))) hK.measurableSet,
    rows n, hpull n] with z hz hpair hbound
  have heq : curvatureRow (fun i => A n i z) (fun i j => D n i j z) =
      fun i j => T.continuousLinearMapAt ℝ (χ.symm z)
        (F n (χ.symm z) ![chartFrame a z i, chartFrame a z j]) :=
    funext fun i => funext fun j => hpair i j
  intro row FL l
  unfold FL row
  rw [heq, hg z (hKχ hz)]
  have hzero := (congrArg (fun v : ASDAdjoint.AdjointModel => ‖v‖)
    (orient L (F n) z hdet hz l)).le.trans
      (hcomp (H n) z 0 hz hbound (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l))
  simpa only [mul_zero] using hzero

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryOpenWindowsKeepExactEnergyAndZeroPositiveRows
