import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryOrientationReadsEveryPositivePhysicalProjection
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartsKeepExactLocalEnergyAndPhysicalComponentBounds
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalPairEstimatesGiveUniformSubcriticalNeighborhoods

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
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection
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
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryOrientationReadsEveryPositivePhysicalProjection
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartsKeepExactLocalEnergyAndPhysicalComponentBounds
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalPairEstimatesGiveUniformSubcriticalNeighborhoods

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakChartsGiveUniformSmallPhysicalNeighborhoods

universe u

theorem the_same_subcritical_ordinary_weak_charts_have_uniform_small_physical_neighborhoods :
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
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      ∀ (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 S.measure) (M E₀ : ℝ),
        0 ≤ M → 0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, (fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
        (∀ n, ‖f n‖ ^ 2 / 2 ≤ E₀) →
        (∀ n, ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q‖ ≤ M) →
        (∀ (K O : Set (Model 4)), IsCompact K → K ⊆ U → IsOpen O → O ⊆ K →
          ∀ n : ℕ, ∃ (A : Fin 4 → Model 4 → V) (D : Fin 4 → Fin 4 → Model 4 → V),
            OriginalNativeAffineWeakRows K O A D ∧
            (∀ i, MemLp (A i) 4 ((volume : Measure (Model 4)).restrict K)) ∧
            ∀ᵐ z ∂(volume : Measure (Model 4)).restrict K, ∀ i j,
              curvatureRow (fun i => A i z) (fun i j => D i j z) i j =
                T.continuousLinearMapAt ℝ (χ.symm z)
                  (F n (χ.symm z) ![chartFrame a z i, chartFrame a z j])) →
        ∀ δ : ℝ, 0 < δ →
          ∃ W : Set (ASDGeometry.Complement G), IsOpen W ∧ a ∈ W ∧
            ∀ n, (∫ q in W, ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ := by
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
  intro hG a χ T U F f M E₀ hM hE hsmall hf hmass hself supply δ hδ
  obtain ⟨R,σ,hR,hKU,hσ,orient⟩ :=
    the_actual_ordinary_chart_reads_the_original_self_dual_part_in_every_positive_linear_frame
      S hG a
  let K := Metric.closedBall (χ a) R
  let O := Metric.ball (χ a) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKχ : K ⊆ χ.target := hKU.trans inter_subset_left
  have hO : IsOpen O := Metric.isOpen_ball
  have hOK : O ⊆ K := Metric.ball_subset_closedBall
  choose A D rows using supply K O hK hKU hO hOK
  obtain ⟨g,hgm,hgp,hgs,hg,windows⟩ :=
    the_same_ordinary_physical_chart_keeps_its_exact_energy_and_all_linear_component_bounds S hG a
  obtain ⟨energy,components⟩ := windows K hK hKU
  have localEnergy (n : ℕ) :=
    energy (F n) (f n) (A n) (D n) (hf n) (rows n).2.2
  have globalEnergy (n : ℕ) := localEnergy n K hK.measurableSet (Subset.refl K)
  have transfer :=
    (the_same_physical_ordinary_chart_transfers_all_null_sets_and_compact_moments
      S hG a K hK hKχ).1
  let H := fun n => ASDClosedGraph.selfDualPart E S.metricData.metric (F n)
  have hpull (n : ℕ) := transfer
    (fun q => ‖readOriginalFullCurvature S (H n) q‖ ≤ M) (hself n)
  let raw := fun n => nativeObservedEnergyDensity g (A n) (D n)
  suffices near : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (χ a) r ⊆ O ∧
      ∀ (n : ℕ) (W : Set (Model 4)), MeasurableSet W → W ⊆ Metric.closedBall (χ a) r →
        (∫ z in W, raw n z) < δ by
    obtain ⟨r,hr,hrO,hnear⟩ := near
    let W := Metric.ball (χ a) r
    have hW : IsOpen W := Metric.isOpen_ball
    have hsub : W ⊆ Metric.closedBall (χ a) r := Metric.ball_subset_closedBall
    refine ⟨χ.source ∩ χ ⁻¹' W, ?_, ⟨mem_extChartAt_source a, Metric.mem_ball_self hr⟩, ?_⟩
    · have hχ : ContinuousOn χ χ.source := continuousOn_extChartAt a
      exact hχ.isOpen_inter_preimage (isOpen_extChartAt_source a) hW
    · intro n
      have heq := (localEnergy n W hW.measurableSet (hsub.trans (hrO.trans hOK))).2.1
      rw [← heq]
      exact hnear n W hW.measurableSet hsub
  refine the_same_subcritical_physical_rows_have_small_neighborhoods_from_actual_pointwise_projection_bounds
    (Module.finrank ℝ V) (stdOrthonormalBasis ℝ V) (χ a) K O O g σ A D E₀
    hK hO hO (Subset.refl O) hOK (Metric.mem_ball_self hR) hσ hgm
    (fun i j => (hgs i j).continuousOn.mono hKχ)
    (fun i j => (hgs i j).mono (hOK.trans hKχ)) (fun z _ => hgp z)
    (fun n => (rows n).1) (fun n => (rows n).2.1)
    (fun n => (globalEnergy n).1) hE
    (fun n => (globalEnergy n).2.2.trans (hmass n)) hsmall ?_ δ hδ
  intro L P h hdet _ _
  obtain ⟨B₀,hB₀,hcomp⟩ := components P
  refine ⟨16 * B₀ * M, by positivity, ?_⟩
  intro n
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Model 4))) hK.measurableSet,
    (rows n).2.2, hpull n] with z hz hpair hbound
  have heq : curvatureRow (fun i => A n i z) (fun i j => D n i j z) =
      fun i j => T.continuousLinearMapAt ℝ (χ.symm z)
        (F n (χ.symm z) ![chartFrame a z i, chartFrame a z j]) :=
    funext fun i => funext fun j => hpair i j
  intro row FL l
  unfold FL row
  rw [heq, hg z (hKχ hz)]
  exact (congrArg (fun v : ASDAdjoint.AdjointModel => ‖v‖)
    (orient L (F n) z hdet hz l)).le.trans
      (hcomp (H n) z M hz hbound (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l))

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakChartsGiveUniformSmallPhysicalNeighborhoods
