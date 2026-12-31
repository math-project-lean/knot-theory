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

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalRowsKeepOneActualFrameForTheEntireSequence

universe u

private theorem ordinaryJetsWithTheirAffineRows :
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
      let b := ASDDomains.coefficientBasis
      let g := S.metricData.metric
      let e := S4StereographicMetric.basis
      ∀ (x : S.Configuration) (F : ASDClosedGraph.TwoForm E),
        sameNativeWeakCurvature S x F →
        ∃ (h : ASDAdjoint.CovariantTensor E 1) (k : ASDAdjoint.CovariantTensor E 2)
          (Fref : ASDClosedGraph.TwoForm E),
          ASDDomains.PhysicalRealization E J S.atlas g S.measure
            S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h ∧
          CovariantWeakSobolev.WeakCovariantDerivative V g S.nativeAdjoint.val b h k ∧
          ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref ∧
          ASDClosedGraph.WeakCurvatureIdentity E S.measure h k Fref F ∧
          ∀ r : Fin 4 → Model 4 → V, (∀ j, ContDiffOn ℝ ∞ (r j) U) →
        let A := fun (j : Fin 4) (z : Model 4) =>
          r j z + ∑ l, CovariantWeakSobolev.tensorCoefficient V b h a ![j] l z • b l
        let D := fun (i j : Fin 4) (z : Model 4) =>
          fderiv ℝ (r j) z (e i) +
            ∑ l, CovariantWeakSobolev.weakPartialCoefficient V g S.nativeAdjoint.val b
              h k a i ![j] l z • b l
        ∀ (K O : Set (Model 4)), IsCompact K → K ⊆ U → IsOpen O → O ⊆ K →
          let μ₀ := (volume : Measure (Model 4)).restrict K
          OriginalNativeAffineWeakRows K O A D ∧ (∀ i, MemLp (A i) 4 μ₀) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG a χ T U b g e x F hF
  obtain ⟨jets, Fref, hPhys, hRef, hCurv, hWeak, _, _⟩ :=
    ActualOrderedWitnessSupport.the_same_original_completed_configuration_has_its_ordered_weak_cover_input
      S hG x F hF
  have hm : 0 < S.order - 1 := by
    have h := hG.order_admissible
    omega
  have hd := hWeak 0 hm
  have h4 :=
    CriticalOriginalSupport.the_same_actual_unweighted_completed_configuration_read_has_its_l4
      S hG x (jets 0) hPhys
  refine ⟨jets 0, jets 1, Fref, hPhys, hd, hRef, hCurv, ?_⟩
  intro r hr A D K O hK hKU hO hOK μ₀
  have hKt : K ⊆ χ.target := fun _ hz => (hKU hz).1
  have hPull :=
    (the_same_physical_ordinary_chart_transfers_all_null_sets_and_compact_moments
      S hG a K hK hKt).2 _ 4 h4.norm
  exact the_same_ordinary_weak_partial_coefficients_form_the_actual_critical_affine_rows
    S a (jets 0) (jets 1) r hd hr K O hK hKU hO hOK hPull

private theorem commonReferenceWithAllRepresentatives :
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
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E),
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        ∀ (K O : Set (Model 4)), IsCompact K → K ⊆ U → IsOpen O → O ⊆ K →
        let e := S4StereographicMetric.basis
        let b := ASDDomains.coefficientBasis
        ∃ (r : Fin 4 → Model 4 → V)
          (h : ℕ → ASDAdjoint.CovariantTensor E 1) (k : ℕ → ASDAdjoint.CovariantTensor E 2)
          (Fref : ℕ → ASDClosedGraph.TwoForm E),
          let A := fun n (j : Fin 4) (z : Model 4) =>
            r j z + ∑ l, CovariantWeakSobolev.tensorCoefficient V b (h n) a ![j] l z • b l
          let D := fun n (i j : Fin 4) (z : Model 4) =>
            fderiv ℝ (r j) z (e i) +
              ∑ l, CovariantWeakSobolev.weakPartialCoefficient V S.metricData.metric S.nativeAdjoint.val b
                (h n) (k n) a i ![j] l z • b l
          (∀ i, ContDiffOn ℝ ∞ (r i) U) ∧
          (∀ z ∈ U, ∀ i (m l : Fin ASDDomains.coefficientDimension),
            b.repr (originalModelCommutatorBilinear (r i z) (b l)) m =
              CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a i m l z) ∧
          (∀ n, ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
             S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) (h n) ∧
            CovariantWeakSobolev.WeakCovariantDerivative V S.metricData.metric S.nativeAdjoint.val b
              (h n) (k n) ∧
            ASDClosedGraph.CurvatureRepresents E S.reference.val.val (Fref n) ∧
            ASDClosedGraph.WeakCurvatureIdentity E S.measure (h n) (k n) (Fref n) (F n)) ∧
          (∀ n, OriginalNativeAffineWeakRows K O (A n) (D n)) ∧
          (∀ n i, MemLp (A n i) 4 ((volume : Measure (Model 4)).restrict K)) ∧
          (∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict K, ∀ i j,
            curvatureRow (fun i => A n i z) (fun i j => D n i j z) i j =
              T.continuousLinearMapAt ℝ (χ.symm z)
                (F n (χ.symm z) ![chartFrame a z i, chartFrame a z j])) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG a χ T U x F hF K O hK hKU hO hOK e b
  obtain ⟨r,hr,hconn,hcartan⟩ :=
    the_actual_ordinary_reference_has_the_same_coefficients_and_cartan_rows_on_the_whole_chart S a
  choose h k Fref hj using fun n => ordinaryJetsWithTheirAffineRows S hG a (x n) (F n) (hF n)
  refine ⟨r, h, k, Fref, ?_⟩
  intro A D
  have affine (n : ℕ) := (hj n).2.2.2.2 r hr K O hK hKU hO hOK
  refine ⟨hr, hconn, ?_, fun n => (affine n).1, fun n => (affine n).2, ?_⟩
  · intro n
    obtain ⟨hp, hd, href, hcurv, _⟩ := hj n
    exact ⟨hp, hd, href, hcurv⟩
  intro n
  obtain ⟨_, _, href, hcurv, _⟩ := hj n
  have htransfer :=
    (the_same_physical_ordinary_chart_transfers_all_null_sets_and_compact_moments
      S hG a K hK (fun _ hz => (hKU hz).1)).1
  unfold ASDClosedGraph.WeakCurvatureIdentity at hcurv
  have hchart := htransfer _ hcurv
  filter_upwards [ae_restrict_mem hK.measurableSet, hchart] with z hz hpoint
  have hu := hKU hz
  exact the_actual_ordinary_weak_partials_preserve_the_original_curvature_row_in_the_given_frame
    S a (h n) (k n) r (Fref n) (F n) z hu (hconn z hu) (hcartan (Fref n) href z hu) hpoint

private theorem oneOrientedBallForAllRowReadings :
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
        0 ≤ M →
        (∀ n, (fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
        (∀ n, ‖f n‖ ^ 2 / 2 ≤ E₀) →
        (∀ n, ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q‖ ≤ M) →
        let c := χ a
        ∃ (R sgn₀ : ℝ) (g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ),
          let K := Metric.closedBall c R
          0 < R ∧ K ⊆ U ∧ (sgn₀ = 1 ∨ sgn₀ = -1) ∧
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
            ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure E4).restrict K,
              let F := curvatureRow (fun i => A n i x) (fun i j => D n i j x)
              let FL := fun (i j : Fin 4) => ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b
              ∀ l : Fin 6, ‖positiveProjectedPair (Pᵀ * (g x * P)) (nativePairRead FL) l‖ ≤ M) := by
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
  intro hG a χ T U F f M E₀ hM hf hmass hself c
  obtain ⟨R,σ,hR,hKU,hσ,orient⟩ :=
    the_actual_ordinary_chart_reads_the_original_self_dual_part_in_every_positive_linear_frame
      S hG a
  let K := Metric.closedBall (χ a) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKχ : K ⊆ χ.target := hKU.trans inter_subset_left
  obtain ⟨g,hgm,hgp,hgs,hg,windows⟩ :=
    the_same_ordinary_physical_chart_keeps_its_exact_energy_and_all_linear_component_bounds S hG a
  obtain ⟨energy,components⟩ := windows K hK hKU
  refine ⟨R, σ, g, ?_⟩
  intro K'
  refine ⟨hR, hKU, hσ, hgm, hgp, hgs, hg, ?_⟩
  intro A D rows raw
  have localEnergy (n : ℕ) :=
    energy (F n) (f n) (A n) (D n) (hf n) (rows n)
  have globalEnergy (n : ℕ) := localEnergy n K hK.measurableSet (Subset.refl K)
  have transfer :=
    (the_same_physical_ordinary_chart_transfers_all_null_sets_and_compact_moments
      S hG a K hK hKχ).1
  let H := fun n => ASDClosedGraph.selfDualPart E S.metricData.metric (F n)
  have hpull (n : ℕ) := transfer
    (fun q => ‖readOriginalFullCurvature S (H n) q‖ ≤ M) (hself n)
  refine ⟨fun n => (globalEnergy n).1, fun n => (globalEnergy n).2.2.trans (hmass n),
    fun n W hw hsub => (localEnergy n W hw hsub).2.1, ?_⟩
  intro L P h hdet _ _
  obtain ⟨B₀,hB₀,hcomp⟩ := components P
  refine ⟨16 * B₀ * M, by positivity, ?_⟩
  intro n
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Model 4))) hK.measurableSet,
    rows n, hpull n] with z hz hpair hbound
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

theorem one_actual_ordinary_frame_keeps_the_completed_connection_representatives_and_every_signed_projection_bound :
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
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 S.measure) (M E₀ : ℝ),
        0 ≤ M → 0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
        (∀ n, ‖f n‖ ^ 2 / 2 ≤ E₀) →
        (∀ n, ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q‖ ≤ M) →
        let e := S4StereographicMetric.basis
        let b := ASDDomains.coefficientBasis
        let c := χ a
        ∃ (R sgn₀ : ℝ) (g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ)
          (r : Fin 4 → Model 4 → V)
          (h : ℕ → ASDAdjoint.CovariantTensor E 1) (k : ℕ → ASDAdjoint.CovariantTensor E 2)
          (Fref : ℕ → ASDClosedGraph.TwoForm E),
          let K := Metric.closedBall c R
          let O := Metric.ball c R
          let A := fun n (j : Fin 4) (z : Model 4) =>
            r j z + ∑ l, CovariantWeakSobolev.tensorCoefficient V b (h n) a ![j] l z • b l
          let D := fun n (i j : Fin 4) (z : Model 4) =>
            fderiv ℝ (r j) z (e i) +
              ∑ l, CovariantWeakSobolev.weakPartialCoefficient V S.metricData.metric S.nativeAdjoint.val b
                (h n) (k n) a i ![j] l z • b l
          let raw := fun n => nativeObservedEnergyDensity g (A n) (D n)
          0 < R ∧ K ⊆ U ∧ (sgn₀ = 1 ∨ sgn₀ = -1) ∧
          Measurable g ∧ (∀ z, (g z).PosDef) ∧
          (∀ i j, ContDiffOn ℝ ∞ (fun z => g z i j) χ.target) ∧
          (∀ z ∈ χ.target, g z = ASDGeometry.chartMetricGram G S.metricData.metric a z) ∧
          (∀ i, ContDiffOn ℝ ∞ (r i) U) ∧
          (∀ z ∈ U, ∀ i (m l : Fin ASDDomains.coefficientDimension),
            b.repr (originalModelCommutatorBilinear (r i z) (b l)) m =
              CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a i m l z) ∧
          (∀ n, ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
             S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) (h n) ∧
            CovariantWeakSobolev.WeakCovariantDerivative V S.metricData.metric S.nativeAdjoint.val b
              (h n) (k n) ∧
            ASDClosedGraph.CurvatureRepresents E S.reference.val.val (Fref n) ∧
            ASDClosedGraph.WeakCurvatureIdentity E S.measure (h n) (k n) (Fref n) (F n)) ∧
          (∀ n, OriginalNativeAffineWeakRows K O (A n) (D n)) ∧
          (∀ n i, MemLp (A n i) 4 ((volume : Measure (Model 4)).restrict K)) ∧
          (∀ n, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict K, ∀ i j,
            curvatureRow (fun i => A n i z) (fun i j => D n i j z) i j =
              T.continuousLinearMapAt ℝ (χ.symm z)
                (F n (χ.symm z) ![chartFrame a z i, chartFrame a z j])) ∧
          (∀ n, IntegrableOn (raw n) K (volume : Measure (Model 4))) ∧
          (∀ n, (∫ z in K, raw n z) ≤ E₀) ∧
          (∀ n (W : Set (Model 4)), MeasurableSet W → W ⊆ K →
            (∫ z in W, raw n z) = (∫ q in χ.source ∩ χ ⁻¹' W, ‖f n q‖ ^ 2 / 2 ∂S.measure)) ∧
          (∀ L : E4 ≃L[ℝ] E4,
            let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
            let h := fun x : E4 => Pᵀ * (g (L x) * P)
            0 < sgn₀ * P.det → P.det = LinearMap.det L.toLinearEquiv.toLinearMap → h (L.symm c) = 1 →
            ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure E4).restrict K,
              let F := curvatureRow (fun i => A n i x) (fun i j => D n i j x)
              let FL := fun (i j : Fin 4) => ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b
              ∀ l : Fin 6, ‖positiveProjectedPair (Pᵀ * (g x * P)) (nativePairRead FL) l‖ ≤ M) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hG a χ T U x F f M E₀ hM _ _ hF hf hmass hself e b c
  obtain ⟨R, σ, g, hR, hKU, hσ, hgm, hgp, hgs, hg, windows⟩ :=
    oneOrientedBallForAllRowReadings S hG a F f M E₀ hM hf hmass hself
  obtain ⟨r, h, k, Fref, hr, hconn, reps, rows, four, pair⟩ :=
    commonReferenceWithAllRepresentatives S hG a x F hF
      (Metric.closedBall c R) (Metric.ball c R) (isCompact_closedBall _ _) hKU
      Metric.isOpen_ball Metric.ball_subset_closedBall
  refine ⟨R, σ, g, r, h, k, Fref, ?_⟩
  intro K O A D raw
  exact ⟨hR, hKU, hσ, hgm, hgp, hgs, hg, hr, hconn, reps, rows, four, pair,
    windows A D pair⟩

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalRowsKeepOneActualFrameForTheEntireSequence
