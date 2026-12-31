import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartHasTheExactHalfEnergyAtEveryPoint
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalVolumeHasItsExactInverseChartRead
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalTwoFormValueControlsAllLinearCoordinatePairs
import KnotHolonomy.ProofExecution20261113.OriginalWeightedChartPushforwardBoundsItsExactLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartHasTheExactHalfEnergyAtEveryPoint
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalVolumeHasItsExactInverseChartRead
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalTwoFormValueControlsAllLinearCoordinatePairs
open KnotHolonomy.ProofExecution20261113.OriginalWeightedChartPushforwardBoundsItsExactLocalEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartsKeepExactLocalEnergyAndPhysicalComponentBounds

universe u

private theorem real_half (d t a : ℝ) (he : a ^ 2 = 2 * t) :
    d * (Real.sqrt t) ^ 2 = d * (a ^ 2 / 2) := by
  have ht : 0 ≤ t := by linarith only [sq_nonneg a, he]
  rw [Real.sq_sqrt ht, he]
  ring

private theorem half_transfer {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} (f : Lp E 2 μ) (g : X → E) (hf : (fun q => f q) =ᵐ[μ] g)
    (W : Set (Model 4)) (Y : Set X) (p : Model 4 → X) (ρ raw : Model 4 → ℝ)
    (hW : MeasurableSet W) (hp : Measurable p) (hρ : Measurable ρ) (hpos : ∀ z, 0 < ρ z)
    (hmap : Measure.map p (((volume : Measure (Model 4)).restrict W).withDensity
      (fun z => ENNReal.ofReal (ρ z))) = μ.restrict Y)
    (hr : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict W, raw z = ρ z * (‖g (p z)‖ ^ 2 / 2)) :
    IntegrableOn raw W (volume : Measure (Model 4)) ∧
    (∫ z in W, raw z) = (∫ q in Y, ‖f q‖ ^ 2 / 2 ∂μ) ∧
    (∫ z in W, raw z) ≤ ‖f‖ ^ 2 / 2 := by
  let η := ((volume : Measure (Model 4)).restrict W).withDensity (fun z => ENNReal.ofReal (ρ z))
  have hm : ∀ᵐ y ∂Measure.map p η, f y = g y := by
    unfold η
    rw [hmap]
    exact ae_restrict_of_ae hf
  have ha : ∀ᵐ z ∂η, f (p z) = g (p z) := ae_of_ae_map hp.aemeasurable hm
  unfold η at ha
  rw [ae_withDensity_iff hρ.ennreal_ofReal] at ha
  let A := fun q => ‖f q‖ ^ 2 / 2
  have hA : Integrable A μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp
      (Lp.memLp f)).div_const 2
  have hAe : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict W,
      raw z = ((1 : ℕ) : ℝ) * ρ z * A (p z) := by
    filter_upwards [hr, ha] with z hz he
    unfold A
    rw [Nat.cast_one, one_mul, he (ENNReal.ofReal_pos.mpr (hpos z)).ne', hz]
  obtain ⟨hi, _, _, hub, heq⟩ :=
    the_weighted_chart_transfers_the_original_local_energy_with_exactly_one_degree_factor
      μ volume Y W W p ρ A raw 1 (Subset.refl W) hW hp hρ (fun z => (hpos z).le)
      hA (fun q => div_nonneg (sq_nonneg _) (by norm_num)) hmap hAe
  refine ⟨hi, ?_, ?_⟩
  · simpa only [Nat.cast_one, one_mul, A] using heq rfl
  · have hfull : (∫ q, A q ∂μ) = ‖f‖ ^ 2 / 2 := by
      unfold A
      rw [integral_div, read_integral_sq f (fun q => f q) Filter.EventuallyEq.rfl]
    simpa only [Nat.cast_one, one_mul, hfull] using hub

private theorem compact_diagonal_bound
    (g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ) (K : Set (Model 4))
    (hg : ∀ i j, ContinuousOn (fun z => g z i j) K)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ i, (Pᵀ * (g z * P)) i i ≤ B := by
  let f := fun z => Pᵀ * (g z * P)
  have hc : Continuous (fun z : K => g z.val) :=
    continuous_matrix fun i j => continuousOn_iff_continuous_domRestrict.mp (hg i j)
  have hf : ContinuousOn f K := continuousOn_iff_continuous_domRestrict.mpr
    (continuous_const.matrix_mul (hc.matrix_mul continuous_const))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro z hz i
  have he : ‖f z i i‖ ≤ ‖f z‖ := Matrix.norm_entry_le_entrywise_sup_norm (f z)
  exact (le_abs_self (f z i i)).trans
    ((Real.norm_eq_abs _).symm.le.trans (he.trans ((hM z hz).trans (le_max_right _ _))))

theorem the_same_ordinary_physical_chart_keeps_its_exact_energy_and_all_linear_component_bounds :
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
      let row := fun (H : ASDClosedGraph.TwoForm E) (z : Model 4) (i j : Fin 4) =>
        T.continuousLinearMapAt ℝ (χ.symm z) (H (χ.symm z) ![chartFrame a z i, chartFrame a z j])
      ∃ g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ,
        Measurable g ∧ (∀ z, (g z).PosDef) ∧
        (∀ i j, ContDiffOn ℝ ∞ (fun z => g z i j) χ.target) ∧
        (∀ z ∈ χ.target, g z = ASDGeometry.chartMetricGram G S.metricData.metric a z) ∧
        ∀ K : Set (Model 4), IsCompact K → K ⊆ U →
          (∀ (F : ASDClosedGraph.TwoForm E) (f : Lp ActualReadVector 2 S.measure)
            (A : Fin 4 → Model 4 → V) (D : Fin 4 → Fin 4 → Model 4 → V),
            let raw := nativeObservedEnergyDensity g A D
            ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S F) →
            (∀ᵐ z ∂(volume : Measure (Model 4)).restrict K, ∀ i j,
              curvatureRow (fun i => A i z) (fun i j => D i j z) i j = row F z i j) →
            ∀ W : Set (Model 4), MeasurableSet W → W ⊆ K →
              IntegrableOn raw W (volume : Measure (Model 4)) ∧
              (∫ z in W, raw z) = (∫ q in χ.source ∩ χ ⁻¹' W, ‖f q‖ ^ 2 / 2 ∂S.measure) ∧
              (∫ z in W, raw z) ≤ ‖f‖ ^ 2 / 2) ∧
          ∀ P : Matrix (Fin 4) (Fin 4) ℝ,
            ∃ B₀ : ℝ, 0 ≤ B₀ ∧
            ∀ (H : ASDClosedGraph.TwoForm E) (z : Model 4) (D : ℝ),
              z ∈ K → ‖readOriginalFullCurvature S H (χ.symm z)‖ ≤ D →
              ∀ i j : Fin 4,
                ‖∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • row H z a b‖ ≤ 16 * B₀ * D := by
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
  intro hG a χ T U row
  obtain ⟨g,hg,hpos,hs,heq,hpacket⟩ :=
    the_actual_ordinary_metric_gives_the_whole_positive_gram_and_each_inverse_measure_restriction
      S hG a
  refine ⟨g,hg,hpos,hs,heq,?_⟩
  intro K hK hKU
  have hKt : K ⊆ χ.target := fun z hz => (hKU hz).1
  have hread (H : ASDClosedGraph.TwoForm E) (z : Model 4) (hz : z ∈ K) :
      ‖readOriginalFullCurvature S H (χ.symm z)‖ ^ 2 =
      2 * OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare
        (g z)⁻¹ (row H z) := by
    rw [heq z (hKt hz)]
    exact the_actual_ordinary_chart_has_its_exact_ordered_half_energy_on_every_native_two_form
      S hG a z (hKU hz) H
  constructor
  · intro F f A D raw hf hrow W hW hWK
    obtain ⟨_,p,hp,hpin,hmap⟩ := hpacket W hW (hWK.trans hKt)
    let ρ := fun z => Real.sqrt (g z).det
    have hρ : Measurable ρ :=
      Real.continuous_sqrt.measurable.comp (continuous_id.matrix_det.measurable.comp hg)
    refine half_transfer f (readOriginalFullCurvature S F) hf W (χ.source ∩ χ ⁻¹' W)
      p ρ raw hW hp hρ (fun z => Real.sqrt_pos.mpr (hpos z).det_pos) hmap ?_
    filter_upwards [ae_restrict_mem hW, ae_mono (Measure.restrict_mono hWK le_rfl) hrow]
      with z hz hr
    have he : curvatureRow (fun i => A i z) (fun i j => D i j z) = row F z :=
      funext fun i => funext fun j => hr i j
    unfold raw nativeObservedEnergyDensity
    rw [hpin z hz, he]
    exact real_half (ρ z) _ _ (hread F z (hWK hz))
  · intro P
    obtain ⟨B,hB,hdiag⟩ :=
      compact_diagonal_bound g K (fun i j => (hs i j).continuousOn.mono hKt) P hK
    refine ⟨B,hB,?_⟩
    intro H z D hz hD
    have hd : 0 ≤ D := (norm_nonneg _).trans hD
    exact the_actual_physical_half_square_bounds_every_linear_coordinate_pair
      (g z) P (row H z) B D (hpos z) hB hd (hdiag z hz)
      ((hread H z hz).symm.trans_le ((sq_le_sq₀ (norm_nonneg _) hd).mpr hD))

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartsKeepExactLocalEnergyAndPhysicalComponentBounds
