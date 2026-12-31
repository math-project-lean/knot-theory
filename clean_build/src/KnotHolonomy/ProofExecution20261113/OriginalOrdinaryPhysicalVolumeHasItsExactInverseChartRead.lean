import KnotHolonomy.ProofExecution20261113.OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalVolumeHasItsExactInverseChartRead

universe u

theorem the_actual_ordinary_metric_gives_the_whole_positive_gram_and_each_inverse_measure_restriction :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    S.GeometryConditions →
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      ∃ g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ,
        Measurable g ∧ (∀ z, (g z).PosDef) ∧
        (∀ i j, ContDiffOn ℝ ∞ (fun z => g z i j) χ.target) ∧
        (∀ z ∈ χ.target, g z = ASDGeometry.chartMetricGram G S.metricData.metric a z) ∧
        ∀ K : Set (Model 4), MeasurableSet K → K ⊆ χ.target →
          let W := χ.source ∩ χ ⁻¹' K
          let η := ((volume : Measure (Model 4)).restrict K).withDensity
            (fun z => ENNReal.ofReal (Real.sqrt (g z).det))
          MeasurableSet W ∧
          ∃ p : Model 4 → ASDGeometry.Complement G, Measurable p ∧
            (∀ z ∈ K, p z = χ.symm z) ∧ Measure.map p η = S.measure.restrict W := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro hS a χ
  let H := ASDGeometry.chartMetricGram G S.metricData.metric a
  let g := χ.target.piecewise H (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ))
  have ht : MeasurableSet χ.target := (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet
  have hs : MeasurableSet χ.source := (isOpen_extChartAt_source (I := 𝓡 4) a).measurableSet
  have hcoeff (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => H z i j) χ.target :=
    ChartMetricCoefficients.chartMetric_smooth S.metricData.metric a i j
  have hcont : ContinuousOn H χ.target := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_matrix fun i j => (hcoeff i j).continuousOn.domRestrict
  have hmeas : Measurable g := hcont.measurable_piecewise continuousOn_const ht
  have heq (z : Model 4) (hz : z ∈ χ.target) : g z = H z := by
    simp only [g, Set.piecewise, ite_eq_left hz]
  have hpos (z : Model 4) : (g z).PosDef := by
    by_cases hz : z ∈ χ.target
    · rw [heq z hz]
      exact ChartLeviCivita.chartMetric_posDef S.metricData.metric a z hz
    · have h1 : g z = 1 := by simp only [g, Set.piecewise, ite_eq_right hz]
      rw [h1]
      exact Matrix.PosDef.one
  have hsm (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => g z i j) χ.target := by
    apply (hcoeff i j).congr
    intro z hz
    rw [heq z hz]
  refine ⟨g, hmeas, hpos, hsm, heq, ?_⟩
  intro K hK hsub W η
  have hW : MeasurableSet W := by
    let c := χ.source.piecewise (fun x => χ x) (fun _ => (0 : Model 4))
    have hc : Measurable c :=
      (continuousOn_extChartAt (I := 𝓡 4) a).measurable_piecewise continuousOn_const hs
    have hset : W = χ.source ∩ c ⁻¹' K := by
      ext x
      by_cases hx : x ∈ χ.source <;> simp [W, c, hx]
    rw [hset]
    exact hs.inter (hK.preimage hc)
  let p := χ.target.piecewise (fun z => χ.symm z) (fun _ => a)
  have hp : Measurable p :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).measurable_piecewise continuousOn_const ht
  have hpin (z : Model 4) (hz : z ∈ K) : p z = χ.symm z := by
    simp only [p, Set.piecewise, ite_eq_left (hsub hz)]
  refine ⟨hW, p, hp, hpin, ?_⟩
  have he := MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure
  have hmap : Measure.map χ (S.measure.restrict W) = η := by
    have hm := Measure.restrict_map_of_aemeasurable he hK
    rw [Measure.restrict_restrict' hs, Set.inter_comm] at hm
    unfold W η
    rw [← hm, AdjointCoordinateDensity.metricVolume_map_density S.metricData.metric a
      S.measure hS.volume, MeasureTheory.restrict_withDensity hK,
      Measure.restrict_restrict_of_subset hsub]
    apply MeasureTheory.withDensity_congr_ae
    filter_upwards [ae_restrict_mem hK] with z hz
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => ENNReal.ofReal (Real.sqrt M.det))
      (heq z (hsub hz)).symm
  have hχ : AEMeasurable χ (S.measure.restrict W) :=
    he.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have hback : (p ∘ χ) =ᵐ[S.measure.restrict W] id := by
    filter_upwards [ae_restrict_mem hW] with x hx
    exact (hpin (χ x) hx.2).trans (χ.left_inv hx.1)
  rw [← hmap, AEMeasurable.map_map_of_aemeasurable hp.aemeasurable hχ,
    Measure.map_congr hback, Measure.map_id]

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalVolumeHasItsExactInverseChartRead
