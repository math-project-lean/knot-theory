import KnotHolonomy.ProofExecution20261113.OriginalOrientedCoverReadsTheActualSelfDualPartInEveryPositiveLinearFrame
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalReadBoundsAllActualCoverComponentsOnCompactWindows
import KnotHolonomy.ProofExecution20261113.OriginalCompletedAxisRowsHaveTheirActualLocalizedPhysicalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalPairEstimatesGiveUniformSubcriticalNeighborhoods
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows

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
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
open KnotHolonomy.ProofExecution20261113.OriginalOrientedCoverReadsTheActualSelfDualPartInEveryPositiveLinearFrame
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalReadBoundsAllActualCoverComponentsOnCompactWindows
open KnotHolonomy.ProofExecution20261113.OriginalCompletedAxisRowsHaveTheirActualLocalizedPhysicalEnergy
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalPairEstimatesGiveUniformSubcriticalNeighborhoods

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisWindowsHaveUniformSmallNeighborhoodsFromTheActualPhysicalRead

universe u

theorem the_same_subcritical_axis_windows_have_uniform_small_neighborhoods_at_every_interior_point :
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
    let e := S4StereographicMetric.basis
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := S.atlas.charts s
      let c := C.chart.chart.symm (Completion.surfaceMap disk s)
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let α := S.metricData.normalConnections s
      let B := S.metricData.surfaceMetrics s
      let gC := actualCoverSmoothMetric ν B α (hG.metric.2.1.2.1 s)
      let gram := CovariantSobolev.metricGram gC
      ASDGeometry.normalProjection c = 0 → 0 < ν → 0 < R → R < Real.pi →
      Metric.closedBall c R ⊆ U →
      ∀ (K₀ O : Set (Model 4)), IsCompact K₀ → K₀ ⊆ Metric.ball c R → IsOpen O → O ⊆ K₀ →
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 S.measure) (M E₀ : ℝ),
        0 ≤ M → 0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
        (∀ n, (ν : ℝ) * (‖f n‖ ^ 2 / 2) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q‖ ≤ M) →
        ∃ (A : ℕ → Fin 4 → Model 4 → V) (D : ℕ → Fin 4 → Fin 4 → Model 4 → V),
          let μ₀ := (volume : Measure (Model 4)).restrict K₀
          let raw := fun n => nativeObservedEnergyDensity gram (A n) (D n)
          (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (D n) ∧
            (∀ i, MemLp (A n i) 4 μ₀) ∧ (∀ i j, MemLp (D n i j) 2 μ₀) ∧
            (∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀, ∀ i j,
              let y : U₀ := ⟨z,hz⟩
              curvatureRow (fun i => A n i z) (fun i j => D n i j z) i j =
                actualOrdered S s (F n) y i j) ∧
            IntegrableOn (raw n) K₀ (volume : Measure (Model 4)) ∧
            (∫ z in K₀, raw n z) ≤ (ν : ℝ) * (‖f n‖ ^ 2 / 2)) ∧
          ∀ c' ∈ O, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ Metric.closedBall c' r ⊆ O ∧
            ∀ (n : ℕ) (W : Set (Model 4)), MeasurableSet W → W ⊆ Metric.closedBall c' r →
              (∫ z in W, raw n z) < ε := by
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
  intro e hG s R C c U U₀ α B gC gram hc hν hR hπ hU K₀ O hK hKΩ hO hOK
  intro x F f M E₀ hM hE hsmall hx hf hmass hself
  choose A D rows using fun n =>
    the_original_completed_axis_rows_have_their_actual_local_and_global_physical_energy_bounds
      S hG s R hc hν hR hπ hU K₀ O hK hKΩ hO hOK (x n) (F n) (f n) (hx n) (hf n)
  let μ₀ := (volume : Measure (Model 4)).restrict K₀
  have hrow (n : ℕ) : ∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀, ∀ i j,
      curvatureRow (fun i => A n i z) (fun i j => D n i j z) i j =
        actualOrdered S s (F n) ⟨z,hz⟩ i j :=
    (rows n).2.2.2.1
  refine ⟨A,D,?_,?_⟩
  · intro n
    obtain ⟨hw,ha,hd,_,hi,_,hglob⟩ := rows n
    exact ⟨hw,ha,hd,hrow n,hi,hglob⟩
  intro c' hc'
  obtain ⟨σ,hσ,_,orient⟩ :=
    the_same_original_oriented_cover_reads_the_actual_self_dual_part_in_all_positive_coordinates
      S hG s c R hR hU
  obtain ⟨hgm,hgs,hgp,components⟩ :=
    the_original_physical_read_controls_all_cover_components_uniformly_on_compact_windows
      S hG s R hν hR hπ hU
  let Ω := Metric.ball c R
  let ρ := actualNormalizedCoverDensity ν B α
  let η := ((volume : Measure (Model 4)).restrict Ω).withDensity (fun z => ENNReal.ofReal (ρ z))
  obtain ⟨_,hρ,hpos,_,q,hq,hmap,hagree⟩ :=
    the_same_original_centered_cover_ball_has_its_actual_full_physical_packet S hG s c R hc hR hU
  let H := fun n => ASDClosedGraph.selfDualPart E S.metricData.metric (F n)
  have hpull (n : ℕ) : ∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀,
      ‖readOriginalFullCurvature S (H n) (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)‖ ≤ M := by
    have hm : ∀ᵐ y ∂Measure.map q η, ‖readOriginalFullCurvature S (H n) y‖ ≤ M := by
      rw [hmap]
      exact ae_restrict_of_ae (hself n)
    have hη : ∀ᵐ z ∂η, ∃ hz : z ∈ U₀,
        ‖readOriginalFullCurvature S (H n) (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)‖ ≤ M := by
      filter_upwards [hagree, ae_of_ae_map hq.aemeasurable hm] with z hz hbound
      obtain ⟨hz,_,heq⟩ := hz
      exact ⟨hz, heq ▸ hbound⟩
    unfold η at hη
    rw [ae_withDensity_iff hρ.continuous.measurable.ennreal_ofReal] at hη
    exact ae_mono (Measure.restrict_mono hKΩ le_rfl)
      (hη.mono fun z hz => hz (ENNReal.ofReal_pos.mpr (hpos z)).ne')
  refine the_same_subcritical_physical_rows_have_small_neighborhoods_from_actual_pointwise_projection_bounds
    (Module.finrank ℝ V) (stdOrthonormalBasis ℝ V) c' K₀ O O gram σ A D E₀
    hK hO hO (Subset.refl O) hOK hc' hσ hgm
    (fun i j => (hgs i j).continuous.continuousOn)
    (fun i j => (hgs i j).contDiffOn) (fun z _ => hgp z)
    (fun n => (rows n).1) (fun n => (rows n).2.1)
    (fun n => (rows n).2.2.2.2.1) hE
    (fun n => (rows n).2.2.2.2.2.2.trans (hmass n)) hsmall ?_
  intro L P h hdet _ _
  obtain ⟨B₀,hB₀,hcomp⟩ := components K₀ P hK
  refine ⟨16 * B₀ * M, by positivity, ?_⟩
  intro n
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Model 4))) hK.measurableSet, hrow n, hpull n] with z hz hpair hbound
  obtain ⟨hoff,hpair⟩ := hpair
  obtain ⟨_,hbound⟩ := hbound
  let w : ↥U₀ := ⟨z,hoff⟩
  have heq : curvatureRow (fun i => A n i z) (fun i j => D n i j z) =
      actualOrdered S s (F n) w := funext fun i => funext fun j => hpair i j
  intro row FL l
  unfold FL row
  rw [heq]
  exact (congrArg (fun v : ASDAdjoint.AdjointModel => ‖v‖) (orient L (F n) w hdet (hKΩ hz) l)).le.trans
    (hcomp (H n) w M hz hbound (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l))

end KnotHolonomy.ProofExecution20261113.OriginalAxisWindowsHaveUniformSmallNeighborhoodsFromTheActualPhysicalRead
