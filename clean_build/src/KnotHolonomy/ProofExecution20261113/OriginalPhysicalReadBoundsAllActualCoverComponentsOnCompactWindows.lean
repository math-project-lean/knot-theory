import KnotHolonomy.ProofExecution20261113.OriginalPhysicalTwoFormValueControlsAllLinearCoordinatePairs
import KnotHolonomy.ProofExecution20261113.OriginalOffAxisNativeRowHasItsExactPhysicalHalfEnergy
import KnotHolonomy.ProofExecution20261113.OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection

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
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalTwoFormValueControlsAllLinearCoordinatePairs

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalReadBoundsAllActualCoverComponentsOnCompactWindows

universe u

open private gram_at_point window_at_point from
  KnotHolonomy.ProofExecution20261113.OriginalOffAxisNativeRowHasItsExactPhysicalHalfEnergy
open private axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

private theorem compact_diagonal_bound
    (g : Model 4 → Matrix (Fin 4) (Fin 4) ℝ) (hg : Continuous g)
    (K : Set (Model 4)) (P : Matrix (Fin 4) (Fin 4) ℝ) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ i, (Pᵀ * (g z * P)) i i ≤ B := by
  let f := fun z => Pᵀ * (g z * P)
  have hf : Continuous f := continuous_const.matrix_mul (hg.matrix_mul continuous_const)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro z hz i
  have he : ‖f z i i‖ ≤ ‖f z‖ := Matrix.norm_entry_le_entrywise_sup_norm (f z)
  exact (le_abs_self (f z i i)).trans
    ((Real.norm_eq_abs _).symm.le.trans (he.trans ((hM z hz).trans (le_max_right _ _))))

theorem the_original_physical_read_controls_all_cover_components_uniformly_on_compact_windows :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (R : ℝ),
      let C := S.atlas.charts s
      let c := C.chart.chart.symm (Completion.surfaceMap disk s)
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let α := S.metricData.normalConnections s
      let B := S.metricData.surfaceMetrics s
      let gC := actualCoverSmoothMetric ν B α (hG.metric.2.1.2.1 s)
      let gram := CovariantSobolev.metricGram gC
      0 < ν → 0 < R → R < Real.pi → Metric.closedBall c R ⊆ U →
      Measurable gram ∧ (∀ i j : Fin 4, ContDiff ℝ ∞ (fun z => gram z i j)) ∧
      (∀ z, (gram z).PosDef) ∧
      ∀ (K : Set (Model 4)) (P : Matrix (Fin 4) (Fin 4) ℝ), IsCompact K →
        ∃ B₀ : ℝ, 0 ≤ B₀ ∧
        ∀ (H : ASDClosedGraph.TwoForm S.bundle) (z : ↥U₀) (D : ℝ),
          let q := ASDAdjoint.coverPoint ν C.chart z
          z.val ∈ K → ‖readOriginalFullCurvature S H q‖ ≤ D →
          ∀ i j : Fin 4,
            ‖∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • actualOrdered S s H z a b‖ ≤ 16 * B₀ * D := by
  intro Knot disk ν omega S G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hG s R C c U U₀ α B gC gram hν hR hπ hU
  have hs (i j : Fin 4) : ContDiff ℝ ∞ (fun z => gram z i j) := by
    have he : (fun z => gram z i j) =
        (fun z => originalCoverMetricLinear gC z (axis i) (axis j)) := by
      funext z
      exact (congrFun (congrFun (cover_gram_is_metric_gram gC z) i) j).symm
    rw [he]
    exact original_cover_metric_pairing_smooth gC (axis i) (axis j)
  have hc : Continuous gram := continuous_matrix fun i j => (hs i j).continuous
  have hp (z : Model 4) : (gram z).PosDef := CFCMetricReadout.metricGram_posDef gC z
  refine ⟨hc.measurable, hs, hp, ?_⟩
  intro K P hK
  obtain ⟨B₀, hB₀, hdiag⟩ := compact_diagonal_bound gram hc K P hK
  refine ⟨B₀, hB₀, ?_⟩
  intro H z D q hz hD
  have he := window_at_point S hG s R hν hR hπ hU H z
  rw [gram_at_point S hG s z] at he
  have hd : 0 ≤ D := (norm_nonneg _).trans hD
  exact the_actual_physical_half_square_bounds_every_linear_coordinate_pair
    (gram z.val) P (actualOrdered S s H z) B₀ D (hp z.val) hB₀ hd (hdiag z.val hz)
    (he.symm.trans_le ((sq_le_sq₀ (norm_nonneg _) hd).mpr hD))

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalReadBoundsAllActualCoverComponentsOnCompactWindows
