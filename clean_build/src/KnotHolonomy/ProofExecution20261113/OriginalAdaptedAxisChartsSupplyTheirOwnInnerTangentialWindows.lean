import KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open KnotHolonomy.ProofExecution20261113.OriginalCoreUniformizerSuppliesItsActualRelativeAxisRate
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open KnotHolonomy.ProofExecution20261113.OriginalNativePuncturedAnnulusHasItsActualRelativeAxisTrace
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open KnotHolonomy.ProofExecution20261113.OriginalNativePositiveAdaptedAnnulusHasItsSharpRelativeStokes
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open scoped _root_.Topology ContDiff ENNReal Manifold BigOperators Pointwise Matrix MatrixOrder InnerProductSpace
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux
open OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
open private metricOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalAdaptedAxisChartsSupplyTheirOwnInnerTangentialWindows

universe u

open private closed_tube_subset_box box4 from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open private original_tangential_rectangle_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalSameNativeWeakPairKeepsItsAnchoredAxisFlux

private theorem window_dist {a b R : ℝ} (hl : b - R ≤ a) (hu : a ≤ b + R) :
    dist a b ≤ R := by
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

private theorem window_tube (z : Model 4) (hz2 : z 2 = 0) (hz3 : z 3 = 0)
    (R : ℝ) (hR : 0 < R) :
    originalCoordinateTube (fun i => tangentPart (bulkCoord₄ z) i - R)
        (fun i => tangentPart (bulkCoord₄ z) i + R) R ⊆
      bulkCoord₄.symm '' Metric.closedBall (bulkCoord₄ z) R := by
  unfold originalCoordinateTube
  apply Set.image_mono
  intro w hw
  obtain ⟨hl, hu⟩ := closed_tube_subset_box _ _ _ hw
  apply Metric.mem_closedBall.mpr
  apply (dist_pi_le_iff hR.le).mpr
  intro i
  fin_cases i
  · exact window_dist (hl 0) (hu 0)
  · exact window_dist (hl 1) (hu 1)
  · change dist (w 2) (z 2) ≤ R
    rw [hz2, Real.dist_eq, sub_zero]
    exact abs_le.mpr ⟨hl 2, hu 2⟩
  · change dist (w 3) (z 3) ≤ R
    rw [hz3, Real.dist_eq, sub_zero]
    exact abs_le.mpr ⟨hl 3, hu 3⟩

theorem the_actual_adapted_axis_charts_supply_their_own_inner_tangential_windows :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    S.GeometryConditions →
    ∀ s : Completion.Surface d,
    let C := S.metricData.normalCharts s
    let x₀ := Completion.surfaceMap d s
    let z₀ := C.chart.symm x₀
    x₀ ∈ C.chart.target ∧ z₀ ∈ C.chart.source ∧ z₀ 2 = 0 ∧ z₀ 3 = 0 ∧
    ∃ (lo hi : Z2) (R r : ℝ) (η : Model 2 → ℝ),
      lo ≤ hi ∧ 0 < r ∧ r < R ∧ originalCoordinateTube lo hi R ⊆ C.chart.source ∧
      ContDiff ℝ ∞ η ∧
      tsupport η ⊆ (WithLp.ofLp : Model 2 → Z2) ⁻¹' Set.Icc lo hi ∧
      (∀ᶠ y in 𝓝 (ASDGeometry.baseCoordinates z₀), η y = 1) := by
  intro K d ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hS s C x₀ z₀
  have hx : x₀ ∈ C.chart.target := hS.metric.2.1.1 s
  have hz : z₀ ∈ C.chart.source := C.chart.map_target hx
  obtain ⟨hz2, hz3⟩ := (C.surface_iff z₀ hz).mp
    (show C.chart z₀ ∈ Set.range (Completion.surfaceMap d) from
      ⟨s, (C.chart.right_inv hx).symm⟩)
  refine ⟨hx, hz, hz2, hz3, ?_⟩
  have hn : bulkCoord₄.symm ⁻¹' C.chart.source ∈ 𝓝 (bulkCoord₄ z₀) :=
    (C.chart.open_source.preimage bulkCoord₄.symm.continuous).mem_nhds
      (by simpa only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hz)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hn
  let R := ε / 2
  have hR : 0 < R := half_pos hε
  let c := ASDGeometry.baseCoordinates z₀
  let b : ContDiffBump c := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  refine ⟨fun i => tangentPart (bulkCoord₄ z₀) i - R,
    fun i => tangentPart (bulkCoord₄ z₀) i + R, R, R / 2, b,
    ?_, half_pos hR, half_lt_self hR, ?_, b.contDiff, ?_, b.eventuallyEq_one⟩
  · intro i
    exact (sub_le_self _ hR.le).trans (le_add_of_nonneg_right hR.le)
  · apply (window_tube z₀ hz2 hz3 R hR).trans
    rintro _ ⟨w, hw, rfl⟩
    exact hsub ((Metric.closedBall_subset_ball (half_lt_self hε)) hw)
  · rw [b.tsupport_eq, ← original_tangential_rectangle_coordinates z₀]
    intro y hy
    have hd (i : Fin 2) : |y i - c i| ≤ R := by
      rw [← Real.dist_eq]
      exact (PiLp.dist_apply_le y c i).trans (Metric.mem_closedBall.mp hy)
    constructor
    · intro i
      change c i - R ≤ y i
      linarith [(abs_le.mp (hd i)).1]
    · intro i
      change y i ≤ c i + R
      linarith [(abs_le.mp (hd i)).2]

end KnotHolonomy.ProofExecution20261113.OriginalAdaptedAxisChartsSupplyTheirOwnInnerTangentialWindows
