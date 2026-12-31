import KnotHolonomy.ProofExecution20261113.OriginalPhysicalWindowHasItsExactCompletedCoverEnergy
import KnotHolonomy.ProofExecution20261113.OriginalAxisWindowsHaveUniformSmallNeighborhoodsFromTheActualPhysicalRead
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport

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
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalWindowHasItsExactCompletedCoverEnergy
open KnotHolonomy.ProofExecution20261113.OriginalAxisWindowsHaveUniformSmallNeighborhoodsFromTheActualPhysicalRead

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedCurvatureHasUniformlySmallPhysicalSurfaceNeighborhoods

universe u

open KnotHolonomy.Dots.Development.SingularAnalysis

private theorem axis_fixed (ν : ℕ) (c : Model 4) (hc : ASDGeometry.normalProjection c = 0) :
    ASDGeometry.normalUniformizingCoordinates ν c = c := by
  have hz := (original_normal_projection_zero_iff c).mp hc
  have hZero : NormalCone.coverMap ν (0 : Model 2) = 0 :=
    norm_eq_zero.mp (by rw [NormalCone.coverMap_norm, norm_zero])
  rw [ASDGeometry.normalUniformizingCoordinates, hc, hZero, map_zero, add_zero]
  ext i
  fin_cases i <;>
    simp [ASDGeometry.tangentialProjection, EuclideanSpace.inner_single_left, hz.1, hz.2]

theorem the_actual_subcritical_completed_curvatures_have_uniformly_small_ambient_surface_neighborhoods :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    0 < ν → S.GeometryConditions →
      ∀ (x : ℕ → S.Configuration) (F : ℕ → ASDClosedGraph.TwoForm E)
        (f : ℕ → Lp ActualReadVector 2 S.measure) (M E₀ : ℝ),
        0 ≤ M → 0 ≤ E₀ → E₀ < 4 * Real.pi^2 →
        (∀ n, sameNativeWeakCurvature S (x n) (F n)) →
        (∀ n, (fun q => f n q) =ᵐ[S.measure] readOriginalFullCurvature S (F n)) →
        (∀ n, (ν : ℝ) * (‖f n‖ ^ 2 / 2) ≤ E₀) →
        (∀ n, ∀ᵐ q ∂S.measure, ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart E S.metricData.metric (F n)) q‖ ≤ M) →
        ∀ (s : Completion.Surface disk) (δ : ℝ), 0 < δ →
          ∃ O : Set (Completion.Ambient disk), IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧
            ∀ n, (∫ q in (Subtype.val ⁻¹' O : Set (ASDGeometry.Complement G)),
              ‖f n q‖ ^ 2 / 2 ∂S.measure) < δ := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hν hG x F f M E₀ hM hE hsmall hx hf hmass hself s δ hδ
  let C := S.atlas.charts s
  let c := C.chart.chart.symm (Completion.surfaceMap disk s)
  let U := ASDGeometry.uniformizingSource G ν C.chart
  have hsource : c ∈ C.chart.chart.source :=
    C.chart.chart.map_target (S.atlas.covers_surface s)
  have himage : C.chart.chart c = Completion.surfaceMap disk s :=
    C.chart.chart.right_inv (S.atlas.covers_surface s)
  have hc : ASDGeometry.normalProjection c = 0 :=
    (original_normal_projection_zero_iff c).2 ((C.chart.surface_iff c hsource).1 ⟨s,himage.symm⟩)
  have hcU : c ∈ U := by
    change ASDGeometry.normalUniformizingCoordinates ν c ∈ C.chart.chart.source
    rw [axis_fixed ν c hc]
    exact hsource
  have hu : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  obtain ⟨b,hb,hbU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hcU)
  let R := min b (Real.pi / 2)
  have hR : 0 < R := lt_min hb (half_pos Real.pi_pos)
  have hπ : R < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  have hRU : Metric.closedBall c R ⊆ U :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hbU
  let K₀ := Metric.closedBall c (R / 2)
  let O := Metric.ball c (R / 2)
  have hKO : K₀ ⊆ Metric.ball c R := Metric.closedBall_subset_ball (half_lt_self hR)
  have hOK : O ⊆ K₀ := Metric.ball_subset_closedBall
  obtain ⟨A,D,rows,hlocal⟩ :=
    the_same_subcritical_axis_windows_have_uniform_small_neighborhoods_at_every_interior_point
      S hG s R hc hν hR hπ hRU K₀ O (isCompact_closedBall _ _) hKO Metric.isOpen_ball hOK
      x F f M E₀ hM hE hsmall hx hf hmass hself
  have hn : 0 < (ν : ℝ) := by exact_mod_cast hν
  obtain ⟨t,ht,htO,htsmall⟩ := hlocal c (Metric.mem_ball_self (half_pos hR))
    ((ν : ℝ) * δ) (mul_pos hn hδ)
  let r := min t (R / 2)
  have hr : 0 < r := lt_min ht (half_pos hR)
  have hrR : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hrU : Metric.closedBall c r ⊆ U :=
    (Metric.closedBall_subset_closedBall hrR.le).trans hRU
  have hrt : Metric.ball c r ⊆ Metric.closedBall c t :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (min_le_left _ _))
  have hrK : Metric.ball c r ⊆ K₀ := hrt.trans (htO.trans hOK)
  refine ⟨C.chart.chart.target ∩ (C.chart.chart.symm ⁻¹' Metric.ball c r),
    C.chart.chart.continuousOn_symm.isOpen_inter_preimage C.chart.chart.open_target Metric.isOpen_ball,
    ⟨S.atlas.covers_surface s, Metric.mem_ball_self hr⟩, ?_⟩
  intro n
  have hrw := ae_mono (Measure.restrict_mono hrK le_rfl) (rows n).2.2.2.1
  obtain ⟨_,_,heq,_⟩ :=
    the_same_physical_open_axis_window_has_exactly_its_completed_cover_energy
      S hG s r hc hν hr (hrR.trans hπ) hrU (F n) (f n) (A n) (D n) (hf n) hrw
  have hbound := htsmall n (Metric.ball c r) Metric.isOpen_ball.measurableSet hrt
  exact (mul_lt_mul_iff_right₀ hn).mp (heq.symm.trans_lt hbound)

end KnotHolonomy.ProofExecution20261113.OriginalCompletedCurvatureHasUniformlySmallPhysicalSurfaceNeighborhoods
