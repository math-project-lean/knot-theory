import KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCutoffsKeepTheirActualCompactFullCover
universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2320 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := Model 4;
  let Two := E [⋀^Fin 2]→L[ℝ] ℝ;
  let TwoP := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  ∀ (hν : 0 < ν) (s : Completion.Surface disk),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let D := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let φ := ASDAdjoint.coverPoint ν C.chart;
    let j := ASDAdjoint.coverTangent ν C.chart;
    let F := ASDGeometry.uniformizingMap G ν C.chart;
    let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
    ∀ W : Set E, IsOpen W → x₀ ∈ W →
      ∃ r : ℝ, 0 < r ∧
        let O := F '' Metric.ball x₀ r;
        Metric.closedBall x₀ r ⊆ U ∩ W ∧ IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧
        (∀ y ∈ U, F y ∈ O ↔ y ∈ Metric.ball x₀ r) ∧
        ∀ Q : Set M, IsCompact Q → Q ⊆ O →
          let Qlift := U ∩ F ⁻¹' Q;
          IsCompact Qlift ∧ Qlift ⊆ Metric.ball x₀ r ∧ Qlift ⊆ W ∧
          ∀ (χ : M → ℝ) (β : TwoP) (lift : E → Two),
            (∀ q : M, q ∉ Q → χ q = 0) → ContDiffOn ℝ ∞ (χ ∘ F) U →
            ContDiffOn ℝ ∞ lift U →
            (∀ z : D, ∀ v : Fin 2 → E, lift z.val v = β (φ z) (fun i => j z (v i))) →
            (∀ (k : ℤ) (y : E), y ∈ U → ∀ v : Fin 2 → E,
              lift (ASDAdjoint.deckCoordinates ν k y)
                (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) y (v i)) = lift y v) →
            let α := fun y : E => χ (F y) • lift y;
            ContDiffOn ℝ ∞ α U ∧
            (∀ y ∈ U, y ∉ Qlift → α y = 0) ∧
            (∀ z : D, ∀ v : Fin 2 → E,
              α z.val v = (χ (φ z).val • β (φ z)) (fun i => j z (v i))) ∧
            ∀ (k : ℤ) (y : E), y ∈ U → ∀ v : Fin 2 → E,
              α (ASDAdjoint.deckCoordinates ν k y)
                (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) y (v i)) = α y v


open private actual_uniformizing_open_image from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

open private normalUniformizingCoordinates_dist_axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularEndWeightExists

/-- Fibers of the original uniformizing chart have one distance from an axis center. -/
private theorem uniformizing_fiber_distance_at_axis
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) {x₀ y z : Model 4}
    (hAxis : x₀ 2 = 0 ∧ x₀ 3 = 0)
    (hy : y ∈ ASDGeometry.uniformizingSource G ν C)
    (hz : z ∈ ASDGeometry.uniformizingSource G ν C)
    (hSame : ASDGeometry.uniformizingMap G ν C y = ASDGeometry.uniformizingMap G ν C z) :
    dist y x₀ = dist z x₀ := by
  let B := ASDGeometry.normalUniformizingCoordinates ν
  have hBase : B y = B z := C.chart.injOn hy hz hSame
  calc
    dist y x₀ = ‖B y - x₀‖ := by
      rw [dist_eq_norm]
      exact (normalUniformizingCoordinates_dist_axis ν hAxis y).symm
    _ = ‖B z - x₀‖ := congrArg (fun q : Model 4 => ‖q - x₀‖) hBase
    _ = dist z x₀ := by
      rw [dist_eq_norm]
      exact normalUniformizingCoordinates_dist_axis ν hAxis z

/-- The selected physical cutoff lifts to compact support in the same full axis chart. -/
theorem the_same_original_scalar_axis_cutoffs_keep_their_actual_compact_full_cover :
    ExpectedWholeB2320.{u} := by
  intro K disk ν omega S G M P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E Two TwoP hν s C U D φ j F x₀ W hW hCenterW
  have hAxisData :=
    @OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
      K disk ν omega S s
  have hCenter : x₀ ∈ U := hAxisData.1
  have hCenterImage : F x₀ = Completion.surfaceMap disk s := hAxisData.2.2.1
  let B := ASDGeometry.normalUniformizingCoordinates ν
  have hBaseSource : B x₀ ∈ C.chart.chart.source := hCenter
  have hBaseImage : C.chart.chart (B x₀) = Completion.surfaceMap disk s := hCenterImage
  have hBaseCenter : B x₀ = x₀ := by
    change B x₀ = C.chart.chart.symm (Completion.surfaceMap disk s)
    rw [← hBaseImage, C.chart.chart.left_inv hBaseSource]
  have hAxisBase : (B x₀) 2 = 0 ∧ (B x₀) 3 = 0 :=
    (C.chart.surface_iff (B x₀) hBaseSource).mp ⟨s, hBaseImage.symm⟩
  have hAxis : x₀ 2 = 0 ∧ x₀ 3 = 0 := hBaseCenter ▸ hAxisBase
  have hU : IsOpen U := C.uniformizing_open
  obtain ⟨r₀, hr₀, hSmall⟩ :=
    Metric.mem_nhds_iff.mp ((hU.inter hW).mem_nhds ⟨hCenter, hCenterW⟩)
  let r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  let ball := Metric.ball x₀ r
  let closed := Metric.closedBall x₀ r
  have hClosed : closed ⊆ U ∩ W :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hSmall
  have hBallU : ball ⊆ U := fun y hy => (hClosed (Metric.ball_subset_closedBall hy)).1
  let O := F '' ball
  have hO : IsOpen O :=
    actual_uniformizing_open_image G ν hν C.chart ball Metric.isOpen_ball hBallU
  have hExact (y : E) (hy : y ∈ U) : F y ∈ O ↔ y ∈ ball := by
    constructor
    · rintro ⟨z, hz, hzy⟩
      have hdist := uniformizing_fiber_distance_at_axis G ν C.chart hAxis hy (hBallU hz) hzy.symm
      apply Metric.mem_ball.mpr
      rw [hdist]
      exact Metric.mem_ball.mp hz
    · intro hyBall
      exact ⟨y, hyBall, rfl⟩
  refine ⟨r, hr, hClosed, hO, ⟨x₀, Metric.mem_ball_self hr, hCenterImage⟩, hExact, ?_⟩
  intro Q hQ hQO Qlift
  have hLiftBall : Qlift ⊆ ball :=
    fun y hy => (hExact y hy.1).mp (hQO hy.2)
  have hLiftW : Qlift ⊆ W :=
    fun y hy => (hClosed (Metric.ball_subset_closedBall (hLiftBall hy))).2
  have hF : ContinuousOn F U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hy => hy)
  let _ : CompactSpace closed := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ r)
  let Fclosed (y : closed) := F y.val
  have hFclosed : Continuous Fclosed :=
    continuousOn_iff_continuous_domRestrict.mp (hF.mono fun y hy => (hClosed hy).1)
  have hPreimage : IsCompact (Fclosed ⁻¹' Q) := hQ.preimage_continuous hFclosed
  have hLiftSet : (Subtype.val : closed → E) '' (Fclosed ⁻¹' Q) = Qlift := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(hClosed z.property).1, hz⟩
    · intro hy
      exact ⟨⟨y, Metric.ball_subset_closedBall (hLiftBall hy)⟩, hy.2, rfl⟩
  have hCompactLift : IsCompact Qlift := by
    rw [← hLiftSet]
    exact hPreimage.image continuous_subtype_val
  refine ⟨hCompactLift, hLiftBall, hLiftW, ?_⟩
  intro χ β lift hZero hχ hSmooth hRead hDeck
  refine ⟨hχ.smul hSmooth, ?_, ?_, ?_⟩
  · intro y hy hOut
    have hFy : F y ∉ Q := fun hmem => hOut ⟨hy, hmem⟩
    change χ (F y) • lift y = 0
    rw [hZero _ hFy, zero_smul]
  · intro z v
    have hBasePoint : F z.val = (φ z).val := rfl
    change χ (F z.val) • (lift z.val v) = χ (φ z).val • (β (φ z) (fun i => j z (v i)))
    rw [hBasePoint, hRead z v]
  · intro k y hy v
    have hBaseDeck : F (ASDAdjoint.deckCoordinates ν k y) = F y := C.deck_base k y hy
    change χ (F (ASDAdjoint.deckCoordinates ν k y)) •
      (lift (ASDAdjoint.deckCoordinates ν k y)
        (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) y (v i))) =
          χ (F y) • (lift y v)
    rw [hBaseDeck, hDeck k y hy v]

end KnotHolonomy.ProofExecution20261113.OriginalScalarAxisCutoffsKeepTheirActualCompactFullCover
