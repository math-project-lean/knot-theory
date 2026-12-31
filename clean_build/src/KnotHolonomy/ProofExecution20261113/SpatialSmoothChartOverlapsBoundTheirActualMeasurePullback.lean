import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SpatialSmoothChartOverlapsBoundTheirActualMeasurePullback

def ExpectedWholeB2427 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  ∀ T : OpenPartialHomeomorph E E,
    ContDiffOn ℝ ∞ T T.source → ContDiffOn ℝ ∞ T.symm T.target →
    ∀ (a : E) (r : ℝ), 0 < r → Metric.closedBall a r ⊆ T.source →
      let B := Metric.ball a r
      let V := T '' B
      IsOpen V ∧
      AEMeasurable T (μ.restrict B) ∧
      ∃ D : ℝ, 1 ≤ D ∧
        (∀ x ∈ Metric.closedBall a r, ‖fderiv ℝ T x‖ ≤ D) ∧
        (∀ y ∈ T '' Metric.closedBall a r, |(fderiv ℝ T.symm y).det| ≤ D) ∧
        Measure.map T (μ.restrict B) ≤ ENNReal.ofReal D • μ.restrict V

/-- On the original overlap ball, pullback through the inverse chart bounds the
pushforward of volume by the same determinant bound used on its compact closure. -/
theorem the_spatial_smooth_chart_overlaps_bound_their_actual_measure_pullback :
    ExpectedWholeB2427 := by
  classical
  intro T hT hInv a r _hr hClosed B V
  let E := EuclideanSpace ℝ (Fin 3)
  let μ : Measure E := volume
  have hBall : IsOpen B := Metric.isOpen_ball
  have hBsource : B ⊆ T.source := fun _ hx => hClosed (Metric.ball_subset_closedBall hx)
  have hVopen : IsOpen V := T.isOpen_image_of_subset_source hBall hBsource
  have hMeas : AEMeasurable T (μ.restrict B) :=
    (hT.continuousOn.mono hBsource).aemeasurable₀ hBall.measurableSet.nullMeasurableSet
  have hImageTarget (s : Set E) (hs : s ⊆ T.source) : T '' s ⊆ T.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact T.map_source (hs hx)
  have hFwdCont : ContinuousOn (fun x : E => ‖fderiv ℝ T x‖) T.source :=
    (hT.continuousOn_fderiv_of_isOpen T.open_source (by simp)).norm
  have hInvCont : ContinuousOn (fun y : E => |(fderiv ℝ T.symm y).det|) T.target :=
    (ContinuousLinearMap.continuous_det.abs).comp_continuousOn
      (hInv.continuousOn_fderiv_of_isOpen T.open_target (by simp))
  have hCompact : IsCompact (Metric.closedBall a r) := isCompact_closedBall a r
  have hImageCompact : IsCompact (T '' Metric.closedBall a r) :=
    hCompact.image_of_continuousOn (hT.continuousOn.mono hClosed)
  obtain ⟨F, hF⟩ := hCompact.bddAbove_image (hFwdCont.mono hClosed)
  obtain ⟨G, hG⟩ := hImageCompact.bddAbove_image (hInvCont.mono (hImageTarget _ hClosed))
  let D := max 1 (max F G)
  have hFwdBound (x : E) (hx : x ∈ Metric.closedBall a r) : ‖fderiv ℝ T x‖ ≤ D :=
    (hF ⟨x, hx, rfl⟩).trans ((le_max_left F G).trans (le_max_right 1 (max F G)))
  have hInvBound (y : E) (hy : y ∈ T '' Metric.closedBall a r) :
      |(fderiv ℝ T.symm y).det| ≤ D :=
    (hG ⟨y, hy, rfl⟩).trans ((le_max_right F G).trans (le_max_right 1 (max F G)))
  refine ⟨hVopen, hMeas, D, le_max_left _ _, hFwdBound, hInvBound, ?_⟩
  refine Measure.le_iff.mpr fun S hS => ?_
  have hSV : MeasurableSet (S ∩ V) := hS.inter hVopen.measurableSet
  have hSVtarget : S ∩ V ⊆ T.target := fun _ hy => hImageTarget B hBsource hy.2
  have hImage : T.symm '' (S ∩ V) = T ⁻¹' S ∩ B := by
    ext x
    constructor
    · rintro ⟨y, ⟨hyS, hyV⟩, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hyV
      rw [T.left_inv (hBsource hz)]
      exact ⟨hyS, hz⟩
    · rintro ⟨hxS, hxB⟩
      exact ⟨T x, ⟨hxS, ⟨x, hxB, rfl⟩⟩, T.left_inv (hBsource hxB)⟩
  have hDerivative (y : E) (hy : y ∈ S ∩ V) :
      HasFDerivWithinAt T.symm (fderiv ℝ T.symm y) (S ∩ V) y := by
    have hyt := hSVtarget hy
    exact ((hInv.differentiableOn (by simp) y hyt).differentiableAt
      (T.open_target.mem_nhds hyt)).hasFDerivAt.hasFDerivWithinAt
  have hChange := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul μ
    hSV hDerivative (T.symm.injOn.mono hSVtarget) (fun _ => (1 : ℝ≥0∞))
  rw [Measure.map_apply_of_aemeasurable hMeas hS, Measure.restrict_apply' hBall.measurableSet,
    ← hImage, Measure.smul_apply, Measure.restrict_apply hS]
  change μ (T.symm '' (S ∩ V)) ≤ ENNReal.ofReal D * μ (S ∩ V)
  calc
    μ (T.symm '' (S ∩ V)) = ∫⁻ _ in T.symm '' (S ∩ V), (1 : ℝ≥0∞) ∂μ := by simp
    _ = ∫⁻ y in S ∩ V, ENNReal.ofReal |(fderiv ℝ T.symm y).det| ∂μ := by
      simpa only [mul_one] using hChange
    _ ≤ ∫⁻ _ in S ∩ V, ENNReal.ofReal D ∂μ := by
      refine lintegral_mono_ae ((ae_restrict_iff' hSV).2 (Filter.Eventually.of_forall fun y hy => ?_))
      obtain ⟨x, hx, rfl⟩ := hy.2
      exact ENNReal.ofReal_le_ofReal (hInvBound _ ⟨x, Metric.ball_subset_closedBall hx, rfl⟩)
    _ = ENNReal.ofReal D * μ (S ∩ V) := by rw [lintegral_const, Measure.restrict_apply_univ]

end KnotHolonomy.ProofExecution20261113.SpatialSmoothChartOverlapsBoundTheirActualMeasurePullback
