import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryPositiveAffineAxes
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineOrientation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients

noncomputable section
open Set Function Filter Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryPositiveAffineAxes
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineOrientation
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNormalizedPhysicalCell
universe u

/-- Every original ordinary point has a genuine positively oriented affine
cell, normalized by the original metric at its center. The very same L and
inverse chart supply the Gram, the four native directions, and the literal
volume identity required by the twelve-component ASD rows. No preferred-frame
measurability and no inverse-output admission is used. -/
theorem same_original_ordinary_point_has_its_positive_normalized_physical_cell
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (a : ASDGeometry.Complement S.completion) (δ : ℝ), 0 < δ →
    ∃ L : Model 4 ≃L[ℝ] Model 4,
    let c := extChartAt (𝓡 4) a
    let coord := fun x : Model 4 => c a + L x
    let qMap := fun x : Model 4 => c.symm (coord x)
    let U := coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
    let dir := fun (x : Model 4) (i : Fin 4) =>
      mfderiv (𝓡 4) (𝓡 4) qMap x (EuclideanSpace.single i 1)
    let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j =>
      S.metricData.metric.tensor (qMap x) (dir x i) (dir x j)
    let frameMat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j =>
      (ASDGeometry.tangentCoordinates S.completion (qMap x) (dir x j)).ofLp i
    qMap 0 = a ∧ gram 0 = 1 ∧
    ∃ Uhat : Set (Model 4),
      IsOpen Uhat ∧ (0 : Model 4) ∈ Uhat ∧ IsCompact (closure Uhat) ∧
      closure Uhat ⊆ U ∧ closure Uhat ⊆ physicalOpenBox ∧
      ContDiffOn ℝ ∞ gram Uhat ∧
      ∀ x ∈ closure Uhat,
        (gram x).PosDef ∧ ‖gram x - 1‖ < δ ∧
        ASDGeometry.volumeCoefficient S.completion S.metricData.metric (qMap x) *
          Matrix.det (frameMat x) = Real.sqrt (Matrix.det (gram x)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro a δ hδ
  obtain ⟨e, hOrthonormal, hPositive⟩ :=
    same_actual_tangent_has_positive_orthonormal_axes S.completion S.metricData.metric a
  obtain ⟨L, hCenter, hAxes⟩ :=
    same_actual_axes_are_realized_by_the_original_affine_chart S.completion a e
  refine ⟨L, ?_⟩
  intro c coord qMap U dir gram frameMat
  have hQMapCenter : qMap 0 = a := hCenter
  have hQMapAxes (v : Model 4) :
      mfderiv (𝓡 4) (𝓡 4) qMap 0 v = e v := hAxes v
  have hTarget0 : coord 0 ∈ c.target := by
    simpa only [coord, map_zero, add_zero] using c.map_source (mem_extChartAt_source a)
  have hGram0 : gram 0 = 1 := by
    ext i j
    let metricValue : P → Model 4 → Model 4 → ℝ :=
      fun q u v => S.metricData.metric.tensor q u v
    change metricValue (qMap 0)
      (mfderiv (𝓡 4) (𝓡 4) qMap 0 (EuclideanSpace.single i 1))
      (mfderiv (𝓡 4) (𝓡 4) qMap 0 (EuclideanSpace.single j 1)) =
        if i = j then 1 else 0
    exact (congrArg₂ (metricValue (qMap 0))
      (hQMapAxes (EuclideanSpace.single i 1))
      (hQMapAxes (EuclideanSpace.single j 1))).trans
      ((congrArg (fun q : P => metricValue q
        (e (EuclideanSpace.single i 1)) (e (EuclideanSpace.single j 1))) hQMapCenter).trans
          (hOrthonormal i j))
  have hAnchored (v : Model 4) :
      (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ a (L v) = e v := by
    have h := same_actual_affine_direction_is_its_anchored_return
      S.completion a L 0 v hTarget0
    rw [hAxes, hCenter] at h
    exact h.symm
  have hPositiveAnchor : 0 < ASDGeometry.orientationForm S.completion a
      (fun i : Fin 4 =>
        (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).symmL ℝ a
          (L (EuclideanSpace.single i 1))) := by
    simpa only [hAnchored] using hPositive
  have hOrientation := same_positive_affine_orientation_persists_near_its_center
    S.completion a L hPositiveAnchor
  have hU : IsOpen U :=
    (AdjointTensorLocalOperator.chartDomain_isOpen S.bundle S.adjoint a).preimage
      (continuous_const.add L.continuous)
  have h0U : (0 : Model 4) ∈ U := by
    change coord 0 ∈ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a
    rw [AdjointTensorChartReadout.chartDomain_full_value]
    refine ⟨hTarget0, ?_⟩
    change qMap 0 ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).baseSet
    rw [hQMapCenter]
    exact mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a
  obtain ⟨U₀, hU₀, hZeroU₀, hClosureU₀, hCompactU₀⟩ :=
    exists_open_between_and_isCompact_closure
      (isCompact_singleton : IsCompact ({(0 : Model 4)} : Set (Model 4))) hU
      (by simpa only [singleton_subset_iff] using h0U)
  obtain ⟨V, gV, B, H, hV, hU₀V, hVU, hGram, hPosGram, _⟩ :=
    OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients.the_same_original_ordinary_chart_has_the_literal_smooth_metric_and_reference_coefficients
      S hGeom a L U₀ hU₀ hCompactU₀ hClosureU₀
  have h0V : (0 : Model 4) ∈ V := hU₀V (subset_closure (hZeroU₀ (by simp)))
  have hGramContinuous : ContinuousAt gram 0 :=
    hGram.continuousOn.continuousAt (hV.mem_nhds h0V)
  have hNormAt : ‖gram 0 - 1‖ < δ := by
    rw [hGram0, sub_self, norm_zero]
    exact hδ
  have hNearGram : ∀ᶠ x in 𝓝 (0 : Model 4), ‖gram x - 1‖ < δ :=
    (hGramContinuous.sub continuousAt_const).norm.eventually (Iio_mem_nhds hNormAt)
  have hNear : ∀ᶠ x in 𝓝 (0 : Model 4),
      x ∈ U ∧ x ∈ V ∧ x ∈ Metric.ball 0 Real.pi ∧ ‖gram x - 1‖ < δ ∧
      0 < ASDGeometry.orientationForm S.completion (qMap x) (dir x) := by
    filter_upwards [hU.mem_nhds h0U, hV.mem_nhds h0V,
      Metric.ball_mem_nhds (0 : Model 4) Real.pi_pos, hNearGram, hOrientation]
      with x hxU hxV hxBall hxGram hxOrientation
    exact ⟨hxU, hxV, hxBall, hxGram, hxOrientation.2⟩
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  obtain ⟨Uhat, hUhat, hZeroUhat, hClosureUhat, hCompactUhat⟩ :=
    exists_open_between_and_isCompact_closure
      (isCompact_singleton : IsCompact ({(0 : Model 4)} : Set (Model 4)))
      (Metric.isOpen_ball : IsOpen (Metric.ball (0 : Model 4) r))
      (by simpa only [singleton_subset_iff] using
        (Metric.mem_ball_self hr : (0 : Model 4) ∈ Metric.ball 0 r))
  have hGood (x : Model 4) (hx : x ∈ closure Uhat) := hBall (hClosureUhat hx)
  refine ⟨hCenter, hGram0, Uhat, hUhat, hZeroUhat (by simp), hCompactUhat,
    (fun x hx => (hGood x hx).1), ?_, ?_, ?_⟩
  · intro x hx i
    have hNorm : ‖x‖ < Real.pi := by
      simpa only [Metric.mem_ball, dist_zero_right] using (hGood x hx).2.2.1
    have hCoordinate : |x.ofLp i| < Real.pi := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans_lt hNorm
    exact abs_lt.mp hCoordinate
  · exact hGram.mono (fun x hx => (hGood x (subset_closure hx)).2.1)
  · intro x hx
    have hData := hGood x hx
    have hp := hPosGram x hData.2.1
    refine ⟨hp, hData.2.2.2.1, ?_⟩
    exact same_positive_actual_affine_axes_give_the_literal_oriented_volume_identity
      S.completion S.metricData.metric a L x hData.1.1 hp hData.2.2.2.2

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNormalizedPhysicalCell
