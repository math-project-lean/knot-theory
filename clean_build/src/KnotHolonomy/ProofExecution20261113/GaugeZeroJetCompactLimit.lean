import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn

/- Draft only: no native execution or kernel validation. -/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.GaugeZeroJetCompactLimit
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open ASDSectors ASDWeightedGauge
universe u

/-- The actual graph convergence entails pointwise convergence of the actual
forward total-space maps. This is only the first step of the compact L² goal. -/
theorem core_forward_evaluation
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : EndGeometry E)
    {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (A : E.NativeConnection) (D : NativeEndConnection E H A) (m : ℕ)
    (x : Gauge E H atlas g μ A D m)
    (v : ℕ → SmoothCore E H atlas g μ A D m)
    (hv : Tendsto (fun n => coreGraphMap E H atlas g μ A D m (v n))
      atTop (𝓝 x.val)) (z : OriginalTotal E) :
    Tendsto (fun n => ContinuousGauge.forward E (ContinuousGauge.ofSmooth E (v n).val) z)
      atTop (𝓝 (ContinuousGauge.forward E x.val.1 z)) := by
  have hfst := (continuous_fst.tendsto x.val).comp hv
  have hforward : Continuous (ContinuousGauge.forward E) :=
    continuous_fst.comp (continuous_induced_dom (f := fun u : ContinuousGauge E =>
      (ContinuousGauge.forward E u, ContinuousGauge.backward E u)))
  have hmaps := (hforward.tendsto x.val.1).comp hfst
  exact ((continuous_eval_const z).tendsto (ContinuousGauge.forward E x.val.1)).comp hmaps

/-- At a fixed base point the literal gauge maps converge on each fiber vector. -/
theorem core_fiber_evaluation
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : EndGeometry E)
    {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (A : E.NativeConnection) (D : NativeEndConnection E H A) (m : ℕ)
    (x : Gauge E H atlas g μ A D m)
    (v : ℕ → SmoothCore E H atlas g μ A D m)
    (hv : Tendsto (fun n => coreGraphMap E H atlas g μ A D m (v n))
      atTop (𝓝 x.val)) (q : ASDGeometry.Complement G) (w : E.Fiber q) :
    Tendsto (fun n => (ContinuousGauge.ofSmooth E (v n).val).map q w)
      atTop (𝓝 (x.val.1.map q w)) := by
  apply (FiberBundle.totalSpaceMk_isEmbedding SU2Model E.Fiber q).tendsto_nhds_iff.mpr
  simpa [Function.comp_def, ContinuousGauge.forward] using
    core_forward_evaluation E H atlas g μ A D m x v hv ⟨q, w⟩
/-- Pointwise convergence on the native orthonormal basis implies convergence
in the literal normalized Frobenius norm, whose defining evaluation is the
basis array multiplied by sqrt(1/2). -/
theorem core_frobenius_evaluation
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : EndGeometry E)
    {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (A : E.NativeConnection) (D : NativeEndConnection E H A) (m : ℕ)
    (x : Gauge E H atlas g μ A D m)
    (v : ℕ → SmoothCore E H atlas g μ A D m)
    (hv : Tendsto (fun n => coreGraphMap E H atlas g μ A D m (v n))
      atTop (𝓝 x.val)) (q : ASDGeometry.Complement G) :
    Tendsto (fun n => (show EndFiber E q from
      (ContinuousGauge.ofSmooth E (v n).val).map q |>.toContinuousLinearMap))
      atTop (𝓝 (show EndFiber E q from x.val.1.map q |>.toContinuousLinearMap)) := by
  let b := stdOrthonormalBasis ℂ (E.Fiber q)
  have hb : Tendsto (fun n i => (ContinuousGauge.ofSmooth E (v n).val).map q (b i))
      atTop (𝓝 (fun i => x.val.1.map q (b i))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact core_fiber_evaluation E H atlas g μ A D m x v hv q (b i)
  have heval := ((PiLp.continuous_toLp 2 _).tendsto
    (fun i => x.val.1.map q (b i))).comp hb
  have hscaled := heval.const_smul (Real.sqrt (1 / 2) : ℂ)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm := (tendsto_iff_norm_sub_tendsto_zero.mp hscaled)
  change Tendsto (fun n => ‖ASDAdjoint.FrobeniusEnd.evaluation (E.Fiber q)
    ((show EndFiber E q from (ContinuousGauge.ofSmooth E (v n).val).map q |>.toContinuousLinearMap) -
      (show EndFiber E q from x.val.1.map q |>.toContinuousLinearMap))‖) atTop (𝓝 0)
  simpa [ASDAdjoint.FrobeniusEnd.evaluation, ASDAdjoint.FrobeniusEnd.unscaledEvaluation,
    ASDAdjoint.FrobeniusEnd.toEnd, b, Function.comp_def, map_sub] using hnorm
/-- Native gauge unitarity and the actual rank two give norm one in the
half-trace Frobenius convention. No analytic assumption is added. -/
theorem gauge_frobenius_norm_one
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : EndGeometry E)
    (u : ContinuousGauge E) (q : ASDGeometry.Complement G) :
    ‖(show EndFiber E q from (u.map q).toContinuousLinearMap)‖ = 1 := by
  letI := H.fiberBundle
  letI := H.vectorBundle
  let U : E.Fiber q →L[ℂ] E.Fiber q := (u.map q).toContinuousLinearMap
  have hU : U.adjoint.comp U = 1 := by
    apply (ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self U).mp
    intro v w
    exact u.hermitian q v w
  have hq : q ∈ (trivializationAt EndModel (EndFiber E) q).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EndModel (EndFiber E) q
  let e := H.unitaryFrame q q hq
  have hd : Module.finrank ℂ (E.Fiber q) = 2 := by
    simpa [SU2Model] using e.toLinearEquiv.finrank_eq
  have hs : ‖(show EndFiber E q from U)‖ ^ 2 = (1 : ℝ) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ASDAdjoint.FrobeniusEnd.inner_eq_trace]
    change Complex.re ((1 / 2 : ℂ) * LinearMap.trace ℂ (E.Fiber q)
      ((U.adjoint.comp U).toLinearMap)) = 1
    rw [hU]
    simp [LinearMap.trace_one, hd]
  nlinarith [norm_nonneg (show EndFiber E q from U)]
/-- The literal rank-zero native chart coefficient converges pointwise.
Only the fixed fiber at this point is used in the coordinate map. -/
theorem core_chart_coefficient_tendsto
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : NativeEndConnection E H A) (m : ℕ)
      (x : Gauge E H atlas g μ A D m)
      (v : ℕ → SmoothCore E H atlas g μ A D m),
      Tendsto (fun n => coreGraphMap E H atlas g μ A D m (v n))
        atTop (𝓝 x.val) →
      ∀ (a : ASDGeometry.Complement G) (β : Fin 0 → Fin 4)
        (l : Fin endCoefficientDimension) (z : Model 4),
      z ∈ CovariantWeakSobolev.chartDomain (n := 4) EndModel (V := EndFiber E) a →
      Tendsto (fun n => CovariantWeakSobolev.tensorCoefficient EndModel endCoefficientBasis
        (gaugeTensor E (ContinuousGauge.ofSmooth E (v n).val)) a β l z)
        atTop (𝓝 (CovariantWeakSobolev.tensorCoefficient EndModel endCoefficientBasis
          (gaugeTensor E x.val.1) a β l z)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro ν omega atlas g μ A D m x v hv a β l z hz
  let q := (extChartAt (𝓡 4) a).symm z
  let t := trivializationAt EndModel (EndFiber E) a
  have hq : q ∈ t.baseSet := hz.2
  let L : EndFiber E q →L[ℝ] ℝ :=
    (endCoefficientBasis.coord l).toContinuousLinearMap.comp
      (t.continuousLinearEquivAt ℝ q hq).toContinuousLinearMap
  have h := (L.continuous.tendsto _).comp
    (core_frobenius_evaluation E H atlas g μ A D m x v hv q)
  simpa [L, Function.comp_def, ContinuousLinearMap.comp_apply,
    CovariantWeakSobolev.tensorCoefficient, gaugeTensor,
    Trivialization.continuousLinearEquivAt, Module.Basis.coord_apply, q, t] using h
/-- The original frame is isometric by its actual unitary conjugation field;
therefore every rank-zero coefficient has one global chart-independent bound. -/
theorem gauge_chart_coefficient_bound
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (u : ContinuousGauge E) (a : ASDGeometry.Complement G)
      (β : Fin 0 → Fin 4) (l : Fin endCoefficientDimension) (z : Model 4),
      z ∈ CovariantWeakSobolev.chartDomain (n := 4) EndModel (V := EndFiber E) a →
      |CovariantWeakSobolev.tensorCoefficient EndModel endCoefficientBasis
        (gaugeTensor E u) a β l z| ≤ ‖(endCoefficientBasis.coord l).toContinuousLinearMap‖ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  intro u a β l z hz
  let q := (extChartAt (𝓡 4) a).symm z
  let t := trivializationAt EndModel (EndFiber E) a
  have hq : q ∈ t.baseSet := hz.2
  let T : EndFiber E q := (u.map q).toContinuousLinearMap
  let P : EndModel := t.continuousLinearEquivAt ℝ q hq T
  have hP : ‖P‖ = 1 := by
    rw [show ‖P‖ = ‖T‖ from EndTensorBorelReadout.trivialization_norm E H a q hq T]
    exact gauge_frobenius_norm_one E H u q
  have hc := (endCoefficientBasis.coord l).toContinuousLinearMap.le_opNorm P
  rw [hP, mul_one] at hc
  simpa only [Real.norm_eq_abs, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, CovariantWeakSobolev.tensorCoefficient, gaugeTensor,
    ContinuousMultilinearMap.constOfIsEmpty_apply,
    Trivialization.continuousLinearEquivAt_apply, P, T, q, t] using hc
/-- Actual gauge closure supplies rank-zero local L² convergence on every
compact subset of every original chart, for the same actual core sequence. -/
theorem gauge_zero_chart_compact_l2
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : NativeEndConnection E H A) (m : ℕ)
      (x : Gauge E H atlas g μ A D m)
      (v : ℕ → SmoothCore E H atlas g μ A D m),
      Tendsto (fun n => coreGraphMap E H atlas g μ A D m (v n)) atTop (𝓝 x.val) →
      ∀ (a : ASDGeometry.Complement G) (C : Set (Model 4)),
      IsCompact C → C ⊆ CovariantWeakSobolev.chartDomain (n := 4)
        EndModel (V := EndFiber E) a →
      ∀ (β : Fin 0 → Fin 4) (l : Fin endCoefficientDimension),
      let f : ℕ → Model 4 → ℝ := fun n z =>
        CovariantWeakSobolev.tensorCoefficient EndModel endCoefficientBasis
          (gaugeTensor E (ContinuousGauge.ofSmooth E (v n).val)) a β l z
      let f0 : Model 4 → ℝ := fun z =>
        CovariantWeakSobolev.tensorCoefficient EndModel endCoefficientBasis
          (gaugeTensor E x.val.1) a β l z
      MemLp f0 2 (volume.restrict C) ∧
      (∀ n, MemLp (f n) 2 (volume.restrict C)) ∧
      Tendsto (fun n => eLpNorm (fun z => f n z - f0 z) 2 (volume.restrict C))
        atTop (𝓝 0) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m x v hv a C hC hsub β l
  let f : ℕ → Model 4 → ℝ := fun n z =>
    CovariantWeakSobolev.tensorCoefficient EndModel endCoefficientBasis
      (gaugeTensor E (ContinuousGauge.ofSmooth E (v n).val)) a β l z
  let f0 : Model 4 → ℝ := fun z =>
    CovariantWeakSobolev.tensorCoefficient EndModel endCoefficientBasis
      (gaugeTensor E x.val.1) a β l z
  let B : ℝ := ‖(endCoefficientBasis.coord l).toContinuousLinearMap‖
  have hB : 0 ≤ B := by
    change 0 ≤ ‖((endCoefficientBasis.coord l).toContinuousLinearMap : EndModel →L[ℝ] ℝ)‖
    exact norm_nonneg ((endCoefficientBasis.coord l).toContinuousLinearMap : EndModel →L[ℝ] ℝ)
  haveI : IsFiniteMeasure ((volume : Measure (Model 4)).restrict C) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact hC.measure_lt_top⟩
  have hCmeas : MeasurableSet C := hC.isClosed.measurableSet
  have hfm (n : ℕ) : AEStronglyMeasurable (f n) (volume.restrict C) := by
    have hs := (endCoefficientBasis.coord l).toContinuousLinearMap.contDiff.comp_contDiffOn
      ((v n).property.2.1 a β)
    have hc : ContinuousOn (f n) C := by
      apply (hs.continuousOn.mono hsub).congr
      intro z hz
      simp only [f, CovariantWeakSobolev.tensorCoefficient, Function.comp_def,
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    exact hc.aestronglyMeasurable hCmeas
  have hpoint : ∀ᵐ z ∂(volume.restrict C), Tendsto (fun n => f n z) atTop (𝓝 (f0 z)) := by
    filter_upwards [ae_restrict_mem hCmeas] with z hz
    exact core_chart_coefficient_tendsto E H atlas g μ A D m x v hv a β l z (hsub hz)
  have hf0m : AEStronglyMeasurable f0 (volume.restrict C) :=
    aestronglyMeasurable_of_tendsto_ae atTop hfm hpoint
  have hbound (u : ContinuousGauge E) :
      ∀ᵐ z ∂(volume.restrict C),
        ‖CovariantWeakSobolev.tensorCoefficient EndModel endCoefficientBasis
          (gaugeTensor E u) a β l z‖ ≤ B := by
    filter_upwards [ae_restrict_mem hCmeas] with z hz
    simpa only [Real.norm_eq_abs, B] using
      gauge_chart_coefficient_bound E H u a β l z (hsub hz)
  have hfLp (n : ℕ) : MemLp (f n) 2 (volume.restrict C) :=
    MemLp.of_bound (hfm n) B (hbound (ContinuousGauge.ofSmooth E (v n).val))
  have hf0Lp : MemLp f0 2 (volume.restrict C) :=
    MemLp.of_bound hf0m B (hbound x.val.1)
  have hui : UnifIntegrable f 2 (volume.restrict C) := by
    have hbLp : MemLp (fun _ : Model 4 => B) 2 (volume.restrict C) := memLp_const B
    have hbui : UnifIntegrable (fun _ : ℕ => fun _ : Model 4 => B) 2 (volume.restrict C) :=
      unifIntegrable_const (by norm_num) (by norm_num) hbLp
    apply hbui.ae_mono hfm
    intro n
    filter_upwards [hbound (ContinuousGauge.ofSmooth E (v n).val)] with z hz
    simpa only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hB] using ENNReal.ofReal_le_ofReal hz
  refine ⟨hf0Lp, hfLp, ?_⟩
  change Tendsto (fun n => eLpNorm (f n - f0) 2 (volume.restrict C)) atTop (𝓝 0)
  exact tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num) hfm hf0Lp hui hpoint
run_cmd do let e ← IO.getStderr; e.putStrLn "GAUGE_ZERO_JET:FORWARD_EVAL:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.GaugeZeroJetCompactLimit







