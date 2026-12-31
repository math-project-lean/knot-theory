import KnotHolonomy.ProofExecution20261113.OriginalASDLocalNormalizedGaugesConvergeInTheirGlobalJetGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
import KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDUniformPhysicalGaugesAndGlobalJetsGiveTheirGraph
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : MeasurableSpace M := borel M;
  let μ := S.measure;
  let g := S.metricData.metric;
  let A := S.reference.val.val;
  let DE := S.nativeEnd;
  let m := S.order;
  let Gauge := ASDWeightedGauge.ContinuousGauge E;
  let J := ASDWeightedGauge.PositiveJetSpace μ m;
  let Core := ASDWeightedGauge.SmoothCore E H S.atlas g μ A DE m;
  let graph := ASDWeightedGauge.coreGraphMap E H S.atlas g μ A DE m;
  let pos := ASDWeightedGauge.positiveJetMap E H S.atlas g μ A DE m;
  let frame := fun (a : M) => trivializationAt X Y a;
  let value := fun (u : Gauge) (q : M) => (show Y q from (u.map q).toContinuousLinearMap);
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let I : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let removeTrace := fun a : X => a - (((trace a) / 2 : ℂ) • I);
  ∀ (u : Gauge) (jets : J) (v : ℕ → Core) (raw : ℕ → ASDWeightedGauge.EndSection E)
    (P : X →L[ℝ] X),
    (∀ a, P a = ((trace a).re / 2) • I + removeTrace (skew a)) →
    (∀ n (a q : M) (h : q ∈ (frame a).baseSet),
      let e := (frame a).continuousLinearEquivAt ℝ q h;
      let r := P (e (raw n q));
      e (value (graph (v n)).1 q) = (‖r‖)⁻¹ • r) →
    ∀ (ε : ℕ → ℝ) (D : ℝ), (∀ n, 0 ≤ ε n ∧ ε n ≤ (1/4 : ℝ)) → Tendsto ε atTop (nhds 0) →
      0 ≤ D → (∀ n q, ‖raw n q - value u q‖ ≤ ε n) →
      (∀ n (j : Fin m), ‖WithLp.ofLp (pos (v n)) j - WithLp.ofLp jets j‖ ≤ ε n * D) →
      (∃ L : ℝ, 0 < L ∧ ∀ n (q : M) (ξ : E.Fiber q),
        ‖(graph (v n)).1.map q ξ - u.map q ξ‖ ≤ L * ε n * ‖ξ‖ ∧
        ‖((graph (v n)).1.map q).symm ξ - (u.map q).symm ξ‖ ≤ L * ε n * ‖ξ‖) ∧
      Tendsto (fun n => graph (v n)) atTop (nhds (u, jets)) ∧
      (u, jets) ∈ ASDWeightedGauge.GaugeJetSet E H S.atlas g μ A DE m

open private adjoint_in_unitary_frame from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge

open private compactOpen_of_joint_limit originalTotal_norm_continuous
  trivialization_local_norm_bound originalGauge_read_is_SU2 originalGauge_fiber_diff_bounds
  OriginalSU2 twoDet from
  KnotHolonomy.ProofExecution20261113.OriginalASDLocalNormalizedGaugesConvergeInTheirGlobalJetGraph

private theorem norm_in_unitary_frame
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] (U : W ≃ₗᵢ[ℂ] SU2Model)
    (T : ASDAdjoint.FrobeniusEnd W) (R : ASDWeightedGauge.EndModel)
    (hR : ASDAdjoint.FrobeniusEnd.toEnd SU2Model R =
      U.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd W T)) :
    ‖R‖ = ‖T‖ := by
  let A := ASDAdjoint.FrobeniusEnd.toEnd W T
  have hMul : (U.conjStarAlgEquiv A).adjoint.comp (U.conjStarAlgEquiv A) =
      U.conjStarAlgEquiv (A.adjoint.comp A) := by
    rw [← adjoint_in_unitary_frame U A]
    exact (map_mul U.conjStarAlgEquiv A.adjoint A).symm
  have hTrace (B : W →L[ℂ] W) :
      LinearMap.trace ℂ SU2Model (U.conjStarAlgEquiv B).toLinearMap =
        LinearMap.trace ℂ W B.toLinearMap :=
    LinearMap.trace_conj' B.toLinearMap U.toLinearEquiv
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    ASDAdjoint.FrobeniusEnd.inner_eq_trace, ASDAdjoint.FrobeniusEnd.inner_eq_trace,
    hR, hMul, hTrace]

private theorem normalize_near_unit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r b : X) (hr : 0 < ‖r‖) (hb : ‖b‖ = 1) :
    ‖(‖r‖⁻¹ : ℝ) • r - b‖ ≤ 2 * ‖r - b‖ := by
  have hMove : ‖(‖r‖⁻¹ : ℝ) • r - r‖ = |1 - ‖r‖| := calc
    ‖(‖r‖⁻¹ : ℝ) • r - r‖ = ‖(‖r‖⁻¹ - 1) • r‖ := by rw [sub_smul, one_smul]
    _ = |‖r‖⁻¹ - 1| * ‖r‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = |(‖r‖⁻¹ - 1) * ‖r‖| := by rw [abs_mul, abs_of_nonneg (norm_nonneg r)]
    _ = |1 - ‖r‖| := by rw [sub_mul, inv_mul_cancel₀ hr.ne', one_mul]
  have hDist : |1 - ‖r‖| ≤ ‖r - b‖ := by
    rw [← hb, abs_sub_comm]
    exact abs_norm_sub_norm_le r b
  calc
    ‖(‖r‖⁻¹ : ℝ) • r - b‖ = ‖((‖r‖⁻¹ : ℝ) • r - r) + (r - b)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖(‖r‖⁻¹ : ℝ) • r - r‖ + ‖r - b‖ := norm_add_le _ _
    _ ≤ 2 * ‖r - b‖ := by rw [hMove, two_mul]; exact add_le_add hDist le_rfl

private theorem positive_jet_tendsto {B : Type*} [MeasurableSpace B] {μ : Measure B}
    {m : ℕ} {W : Fin m → Type*} [∀ j, NormedAddCommGroup (W j)]
    (x : ℕ → PiLp 2 (fun j : Fin m => Lp (W j) 2 μ))
    (y : PiLp 2 (fun j : Fin m => Lp (W j) 2 μ))
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hBound : ∀ n (j : Fin m), ‖WithLp.ofLp (x n) j - WithLp.ofLp y j‖ ≤ b n) :
    Tendsto x atTop (𝓝 y) := by
  have hSlot (j : Fin m) :
      Tendsto (fun n => ‖WithLp.ofLp (x n) j - WithLp.ofLp y j‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => hBound n j) hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hSq : Tendsto (fun n => ‖x n - y‖ ^ 2) atTop (𝓝 0) := by
    have hSum : Tendsto (fun n => ∑ j : Fin m, ‖WithLp.ofLp (x n) j - WithLp.ofLp y j‖ ^ 2)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun (j : Fin m) _ => (hSlot j).pow 2)
    refine hSum.congr fun n => ?_
    exact (PiLp.norm_sq_eq_of_L2 (fun j : Fin m => Lp (W j) 2 μ) (x n - y)).symm
  have hSqrt := (Real.continuous_sqrt.tendsto 0).comp hSq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hSqrt

private theorem compactOpen_of_fiber_bound
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G)
    (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) (hb : Tendsto b atTop (𝓝 0))
    (φ : ℕ → ∀ q : ASDGeometry.Complement G, E.Fiber q → E.Fiber q)
    (φ₀ : ∀ q : ASDGeometry.Complement G, E.Fiber q → E.Fiber q)
    (f : ℕ → C(ASDWeightedGauge.OriginalTotal E, ASDWeightedGauge.OriginalTotal E))
    (f₀ : C(ASDWeightedGauge.OriginalTotal E, ASDWeightedGauge.OriginalTotal E))
    (hf : ∀ n z, f n z = ⟨z.proj, φ n z.proj z.snd⟩)
    (hf₀ : ∀ z, f₀ z = ⟨z.proj, φ₀ z.proj z.snd⟩)
    (hDiff : ∀ n q (ξ : E.Fiber q), ‖φ n q ξ - φ₀ q ξ‖ ≤ b n * ‖ξ‖) :
    Tendsto f atTop (𝓝 f₀) := by
  let B := ASDWeightedGauge.OriginalTotal E
  apply compactOpen_of_joint_limit
  intro z₀
  let e := trivializationAt SU2Model E.Fiber z₀.proj
  have hzBase : z₀.proj ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt SU2Model E.Fiber z₀.proj
  have hf₀Src : f₀ z₀ ∈ e.source := by
    rw [e.mem_source, hf₀ z₀]
    exact hzBase
  obtain ⟨C₀, hC₀, hLocalNorm⟩ :=
    trivialization_local_norm_bound e (originalTotal_norm_continuous E)
      (EuclideanSpace.basisFun (Fin 2) ℂ 0) (by simp) z₀.proj hzBase
  have hProj : Continuous (fun z : B => z.proj) :=
    FiberBundle.continuous_proj SU2Model E.Fiber
  have hProjTend : Tendsto (fun nz : ℕ × B => (f nz.1 nz.2).proj)
      (atTop ×ˢ 𝓝 z₀) (𝓝 (f₀ z₀).proj) := by
    have hEq : (fun nz : ℕ × B => (f nz.1 nz.2).proj) = fun nz => nz.2.proj := by
      funext nz
      rw [hf]
    have hEq₀ : (f₀ z₀).proj = z₀.proj := by rw [hf₀]
    rw [hEq, hEq₀]
    exact hProj.continuousAt.tendsto.comp tendsto_snd
  apply (e.tendsto_nhds_iff hf₀Src).mpr
  refine ⟨hProjTend, ?_⟩
  have hf₀Coord : Tendsto (fun nz : ℕ × B => (e (f₀ nz.2)).2)
      (atTop ×ˢ 𝓝 z₀) (𝓝 (e (f₀ z₀)).2) :=
    (((e.continuousAt hf₀Src).snd.comp f₀.continuous.continuousAt).tendsto).comp tendsto_snd
  have hDiffZero : Tendsto (fun nz : ℕ × B => (e (f nz.1 nz.2)).2 - (e (f₀ nz.2)).2)
      (atTop ×ˢ 𝓝 z₀) (𝓝 0) := by
    let Mz : ℝ := ‖z₀.snd‖ + 1
    have hZ₂ : ∀ᶠ z : B in 𝓝 z₀,
        z.proj ∈ e.baseSet ∧
          ∀ w : E.Fiber z.proj, ‖e.continuousLinearMapAt ℂ z.proj w‖ ≤ C₀ * ‖w‖ :=
      hProj.continuousAt hLocalNorm
    have hZ₃ : ∀ᶠ z : B in 𝓝 z₀, ‖z.snd‖ < Mz :=
      (originalTotal_norm_continuous E).continuousAt
        ((isOpen_Iio (a := Mz)).mem_nhds (show ‖z₀.snd‖ < Mz by dsimp [Mz]; linarith))
    have hN : Tendsto (fun n => C₀ * (b n * Mz)) atTop (𝓝 0) := by
      simpa only [zero_mul, mul_zero] using (hb.mul_const Mz).const_mul C₀
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hN.comp tendsto_fst)
    filter_upwards [tendsto_snd.eventually (hZ₂.and hZ₃)] with nz hZ
    obtain ⟨⟨hBase, hTriv⟩, hNormZ⟩ := hZ
    have hSub : (e (f nz.1 nz.2)).2 - (e (f₀ nz.2)).2 =
        e.continuousLinearMapAt ℂ nz.2.proj (φ nz.1 nz.2.proj nz.2.snd - φ₀ nz.2.proj nz.2.snd) := by
      rw [hf, hf₀, map_sub, e.continuousLinearMapAt_apply_of_mem ℂ hBase,
        e.continuousLinearMapAt_apply_of_mem ℂ hBase]
    change ‖(e (f nz.1 nz.2)).2 - (e (f₀ nz.2)).2‖ ≤ C₀ * (b nz.1 * Mz)
    rw [hSub]
    calc
      _ ≤ C₀ * ‖φ nz.1 nz.2.proj nz.2.snd - φ₀ nz.2.proj nz.2.snd‖ := hTriv _
      _ ≤ C₀ * (b nz.1 * ‖nz.2.snd‖) :=
        mul_le_mul_of_nonneg_left (hDiff nz.1 nz.2.proj nz.2.snd) hC₀.le
      _ ≤ C₀ * (b nz.1 * Mz) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNormZ.le (hb0 nz.1)) hC₀.le
  simpa only [sub_add_cancel, zero_add] using hDiffZero.add hf₀Coord

set_option maxHeartbeats 6000000 in
theorem the_same_normalized_native_gauges_with_global_positive_errors_enter_the_original_graph :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let _ : MeasurableSpace M := borel M
  intro μ g A DE m Gauge J Core graph pos frame value op ofOp I adj trace skew removeTrace
    u jets v raw P hFormula hNorm ε D hεRange hε hD hRaw hJets
  obtain ⟨P₀, R, hP₀Formula, _, _, hP₀Bound, _, _, _, _, hFixed, _⟩ :=
    OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction.the_original_end_frobenius_model_has_its_literal_smooth_equivariant_su2_retraction
  have hProject : P = P₀ := by
    apply ContinuousLinearMap.ext
    intro a
    exact (hFormula a).trans (hP₀Formula a).symm
  have hPBound : ‖P‖ ≤ 1 := by
    rw [hProject]
    exact hP₀Bound
  let gn (n : ℕ) : Gauge := (graph (v n)).1
  let readAt (q : M) (h : Gauge) : X :=
    (frame q).continuousLinearMapAt ℝ q (value h q)
  have hReadBound (n : ℕ) (q : M) :
      ‖readAt q (gn n) - readAt q u‖ ≤ 2 * ε n := by
    have hq : q ∈ (frame q).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt X Y q
    let e := (frame q).continuousLinearEquivAt ℝ q hq
    have hRead (h : Gauge) : readAt q h = e (value h q) := by
      have hL := (frame q).coe_continuousLinearEquivAt_eq' (R := ℝ) hq
      change (frame q).continuousLinearMapAt ℝ q (value h q) = _
      rw [← hL]
      rfl
    have hSU : OriginalSU2 (e (value u q)) := by
      rw [← hRead u]
      exact originalGauge_read_is_SU2 S q q hq u
    let b : X := e (value u q)
    let r : X := P (e (raw n q))
    have hFix := hFixed b (by simpa only [OriginalSU2, twoDet] using hSU)
    have hUnit : ‖b‖ = 1 := hFix.1
    have hPb : P b = b := by
      rw [hProject]
      exact hFix.2.1
    let U := H.unitaryFrame q q hq
    have hFrame (T : Y q) : ‖e T‖ = ‖T‖ := by
      apply norm_in_unitary_frame U T (e T)
      change ASDAdjoint.FrobeniusEnd.toEnd SU2Model
        ((frame q).continuousLinearEquivAt ℝ q hq T) = _
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
      exact H.frame_conjugation q q hq T
    have hProjected : ‖r - b‖ ≤ ε n := calc
      ‖r - b‖ = ‖P (e (raw n q) - b)‖ := by
        rw [map_sub, hPb]
      _ ≤ ‖P‖ * ‖e (raw n q) - b‖ := P.le_opNorm _
      _ ≤ ‖e (raw n q) - b‖ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hPBound (norm_nonneg (e (raw n q) - b))
      _ = ‖raw n q - value u q‖ := by
        change ‖e (raw n q) - e (value u q)‖ = _
        rw [← map_sub]
        exact hFrame _
      _ ≤ ε n := hRaw n q
    have hRLower : (3 / 4 : ℝ) ≤ ‖r‖ := by
      have hReverse := abs_norm_sub_norm_le r b
      rw [hUnit] at hReverse
      linarith [neg_le_abs (‖r‖ - 1), (hεRange n).2]
    have hRPos : 0 < ‖r‖ := lt_of_lt_of_le (by norm_num) hRLower
    have hRet : e (value (gn n) q) = (‖r‖)⁻¹ • r := hNorm n q q hq
    rw [hRead (gn n), hRead u, hRet]
    change ‖(‖r‖⁻¹ : ℝ) • r - b‖ ≤ _
    exact (normalize_near_unit r b hRPos hUnit).trans
      (mul_le_mul_of_nonneg_left hProjected (by norm_num))
  let Cop : ℝ := ‖(ASDAdjoint.FrobeniusEnd.operatorEquiv V).toContinuousLinearMap‖
  let L : ℝ := 2 * (Cop + 1)
  have hCop : 0 ≤ Cop :=
    norm_nonneg ((ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).toContinuousLinearMap)
  have hL : 0 < L := by
    dsimp [L]
    linarith
  have hFiber (n : ℕ) (q : M) (ξ : E.Fiber q) :
      ‖(gn n).map q ξ - u.map q ξ‖ ≤ L * ε n * ‖ξ‖ ∧
      ‖((gn n).map q).symm ξ - (u.map q).symm ξ‖ ≤ L * ε n * ‖ξ‖ := by
    have hq : q ∈ (frame q).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt X Y q
    have hEval := originalGauge_fiber_diff_bounds S q q hq (gn n) u ξ
    have he : Cop * ‖readAt q (gn n) - readAt q u‖ ≤ L * ε n := calc
      _ ≤ Cop * (2 * ε n) := mul_le_mul_of_nonneg_left (hReadBound n q) hCop
      _ = (2 * Cop) * ε n := by ring
      _ ≤ L * ε n := by
        exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (hεRange n).1
    have hE := mul_le_mul_of_nonneg_right he (norm_nonneg ξ)
    exact ⟨hEval.1.trans hE, hEval.2.trans hE⟩
  let b : ℕ → ℝ := fun n => L * ε n
  have hb0 (n : ℕ) : 0 ≤ b n := mul_nonneg hL.le (hεRange n).1
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, mul_zero] using hε.const_mul L
  have hGaugeLim : Tendsto gn atTop (𝓝 u) := by
    let evalPair := fun h : Gauge =>
      (ASDWeightedGauge.ContinuousGauge.forward E h, ASDWeightedGauge.ContinuousGauge.backward E h)
    have hInd : Topology.IsInducing evalPair := ⟨rfl⟩
    apply hInd.tendsto_nhds_iff.mpr
    refine (compactOpen_of_fiber_bound E b hb0 hb
      (fun n q ξ => (gn n).map q ξ) (fun q ξ => u.map q ξ)
      (fun n => ASDWeightedGauge.ContinuousGauge.forward E (gn n))
      (ASDWeightedGauge.ContinuousGauge.forward E u)
      (fun _ _ => rfl) (fun _ => rfl) (fun n q ξ => (hFiber n q ξ).1)).prodMk_nhds ?_
    exact compactOpen_of_fiber_bound E b hb0 hb
      (fun n q ξ => ((gn n).map q).symm ξ) (fun q ξ => (u.map q).symm ξ)
      (fun n => ASDWeightedGauge.ContinuousGauge.backward E (gn n))
      (ASDWeightedGauge.ContinuousGauge.backward E u)
      (fun _ _ => rfl) (fun _ => rfl) (fun n q ξ => (hFiber n q ξ).2)
  have hJetLim : Tendsto (fun n => pos (v n)) atTop (𝓝 jets) :=
    positive_jet_tendsto (fun n => pos (v n)) jets (fun n => ε n * D)
      (by simpa only [zero_mul] using hε.mul_const D) hJets
  have hGraphLim : Tendsto (fun n => graph (v n)) atTop (𝓝 (u, jets)) :=
    hGaugeLim.prodMk_nhds hJetLim
  have hMem : (u, jets) ∈ ASDWeightedGauge.GaugeJetSet E H S.atlas g μ A DE m :=
    mem_closure_of_tendsto hGraphLim (Eventually.of_forall fun n => mem_range_self (v n))
  exact ⟨⟨L, hL, hFiber⟩, hGraphLim, hMem⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDUniformPhysicalGaugesAndGlobalJetsGiveTheirGraph
