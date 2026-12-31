import KnotHolonomy.ProofExecution20261113.S4SameAmbientHeatTraceExpansionAndRemainder
import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisNormalTubeAndGaussianPhase
import KnotHolonomy.ProofExecution20261113.S4FixedSurfaceNormalHeatLocalization
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisTubeRoundMeasure

noncomputable section
open Set Filter Function MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators Real InnerProductSpace _root_.Topology Matrix ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

namespace KnotHolonomy.ProofExecution20261113.S4SameAmbientTwistedHeatInActualFixedTube


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B731:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8b88bb2ec3ae_B731_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem continuous_trace (d : ℕ) :
    Continuous (fun L : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) =>
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d)) L.toLinearMap) := by
  let V := EuclideanSpace ℂ (Fin d)
  let l : (V →L[ℂ] V) →ₗ[ℂ] ℂ :=
    (LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)
  exact l.continuous_of_finiteDimensional

private theorem continuous_compose {X : Type*} [TopologicalSpace X] (d : ℕ)
    (P Q : X → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (hP : Continuous P) (hQ : Continuous Q) :
    Continuous (fun x => (P x).comp (Q x)) := by
  let V := EuclideanSpace ℂ (Fin d)
  exact ((ContinuousLinearMap.compL ℂ V V V).continuous.comp hP).clm_apply hQ

private theorem positive_rotation_half (r ν : ℕ) (hr : 0 < r) (hrν : r < ν) :
    0 < Real.sin ((2 * Real.pi * (r : ℝ) / (ν : ℝ)) / 2) := by
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hr.trans hrν
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hrν' : (r : ℝ) < (ν : ℝ) := by exact_mod_cast hrν
  rw [show (2 * Real.pi * (r : ℝ) / (ν : ℝ)) / 2 = Real.pi * (r : ℝ) / (ν : ℝ) by ring]
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hr') hν)
    ((div_lt_iff₀ hν).2 (by simpa only [mul_comm] using mul_lt_mul_of_pos_left hrν' Real.pi_pos))

private theorem jacobian_norm_le_one (r : ℝ) :
    ‖(↑(Real.cos r ^ 2 * Real.sinc r) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hcos : Real.cos r ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq r, sq_nonneg (Real.sin r)]
  calc
    _ ≤ (1 : ℝ) * 1 := mul_le_mul hcos (Real.abs_sinc_le_one r) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul _

private theorem factor_coefficient (t : ℝ) (j : ℕ) (b : ℂ) :
    ((t : ℂ)^j / ((4 * (Real.pi : ℂ))^2)) * ((((t : ℂ)^2)⁻¹) * b) =
      ((t : ℂ)^j / ((4 * (Real.pi : ℂ))^2 * (t : ℂ)^2)) * b := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

run_cmd recordBoundary "TRACE_CONTINUITY_AND_PHASE_WEIGHT_BOUNDS"

theorem same_ambient_twisted_heat_localizes_on_its_actual_fixed_tube :
let S4 := S4StereographicMetric.S4;
let E2 := EuclideanSpace ℝ (Fin 2);
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let Axis := ↥RoundS4CyclicGeometry.axis;
let W := ℝ × ℝ;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let radius := fun z : W => Real.sqrt (z.1^2 + z.2^2);
let normal := fun z : W =>
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
    z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5);
let radiusS := fun y : S4 => radius ((y : E5) 3,(y : E5) 4);
let emb := fun u : E2 => (!₂[u 0,u 1,0,0] : E4);
let jac := fun z : W => (Real.cos (radius z))^2 * Real.sinc (radius z);
∀ (n k ν r m : ℕ) (ε : ℝ), 0 < r → r < ν → 0 < ε → ε < Real.pi / 2 →
  let V := EuclideanSpace ℂ (Fin (n+n));
  let M := V →L[ℂ] V;
  let tr := fun L : M => LinearMap.trace ℂ V L.toLinearMap;
  let θ := 2 * Real.pi * (r : ℝ) / (ν : ℝ);
  let θgen := 2 * Real.pi / (ν : ℝ);
  let x := fun y : S4 => ((RoundS4CyclicGeometry.sphereRotate (-θgen))^[r]) y;
  let angle := fun y : S4 => InnerProductGeometry.angle (y : E5) (x y : E5);
  let weight := fun (t : ℝ) (y : S4) => (Real.exp (-(angle y)^2 / (4*t)) : ℂ);
  let phase := fun z : W => 4 * (Real.arcsin (|Real.sin (θ/2)| * Real.sin (radius z)))^2;
  let ball := {q : Axis × W | radius q.2 < ε};
  let tube := {y : S4 | radiusS y < Real.sin ε};
  ∀ (Γ : M) (Heat : ℝ → S4 × S4 → M)
    (ρ : Fin k → S4 → ℝ) (Uloc : Fin k → ℕ → S4 × S4 → M)
    (Tpow : ℕ → S4 → M) (B : ℝ), 0 ≤ B →
    Continuous (Tpow r) →
    (∀ i : Fin k, Continuous (ρ i)) →
    (∀ (i : Fin k) (j : ℕ), Continuous (Uloc i j)) →
    let K := fun (t : ℝ) (y : S4) => ∑ i : Fin k, ρ i y •
      ((((4 * Real.pi * t)^2)⁻¹ * Real.exp (-(angle y)^2 / (4*t))) •
        ∑ j ∈ Finset.range (m+2+1), t^j • Uloc i j (x y,y));
    (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 → ∀ y : S4,
      ‖Heat t (x y,y) - K t y‖ ≤ B * t^(m+1)) →
    (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      Integrable (fun y : S4 => tr (Γ.comp ((Tpow r y).comp (Heat t (x y,y))))) μ) →
    let a := fun (j : ℕ) (y : S4) => ∑ i : Fin k, (ρ i y : ℂ) *
      tr (Γ.comp ((Tpow r y).comp (Uloc i j (x y,y))));
    let coeff := fun (t : ℝ) (j : ℕ) =>
      (t : ℂ)^j / ((4 * (Real.pi : ℂ))^2 * (t : ℂ)^2);
    let remainder := fun (t : ℝ) =>
      (∫ y : S4, tr (Γ.comp ((Tpow r y).comp (Heat t (x y,y) - K t y))) ∂μ) +
        ∑ j ∈ Finset.Icc 0 (m+2), coeff t j * ∫ y in tubeᶜ, weight t y * a j y ∂μ;
    ∃ (F : Axis × W → S4) (axisChart : E2 → Axis),
      Continuous F ∧ Measurable axisChart ∧
      (∀ (y : Axis) (z : W), (F (y,z) : E5) =
        Real.cos (radius z) • ((y : S4) : E5) + Real.sinc (radius z) • normal z) ∧
      (∀ y : Axis, F (y,(0 : W)) = (y : S4)) ∧
      (∀ u : E2, (axisChart u : S4) = S4StereographicMetric.sphereMap false (emb u)) ∧
      (∃ e : ↥ball ≃ₜ ↥tube, ∀ q : ↥ball, (e q : S4) = F q.1) ∧
      let area := Measure.map axisChart ((volume : Measure E2).withDensity
        (fun u : E2 => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb u))^2)));
      let A := fun (j : ℕ) (q : Axis × W) =>
        if radius q.2 < ε then (jac q.2 : ℂ) * a j (F q) else 0;
      let weighted := fun (t : ℝ) (f : Axis × W → ℂ) =>
        ∫ q, (if radius q.2 < ε then (Real.exp (- phase q.2 / (4*t)) : ℂ) * f q else 0)
          ∂(area.prod (volume : Measure W));
      IsFiniteMeasure area ∧
      (∀ j, Measurable (A j) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖A j q‖ ≤ C) ∧
        (∀ y : Axis, ContinuousAt (fun z : W => A j (y,z)) 0) ∧
        (∀ y : Axis, A j (y,(0 : W)) = a j (y : S4))) ∧
      (∀ j (t : ℝ), (∫ y in tube, weight t y * a j y ∂μ) = weighted t (A j)) ∧
      Tendsto remainder (𝓝[Set.Ioi 0] 0) (𝓝 0) ∧
      (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
        (∫ y : S4, tr (Γ.comp ((Tpow r y).comp (Heat t (x y,y)))) ∂μ) =
          remainder t + ∑ j ∈ Finset.Icc 0 (m+2), coeff t j * weighted t (A j)) := by
  intro S4 E2 E4 E5 Axis W
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  intro μ radius normal radiusS emb jac n k ν r m ε hr hrν hε hHalf V M tr θ θgen x angle weight phase
    ball tube Γ Heat ρ Uloc Tpow B hB hT hρ hU K hHeat hIntegrable a coeff remainder
  let _ : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  have hx (y : S4) : x y = RoundS4CyclicGeometry.sphereRotate (-θ) y := by
    change ((RoundS4CyclicGeometry.sphereRotate (-θgen))^[r]) y = _
    rw [RoundS4CyclicGeometry.sphereRotate_iterate]
    congr 1
    dsimp only [θ, θgen]
    ring
  have hTheta : Real.sin (θ / 2) ≠ 0 := (positive_rotation_half r ν hr hrν).ne'
  have hδ : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε (hHalf.trans (by linarith [Real.pi_pos]))
  have hGeometry :=
    S4ActualFixedAxisNormalTubeAndGaussianPhase.the_original_fixed_axis_has_its_actual_normal_tube_and_phase
  have hPhase := hGeometry.1
  let F : Axis × W → S4 := Classical.choose hGeometry.2
  have hFData := Classical.choose_spec hGeometry.2
  have hFCont := hFData.1
  have hFFormula := hFData.2.1
  have hFZero : ∀ y : Axis, F (y,(0 : W)) = (y : S4) := hFData.2.2.1
  have hTubeData := hFData.2.2.2.2 ε hε hHalf
  have hOpenBall : IsOpen ball := hTubeData.1
  have hOpenTube : IsOpen tube := hTubeData.2.1
  have hOnTube := hTubeData.2.2.1
  have hTubeHomeo : ∃ e : ↥ball ≃ₜ ↥tube, ∀ q : ↥ball, (e q : S4) = F q.1 := by
    let e := Classical.choose hTubeData.2.2.2.2
    exact ⟨e, (Classical.choose_spec hTubeData.2.2.2.2).1⟩
  have hRadius : Continuous radius :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hRadZero : radius (0 : W) = 0 := by simp [radius]
  have hJacZero : jac (0 : W) = 1 := by simp [jac, hRadZero]
  have hJac : Continuous jac := ((Real.continuous_cos.comp hRadius).pow 2).mul
    (Real.continuous_sinc.comp hRadius)
  have hJacBound (z : W) : ‖(jac z : ℂ)‖ ≤ 1 := jacobian_norm_le_one (radius z)
  have hBallSquared (q : Axis × W) (hq : q ∈ ball) : (angle (F q))^2 = phase q.2 := by
    obtain ⟨y,z⟩ := q
    have hq' : radius z < ε := hq
    change (InnerProductGeometry.angle (F (y,z) : E5) (x (F (y,z)) : E5))^2 = _
    rw [hx]
    have hAngle := (hOnTube y z hq').2 θ
    change InnerProductGeometry.angle (F (y,z) : E5)
      (RoundS4CyclicGeometry.sphereRotate (-θ) (F (y,z)) : E5) = _ at hAngle
    rw [hAngle]
    dsimp only [phase]
    ring
  let chord : S4 → ℝ := fun y =>
    ‖(y : E5) - (RoundS4CyclicGeometry.sphereRotate (-θ) y : E5)‖ / 2
  have hChordAngle (y : S4) : angle y = 2 * Real.arcsin (chord y) := by
    change InnerProductGeometry.angle (y : E5) (x y : E5) = _
    rw [hx]
    exact (hPhase θ y).2.2
  have hRot : Continuous (RoundS4CyclicGeometry.sphereRotate (-θ)) :=
    (RoundS4CyclicGeometry.sphereRotate_smooth (-θ)).continuous
  have hX : Continuous x := (funext hx) ▸ hRot
  have hChord : Continuous chord :=
    ((continuous_subtype_val.sub (continuous_subtype_val.comp hRot)).norm).div_const _
  have hAngleCont : Continuous angle := by
    rw [funext hChordAngle]
    exact continuous_const.mul (Real.continuous_arcsin.comp hChord)
  have hWeight (t : ℝ) : Continuous (weight t) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (((hAngleCont.pow 2).neg).div_const _))
  have hAmp (j : ℕ) : Continuous (a j) := by
    apply continuous_finsetSum
    intro i _
    have hArgs : Continuous (fun y : S4 => (x y,y)) := hX.prodMk continuous_id
    exact (Complex.continuous_ofReal.comp (hρ i)).mul
      ((continuous_trace (n+n)).comp
        (continuous_compose (n+n) _ _ continuous_const
          (continuous_compose (n+n) _ _ hT ((hU i j).comp hArgs))))
  have hBound (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖a j y‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hAmp j).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun y => (hC y (Set.mem_univ _)).trans (le_max_left _ _)⟩
  have hWeightedCont (j : ℕ) (t : ℝ) : Continuous (fun y => weight t y * a j y) :=
    (hWeight t).mul (hAmp j)
  have hWeightedInt (j : ℕ) (t : ℝ) : Integrable (fun y => weight t y * a j y) μ :=
    (hWeightedCont j t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  run_tac do liftM (recordBoundary "SAME_ROTATION_PHASE_AND_CONTINUOUS_AMPLITUDES")
  have hMeasureExist :=
    (S4ActualFixedAxisTubeRoundMeasure.actual_fixed_tube_transports_round_volume_with_exact_normal_weight
      F hFFormula).2.2.2
  let axisChart : E2 → Axis := Classical.choose hMeasureExist
  have hAxisData := Classical.choose_spec hMeasureExist
  have hAxis := hAxisData.1
  have hAxisMeas := hAxisData.2.1
  have hAreaFinite := hAxisData.2.2.1
  have hMeasure := hAxisData.2.2.2.2
  let area := Measure.map axisChart ((volume : Measure E2).withDensity
    (fun u : E2 => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb u))^2)))
  let A (j : ℕ) (q : Axis × W) := if radius q.2 < ε then (jac q.2 : ℂ) * a j (F q) else 0
  let weighted (t : ℝ) (f : Axis × W → ℂ) :=
    ∫ q, (if radius q.2 < ε then (Real.exp (- phase q.2 / (4*t)) : ℂ) * f q else 0)
      ∂(area.prod (volume : Measure W))
  have hOriginInside : radius (0 : W) < ε := hRadZero ▸ hε
  have hAProps (j : ℕ) :
      Measurable (A j) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖A j q‖ ≤ C) ∧
        (∀ y : Axis, ContinuousAt (fun z : W => A j (y,z)) 0) ∧
        (∀ y : Axis, A j (y,(0 : W)) = a j (y : S4)) := by
    obtain ⟨C,hC,hCb⟩ := hBound j
    refine ⟨?_, ⟨C,hC,?_⟩, ?_, ?_⟩
    · have hm : Measurable (fun q : Axis × W => (jac q.2 : ℂ) * a j (F q)) :=
        (((Complex.continuous_ofReal.comp hJac).comp continuous_snd).mul
          ((hAmp j).comp hFCont)).measurable
      exact hm.ite hOpenBall.measurableSet measurable_const
    · intro q
      by_cases hq : radius q.2 < ε
      · rw [show A j q = _ from ite_eq_left hq, norm_mul]
        exact (mul_le_mul_of_nonneg_right (hJacBound q.2) (norm_nonneg _)).trans
          (by simpa only [one_mul] using hCb (F q))
      · rw [show A j q = 0 from ite_eq_right hq, norm_zero]
        exact hC
    · intro y
      have hG : Continuous (fun z : W => (jac z : ℂ) * a j (F (y,z))) :=
        (Complex.continuous_ofReal.comp hJac).mul
          ((hAmp j).comp (hFCont.comp (continuous_const.prodMk continuous_id)))
      apply hG.continuousAt.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt hRadius continuous_const).mem_nhds hOriginInside] with z hz
      exact ite_eq_left hz
    · intro y
      change (if radius (0 : W) < ε then (jac (0 : W) : ℂ) * a j (F (y,0)) else 0) = _
      rw [ite_eq_left hOriginInside, hJacZero, Complex.ofReal_one, one_mul, hFZero y]
  have hInside (j : ℕ) (t : ℝ) :
      (∫ y in tube, weight t y * a j y ∂μ) = weighted t (A j) := by
    let f := fun q : Axis × W => (Real.exp (- phase q.2 / (4*t)) : ℂ) * A j q
    have hRestr : weighted t (A j) = ∫ q in ball, f q ∂(area.prod (volume : Measure W)) := by
      rw [← integral_indicator hOpenBall.measurableSet]
      apply integral_congr_ae
      filter_upwards [] with q
      by_cases hq : q ∈ ball
      · rw [Set.indicator_of_mem hq]
        exact ite_eq_left hq
      · rw [Set.indicator_of_notMem hq]
        exact ite_eq_right hq
    rw [hRestr]
    calc
      _ = ∫ q in ball, jac q.2 • (weight t (F q) * a j (F q)) ∂(area.prod (volume : Measure W)) :=
        (hMeasure ε hε hHalf).2 _ (hWeightedCont j t).measurable
      _ = _ := by
        apply setIntegral_congr_fun hOpenBall.measurableSet
        intro q hq
        have hAq : A j q = (jac q.2 : ℂ) * a j (F q) := ite_eq_left hq
        have hwq : weight t (F q) = (Real.exp (-phase q.2 / (4*t)) : ℂ) := by
          dsimp only [weight]
          rw [hBallSquared q hq]
        change jac q.2 • (weight t (F q) * a j (F q)) =
          (Real.exp (-phase q.2 / (4*t)) : ℂ) * A j q
        rw [Complex.real_smul, hwq, hAq]
        ring
  run_tac do liftM (recordBoundary "SAME_B729_WEIGHTED_COEFFICIENTS_AND_AXIS_VALUES")
  let off (j : ℕ) (t : ℝ) := ∫ y in tubeᶜ, weight t y * a j y ∂μ
  have hCut (y : S4) : y ∈ tubeᶜ ↔
      (Real.sin ε)^2 ≤ ((y : E5) 3)^2 + ((y : E5) 4)^2 := by
    change (¬ Real.sqrt (((y : E5) 3)^2 + ((y : E5) 4)^2) < Real.sin ε) ↔ _
    rw [not_lt]
    exact Real.le_sqrt hδ.le (by positivity)
  have hTail (j : ℕ) :
      Tendsto (fun t : ℝ => (((t : ℂ)^2)⁻¹) * off j t) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have h := S4FixedSurfaceNormalHeatLocalization.round_off_axis_heat_tail θ (Real.sin ε)
      hTheta hδ (a j) (hAmp j).measurable (hBound j)
    refine h.congr (fun t => ?_)
    congr 1
    dsimp only [off]
    rw [← integral_indicator hOpenTube.measurableSet.compl]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ tubeᶜ
    · rw [ite_eq_left ((hCut y).1 hy), Set.indicator_of_mem hy]
      change (Real.exp (-(4 * (Real.arcsin (chord y))^2) / (4*t)) : ℂ) * a j y =
        (Real.exp (-(angle y)^2 / (4*t)) : ℂ) * a j y
      rw [hChordAngle y]
      ring_nf
    · rw [ite_eq_right (fun h => hy ((hCut y).2 h)), Set.indicator_of_notMem hy]
  have hOffLimit (j : ℕ) :
      Tendsto (fun t : ℝ => coeff t j * off j t) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    let c (t : ℝ) := (t : ℂ)^j / ((4 * (Real.pi : ℂ))^2)
    have hc : Continuous c := (Complex.continuous_ofReal.pow j).div_const _
    have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hMul : Tendsto (fun t : ℝ => c t * ((((t : ℂ)^2)⁻¹) * off j t))
        (𝓝[Set.Ioi 0] 0) (𝓝 0) := by simpa only [mul_zero] using h.mul (hTail j)
    exact hMul.congr (fun t => factor_coefficient t j (off j t))
  let heatError (t : ℝ) :=
    ∫ y : S4, tr (Γ.comp ((Tpow r y).comp (Heat t (x y,y) - K t y))) ∂μ
  have hHeatExists : ∃ C : ℝ, 0 ≤ C ∧ (∀ y : S4, ‖Tpow r y‖ ≤ C) ∧
      (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
        (∫ y : S4, tr (Γ.comp ((Tpow r y).comp (Heat t (x y,y)))) ∂μ) =
          heatError t + ∑ j ∈ Finset.range (m+2+1), coeff t j * ∫ y, weight t y * a j y ∂μ) ∧
      (∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
        ‖heatError t‖ ≤ (μ Set.univ).toReal * ((((n+n : ℕ) : ℝ) * ‖Γ‖) * C * B) * t^(m+1)) ∧
      Tendsto heatError (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    S4SameAmbientHeatTraceExpansionAndRemainder.same_ambient_twisted_trace_has_its_gaussian_sum_and_small_remainder
      n k Γ Heat ρ Uloc ν r m Tpow B hB hHeat hT hIntegrable (fun j t _ => hWeightedInt j t)
  have hHeatData := Classical.choose_spec hHeatExists
  have hExpand := hHeatData.2.2.1
  have hHeatRem := hHeatData.2.2.2.2
  have hRemLimit : Tendsto remainder (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have hSum : Tendsto (fun t : ℝ => ∑ j ∈ Finset.Icc 0 (m+2), coeff t j * off j t)
        (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      simpa using (tendsto_finsetSum (Finset.Icc 0 (m+2)) (fun j _ => hOffLimit j))
    simpa only [zero_add] using hHeatRem.add hSum
  run_tac do liftM (recordBoundary "ACTUAL_AGY04_OFF_TUBE_AND_B726_REMAINDER")
  refine ⟨F, axisChart, hFCont, hAxisMeas, hFFormula, hFZero, hAxis, hTubeHomeo, hAreaFinite,
    hAProps, hInside, hRemLimit, ?_⟩
  intro t ht
  have hExpand' :
      (∫ y : S4, tr (Γ.comp ((Tpow r y).comp (Heat t (x y,y)))) ∂μ) =
        heatError t + ∑ j ∈ Finset.Icc 0 (m+2), coeff t j * ∫ y, weight t y * a j y ∂μ := by
    calc
      _ = heatError t + ∑ j ∈ Finset.range (m+2+1), coeff t j * ∫ y, weight t y * a j y ∂μ :=
        hExpand t ht
      _ = _ := congrArg (fun s : Finset ℕ =>
        heatError t + ∑ j ∈ s, coeff t j * ∫ y, weight t y * a j y ∂μ)
          (Nat.range_succ_eq_Icc_zero (m+2))
  calc
    _ = heatError t + ∑ j ∈ Finset.Icc 0 (m+2), coeff t j * (weighted t (A j) + off j t) := by
      rw [hExpand']
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← hInside j t]
      exact congrArg (fun z : ℂ => coeff t j * z)
        (integral_add_compl hOpenTube.measurableSet (hWeightedInt j t)).symm
    _ = _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      change heatError t + (_ + _) = (heatError t + _) + _
      abel

run_cmd recordBoundary "LITERAL_ORIGINAL_TUBE_TRACE_EXPANSION"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameAmbientTwistedHeatInActualFixedTube
