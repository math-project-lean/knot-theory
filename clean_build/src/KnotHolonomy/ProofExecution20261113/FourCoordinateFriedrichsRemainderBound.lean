import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.FDeriv.Const

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped ContDiff MeasureTheory _root_.Topology NNReal ENNReal BoundedContinuousFunction

private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev L2 := Lp Fiber 2 (volume : Measure E4)
private abbrev Coefficient := BoundedContinuousFunction E4 (Fiber →L[ℂ] Fiber)

local instance coefficientActionOpNorm : Norm (Coefficient →L[ℂ] (L2 →L[ℂ] L2)) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ) (E := Coefficient) (F := L2 →L[ℂ] L2)

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsRemainderBound

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B317:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_26767b01f747_B317_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B317" then
    IO.FS.withFile "B317_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private theorem coefficient_memLp (a : Coefficient) : MemLp a ∞ (volume : Measure E4) :=
  memLp_top_of_bound a.continuous.aestronglyMeasurable ‖a‖
    (Eventually.of_forall a.norm_coe_le_norm)

private def l2Multiplier (a : Coefficient) : L2 →L[ℂ] L2 :=
  (ContinuousLinearMap.id ℂ (Fiber →L[ℂ] Fiber)).holderL (volume : Measure E4) ∞ 2 2
    ((coefficient_memLp a).toLp a)

private theorem l2Multiplier_ae (a : Coefficient) (u : L2) :
    (fun x : E4 => (l2Multiplier a u) x) =ᵐ[(volume : Measure E4)]
      fun x : E4 => a x (u x) := by
  filter_upwards [(ContinuousLinearMap.id ℂ (Fiber →L[ℂ] Fiber)).coeFn_holder
    (r := 2) ((coefficient_memLp a).toLp a) u, (coefficient_memLp a).coeFn_toLp] with x hm ha
  change l2Multiplier a u x = _ at hm
  rw [hm]
  change ((coefficient_memLp a).toLp a) x (u x) = _
  rw [ha]

private theorem l2Multiplier_bound (a : Coefficient) (u : L2) :
    ‖l2Multiplier a u‖ ≤ ‖a‖ * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [l2Multiplier_ae a u] with x hx
  rw [hx]
  exact ((a x).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _))

private theorem l2Multiplier_add (a b : Coefficient) :
    l2Multiplier (a + b) = l2Multiplier a + l2Multiplier b := by
  ext u : 1
  apply Lp.ext
  filter_upwards [l2Multiplier_ae (a + b) u, l2Multiplier_ae a u, l2Multiplier_ae b u,
    Lp.coeFn_add (l2Multiplier a u) (l2Multiplier b u)] with x hab ha hb hs
  change l2Multiplier (a + b) u x = (l2Multiplier a u + l2Multiplier b u) x
  rw [hab, hs]
  simp only [Pi.add_apply, ha, hb, BoundedContinuousFunction.add_apply, add_apply]

private theorem l2Multiplier_smul (c : ℂ) (a : Coefficient) :
    l2Multiplier (c • a) = c • l2Multiplier a := by
  ext u : 1
  apply Lp.ext
  filter_upwards [l2Multiplier_ae (c • a) u, l2Multiplier_ae a u,
    Lp.coeFn_smul c (l2Multiplier a u)] with x hca ha hs
  change l2Multiplier (c • a) u x = (c • l2Multiplier a u) x
  rw [hca, hs]
  simp only [Pi.smul_apply, ha, BoundedContinuousFunction.smul_apply, smul_apply]

private def linearMultiplier : Coefficient →ₗ[ℂ] (L2 →L[ℂ] L2) where
  toFun := l2Multiplier
  map_add' := l2Multiplier_add
  map_smul' := l2Multiplier_smul

private theorem linearMultiplier_bound (a : Coefficient) :
    ‖linearMultiplier a‖ ≤ 1 * ‖a‖ := by
  change ‖l2Multiplier a‖ ≤ 1 * ‖a‖
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (l2Multiplier_bound a)

private def matrixMultiplier : Coefficient →L[ℂ] (L2 →L[ℂ] L2) :=
  { linearMultiplier with
    cont := AddMonoidHomClass.continuous_of_bound linearMultiplier 1 linearMultiplier_bound }

private theorem matrixMultiplier_norm_le_one : ‖matrixMultiplier‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one linearMultiplier_bound

run_cmd recordBoundary "ACTUAL_COMPLEX_MATRIX_MULTIPLIER_END"

private def difference (a : Coefficient) (w : E4) : Coefficient :=
  a - a.compContinuous ⟨fun x : E4 => x - w, continuous_id.sub continuous_const⟩

private theorem difference_apply (a : Coefficient) (w x : E4) :
    difference a w x = a x - a (x - w) := rfl

private theorem difference_lipschitz (a : Coefficient) (L : ℝ≥0) (ha : LipschitzWith L a) :
    LipschitzWith L (difference a) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  intro x
  have h := ha.dist_le_mul (x - w) (x - z)
  simpa only [difference_apply, dist_eq_norm, sub_sub_sub_cancel_left, norm_neg] using h

private theorem difference_norm_le (a : Coefficient) (L : ℝ≥0) (ha : LipschitzWith L a)
    (w : E4) : ‖difference a w‖ ≤ (L : ℝ) * ‖w‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  simpa [difference_apply, dist_eq_norm] using ha.dist_le_mul x (x - w)

private theorem compact_support_integrable {V : Type} [NormedAddCommGroup V]
    {f : E4 → V} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable f (volume : Measure E4) := by
  obtain ⟨B, hBound⟩ := hc.bddAbove_image hf.norm.continuousOn
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc
    _ ≤ ∫⁻ z : E4, (tsupport f).indicator (fun _ => ENNReal.ofReal B) z := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ tsupport f
      · rw [Set.indicator_of_mem hz]
        exact ENNReal.ofReal_le_ofReal (hBound ⟨z, hz, rfl⟩)
      · have hzZero : f z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [Set.indicator_of_notMem hz, hzZero]
    _ < (⊤ : ℝ≥0∞) := by
      rw [lintegral_indicator_const (isClosed_tsupport f).measurableSet]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.measure_lt_top

run_cmd recordBoundary "COEFFICIENT_DIFFERENCE_AND_COMPACT_INTEGRABILITY_END"

theorem original_friedrichs_principal_remainder_l2_bound :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let H := Lp C 2 (volume : Measure E4);
    let A := BoundedContinuousFunction E4 (C →L[ℂ] C);
    ∃ M : A →L[ℂ] (H →L[ℂ] H),
      ‖M‖ ≤ 1 ∧ (∀ (a : A) (u : H), (fun x : E4 => (M a u) x) =ᵐ[(volume : Measure E4)]
        fun x : E4 => a x (u x)) ∧
      ∀ T : E4 → H →ₗᵢ[ℝ] H, (∀ u : H, Continuous (fun z : E4 => T z u)) →
        ∀ (a b : A) (L : ℝ≥0), LipschitzWith L a →
        ∀ k : E4 → ℝ, ContDiff ℝ ∞ k → HasCompactSupport k →
        ∀ (i : Fin 4) (ε : ℝ), 0 < ε → ∀ u : H,
          let Δ := fun w : E4 => a - a.compContinuous ⟨fun x : E4 => x - w,
            continuous_id.sub continuous_const⟩;
          let Dk := fun z : E4 => fderiv ℝ k z (basis i);
          let F := fun z : E4 => (Dk z / ε) • M (Δ (ε • z)) (T (ε • z) u) +
            k z • T (ε • z) (M b u);
          Integrable F (volume : Measure E4) ∧
          ‖∫ z : E4, F z‖ ≤
            ((L : ℝ) * (∫ z : E4, ‖z‖ * |Dk z|) + ‖b‖ * (∫ z : E4, |k z|)) * ‖u‖ := by
  refine ⟨matrixMultiplier, matrixMultiplier_norm_le_one, l2Multiplier_ae, ?_⟩
  intro T hT a b L ha k hk hkCompact i ε hε u
  let Dk : E4 → ℝ := fun z => fderiv ℝ k z (basis i)
  let P (z : E4) : L2 := (Dk z / ε) • matrixMultiplier (difference a (ε • z)) (T (ε • z) u)
  let Q (z : E4) : L2 := k z • T (ε • z) (matrixMultiplier b u)
  let d (z : E4) : ℝ := ‖z‖ * |Dk z|
  let g (z : E4) : ℝ := |k z|
  change Integrable (fun z => P z + Q z) (volume : Measure E4) ∧
    ‖∫ z : E4, P z + Q z‖ ≤
      ((L : ℝ) * (∫ z : E4, d z) + ‖b‖ * (∫ z : E4, g z)) * ‖u‖
  have hDk : Continuous Dk :=
    (ContinuousLinearMap.apply ℝ ℝ (basis i)).continuous.comp (hk.continuous_fderiv (by simp))
  have hDkCompact : HasCompactSupport Dk := HasCompactSupport.fderiv_apply ℝ hkCompact (basis i)
  have hScale : Continuous (fun z : E4 => ε • z) :=
    (continuous_const : Continuous (fun _ : E4 => ε)).smul
      (continuous_id : Continuous (fun z : E4 => z))
  have hPrincipal : Continuous (fun z : E4 =>
      matrixMultiplier (difference a (ε • z)) (T (ε • z) u)) :=
    (matrixMultiplier.continuous.comp
      ((difference_lipschitz a L ha).continuous.comp hScale)).clm_apply ((hT u).comp hScale)
  have hFactor : HasCompactSupport (fun z : E4 => Dk z / ε) :=
    hDkCompact.comp_left (g := fun t : ℝ => t / ε) (zero_div ε)
  have hP : Integrable P (volume : Measure E4) :=
    compact_support_integrable ((hDk.div_const ε).smul hPrincipal) hFactor.smul_right
  have hQ : Integrable Q (volume : Measure E4) :=
    compact_support_integrable (hk.continuous.smul ((hT (matrixMultiplier b u)).comp hScale))
      hkCompact.smul_right
  have hd : Integrable d (volume : Measure E4) :=
    compact_support_integrable (continuous_norm.mul hDk.abs) hDkCompact.abs.mul_left
  have hg : Integrable g (volume : Measure E4) :=
    compact_support_integrable hk.continuous.abs hkCompact.abs
  have hPNorm (z : E4) : ‖P z‖ ≤ ((L : ℝ) * ‖u‖) * d z := by
    have hM : ‖matrixMultiplier (difference a (ε • z)) (T (ε • z) u)‖ ≤
        (L : ℝ) * ‖ε • z‖ * ‖u‖ := by
      change ‖l2Multiplier (difference a (ε • z)) (T (ε • z) u)‖ ≤ _
      rw [← (T (ε • z)).norm_map u]
      exact (l2Multiplier_bound (difference a (ε • z)) (T (ε • z) u)).trans
        (mul_le_mul_of_nonneg_right (difference_norm_le a L ha (ε • z)) (norm_nonneg _))
    calc
      ‖P z‖ = (|Dk z| / ε) * ‖matrixMultiplier (difference a (ε • z)) (T (ε • z) u)‖ := by
        simp only [P, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hε]
      _ ≤ (|Dk z| / ε) * ((L : ℝ) * ‖ε • z‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hM (div_nonneg (abs_nonneg _) hε.le)
      _ = _ := by
        rw [norm_smul, Real.norm_of_nonneg hε.le]
        unfold d
        field_simp [hε.ne']
  have hQNorm (z : E4) : ‖Q z‖ ≤ (‖b‖ * ‖u‖) * g z := by
    calc
      ‖Q z‖ = |k z| * ‖matrixMultiplier b u‖ := by
        change ‖k z • T (ε • z) (matrixMultiplier b u)‖ = _
        rw [norm_smul, (T (ε • z)).norm_map, Real.norm_eq_abs]
      _ ≤ |k z| * (‖b‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (l2Multiplier_bound b u) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have hMajorant : Integrable (fun z : E4 =>
      ((L : ℝ) * ‖u‖) * d z + (‖b‖ * ‖u‖) * g z) volume :=
    (hd.const_mul _).add (hg.const_mul _)
  refine ⟨hP.add hQ, ?_⟩
  calc
    ‖∫ z : E4, P z + Q z‖ ≤ ∫ z : E4, ‖P z + Q z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : E4, ((L : ℝ) * ‖u‖) * d z + (‖b‖ * ‖u‖) * g z :=
      integral_mono (hP.add hQ).norm hMajorant
        (fun z => (norm_add_le (P z) (Q z)).trans (add_le_add (hPNorm z) (hQNorm z)))
    _ = _ := by
      rw [integral_add (hd.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul]
      ring

run_cmd recordBoundary "EXACT_UNSCALED_FRIEDRICHS_REMAINDER_L2_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsRemainderBound
