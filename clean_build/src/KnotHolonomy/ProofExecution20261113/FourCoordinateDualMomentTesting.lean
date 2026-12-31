import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateDualMomentTesting

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B348:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d9db0648bb16_B348_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B348" then
    IO.FS.withFile "B348_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private abbrev μ : Measure E4 := volume
private abbrev L2Real := Lp ℝ 2 μ

private abbrev conjugate (p : ℝ) : ℝ := p / (p - 1)

private abbrev region (v : E4 → ℝ) (n : ℕ) : Set E4 :=
  Metric.ball (0 : E4) ((n : ℝ) + 1) ∩ {x : E4 | |v x| ≤ (n : ℝ) + 1}

private def signedPower (p a : ℝ) : ℝ :=
  if 0 ≤ a then |a| ^ (p - 1) else -(|a| ^ (p - 1))

private abbrev localMoment (p : ℝ) (v : E4 → ℝ) (n : ℕ) : E4 → ℝ :=
  (region v n).indicator (fun x : E4 => |v x| ^ p)

private abbrev testField (p : ℝ) (v : E4 → ℝ) (n : ℕ) : E4 → ℝ :=
  (region v n).indicator (fun x : E4 => signedPower p (v x))

private theorem abs_power_measurable {v : E4 → ℝ} (hv : Measurable v) {r : ℝ} (hr : 0 ≤ r) :
    Measurable (fun x : E4 => |v x| ^ r) :=
  (Real.continuous_rpow_const hr).measurable.comp (continuous_abs.measurable.comp hv)

private theorem region_measurable {v : E4 → ℝ} (hv : Measurable v) (n : ℕ) :
    MeasurableSet (region v n) :=
  measurableSet_ball.inter (measurableSet_le (continuous_abs.measurable.comp hv) measurable_const)

private theorem region_finite (v : E4 → ℝ) (n : ℕ) : μ (region v n) ≠ ⊤ :=
  ((measure_mono (inter_subset_left : region v n ⊆ Metric.ball (0 : E4) ((n : ℝ) + 1))).trans_lt
    (measure_ball_lt_top : μ (Metric.ball (0 : E4) ((n : ℝ) + 1)) < ⊤)).ne

private theorem region_mono (v : E4 → ℝ) : Monotone (region v) := by
  intro m n hmn x hx
  have hmnReal : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hR : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith
  exact ⟨Metric.ball_subset_ball hR hx.1, hx.2.trans hR⟩

private theorem region_covers (v : E4 → ℝ) (x : E4) : ∃ n, x ∈ region v n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ |v x|)
  have hR : max ‖x‖ |v x| < (n : ℝ) + 1 := lt_trans hn (by linarith)
  refine ⟨n, ?_, ((le_max_right _ _).trans_lt hR).le⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact (le_max_left _ _).trans_lt hR

private theorem abs_signedPower (p a : ℝ) : |signedPower p a| = |a| ^ (p - 1) := by
  have hn : 0 ≤ |a| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg a) _
  by_cases ha : 0 ≤ a
  · rw [signedPower, ite_eq_left ha, abs_of_nonneg hn]
  · rw [signedPower, ite_eq_right ha, abs_neg, abs_of_nonneg hn]

private theorem self_mul_signedPower (p a : ℝ) (hp : 0 < p) :
    a * signedPower p a = |a| ^ p := by
  have hSign : a * signedPower p a = |a| * |a| ^ (p - 1) := by
    by_cases ha : 0 ≤ a
    · rw [signedPower, ite_eq_left ha, abs_of_nonneg ha]
    · rw [signedPower, ite_eq_right ha, mul_neg, ← neg_mul, abs_of_neg (lt_of_not_ge ha)]
  rw [hSign]
  by_cases ha : a = 0
  · simp [ha, Real.zero_rpow hp.ne']
  · calc
      _ = |a| ^ (1 : ℝ) * |a| ^ (p - 1) := by rw [Real.rpow_one]
      _ = |a| ^ (1 + (p - 1)) := (Real.rpow_add (abs_pos.mpr ha) _ _).symm
      _ = _ := by rw [show 1 + (p - 1) = p by ring]

private theorem conjugate_exponents (p : ℝ) (hp : 2 < p) :
    0 < conjugate p ∧ (p - 1) * conjugate p = p ∧ 1 - 1 / conjugate p = 1 / p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  unfold conjugate
  refine ⟨div_pos hp0 hp1, ?_, ?_⟩
  · field_simp [hp1.ne']
  · field_simp [hp0.ne', hp1.ne']
    ring

private theorem actual_test_memLp (p : ℝ) (hp : 2 < p) {v : E4 → ℝ} (hv : Measurable v)
    (n : ℕ) (r : ℝ≥0∞) : MemLp (testField p v n) r μ := by
  have hp1 : 0 < p - 1 := by linarith
  let finiteMeasure : IsFiniteMeasure (μ.restrict (region v n)) :=
    isFiniteMeasure_restrict.mpr (region_finite v n)
  have hPower := abs_power_measurable hv hp1.le
  have hTestMeas : Measurable (fun x : E4 => signedPower p (v x)) :=
    Measurable.ite (measurableSet_le measurable_const hv) hPower hPower.neg
  apply (memLp_indicator_iff_restrict (region_measurable hv n)).mpr
  apply MemLp.of_bound hTestMeas.aestronglyMeasurable (((n : ℝ) + 1) ^ (p - 1))
  filter_upwards [ae_restrict_mem (μ := μ) (region_measurable hv n)] with x hx
  rw [Real.norm_eq_abs, abs_signedPower]
  exact Real.rpow_le_rpow (abs_nonneg _) hx.2 hp1.le

private theorem local_readouts (p : ℝ) (hp : 2 < p) (v : E4 → ℝ) (n : ℕ) (x : E4) :
    v x * testField p v n x = localMoment p v n x ∧
      |testField p v n x| ^ conjugate p = localMoment p v n x := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hq, hMul, _⟩ := conjugate_exponents p hp
  by_cases hx : x ∈ region v n
  · rw [show testField p v n x = signedPower p (v x) from indicator_of_mem hx _,
      show localMoment p v n x = |v x| ^ p from indicator_of_mem hx _]
    exact ⟨self_mul_signedPower p (v x) hp0, by
      rw [abs_signedPower, ← Real.rpow_mul (abs_nonneg _), hMul]⟩
  · rw [show testField p v n x = 0 from indicator_of_notMem hx _,
      show localMoment p v n x = 0 from indicator_of_notMem hx _]
    simp [Real.zero_rpow hq.ne']

run_cmd recordBoundary "MEASURABLE_BOUNDED_ACTUAL_DUAL_TESTS_END"


private theorem cancel_dual_bound (p J A : ℝ) (hp : 2 < p) (hJ : 0 ≤ J) (hA : 0 ≤ A)
    (h : J ≤ A * J ^ (1 / conjugate p)) : J ≤ A ^ p := by
  have hp0 : 0 < p := by linarith
  by_cases hZero : J = 0
  · rw [hZero]
    exact Real.rpow_nonneg hA p
  have hJpos : 0 < J := lt_of_le_of_ne hJ (Ne.symm hZero)
  have hPowPos : 0 < J ^ (1 / conjugate p) := Real.rpow_pos_of_pos hJpos _
  have hQuot : J / J ^ (1 / conjugate p) ≤ A := (div_le_iff₀ hPowPos).mpr h
  have hExp := (conjugate_exponents p hp).2.2
  have hRoot : J ^ (1 / p) ≤ A := by
    rw [← hExp, Real.rpow_sub hJpos, Real.rpow_one]
    exact hQuot
  calc
    J = (J ^ (1 / p)) ^ p := by
      rw [← Real.rpow_mul hJ, one_div_mul_cancel hp0.ne', Real.rpow_one]
    _ ≤ A ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hJ _) hRoot hp0.le

private abbrev DualBound (p : ℝ) (F : L2Real) (A : ℝ) : Prop :=
  ∀ h : L2Real, MemLp (fun x : E4 => h x) (ENNReal.ofReal (conjugate p)) μ →
    |∫ x : E4, F x * h x ∂μ| ≤ A *
      (∫⁻ x : E4, ENNReal.ofReal (|h x| ^ conjugate p) ∂μ).toReal ^ (1 / conjugate p)

private theorem finite_local_moment (p : ℝ) (hp : 2 < p) (F : L2Real)
    (A : ℝ) (hA : 0 ≤ A) (hDual : DualBound p F A) (n : ℕ) :
    (∫⁻ x : E4, ENNReal.ofReal (localMoment p F n x) ∂μ) ≤ ENNReal.ofReal (A ^ p) := by
  let v : E4 → ℝ := F
  have hv : Measurable v := (Lp.stronglyMeasurable F).measurable
  have hMem2 := actual_test_memLp p hp hv n 2
  let h : L2Real := hMem2.toLp (testField p v n)
  have hAE : (fun x : E4 => h x) =ᵐ[μ] testField p v n := hMem2.coeFn_toLp
  have hTestLp : MemLp (fun x : E4 => h x) (ENNReal.ofReal (conjugate p)) μ :=
    MemLp.ae_eq hAE.symm (actual_test_memLp p hp hv n _)
  have hProdAE : (fun x : E4 => F x * h x) =ᵐ[μ] localMoment p v n := by
    filter_upwards [hAE] with x hx
    change h x = testField p v n x at hx
    rw [hx]
    exact (local_readouts p hp v n x).1
  have hPowAE : (fun x : E4 => |h x| ^ conjugate p) =ᵐ[μ] localMoment p v n := by
    filter_upwards [hAE] with x hx
    change h x = testField p v n x at hx
    rw [hx]
    exact (local_readouts p hp v n x).2
  have hProdInt : Integrable (fun x : E4 => F x * h x) μ := by
    simpa only [Real.inner_apply, mul_comm] using (L2.integrable_inner (𝕜 := ℝ) F h)
  have hJInt : Integrable (localMoment p v n) μ := hProdInt.congr hProdAE
  have hNonneg (x : E4) : 0 ≤ localMoment p v n x := by
    by_cases hx : x ∈ region v n
    · rw [show localMoment p v n x = |v x| ^ p from indicator_of_mem hx _]
      exact Real.rpow_nonneg (abs_nonneg _) _
    · rw [show localMoment p v n x = 0 from indicator_of_notMem hx _]
  let J : ℝ := ∫ x : E4, localMoment p v n x ∂μ
  have hJ : 0 ≤ J := integral_nonneg hNonneg
  have hJN : (∫⁻ x : E4, ENNReal.ofReal (localMoment p v n x) ∂μ) = ENNReal.ofReal J :=
    (ofReal_integral_eq_lintegral_ofReal hJInt (Eventually.of_forall hNonneg)).symm
  have hTestIntegral : (∫ x : E4, F x * h x ∂μ) = J :=
    integral_congr_ae hProdAE
  have hTestMoment : (∫⁻ x : E4, ENNReal.ofReal (|h x| ^ conjugate p) ∂μ) = ENNReal.ofReal J :=
    (lintegral_congr_ae (hPowAE.mono (fun _ hx => congrArg ENNReal.ofReal hx))).trans hJN
  have hAt := hDual h hTestLp
  rw [hTestIntegral, abs_of_nonneg hJ, hTestMoment, ENNReal.toReal_ofReal hJ] at hAt
  change (∫⁻ x : E4, ENNReal.ofReal (localMoment p v n x) ∂μ) ≤ _
  rw [hJN]
  exact ENNReal.ofReal_le_ofReal (cancel_dual_bound p J A hp hJ hA hAt)

run_cmd recordBoundary "ACTUAL_FINITE_BOTH_MOMENTS_AND_CANCELLATION_END"

private theorem whole_moment (p : ℝ) (hp : 2 < p) (F : L2Real)
    (A : ℝ) (hA : 0 ≤ A) (hDual : DualBound p F A) :
    (∫⁻ x : E4, ENNReal.ofReal (|F x| ^ p) ∂μ) ≤ ENNReal.ofReal (A ^ p) := by
  let v : E4 → ℝ := F
  have hv : Measurable v := (Lp.stronglyMeasurable F).measurable
  have hp0 : 0 < p := by linarith
  let G (n : ℕ) (x : E4) : ℝ≥0∞ := ENNReal.ofReal (localMoment p v n x)
  have hMeas (n : ℕ) : Measurable (G n) :=
    ENNReal.measurable_ofReal.comp ((abs_power_measurable hv hp0.le).indicator (region_measurable hv n))
  have hMono : Monotone G := by
    intro m n hmn x
    by_cases hx : x ∈ region v m
    · have hy := region_mono v hmn hx
      simp [G, localMoment, indicator_of_mem hx, indicator_of_mem hy]
    · simp [G, localMoment, indicator_of_notMem hx]
  have hSup (x : E4) : (⨆ n, G n x) = ENNReal.ofReal (|v x| ^ p) := by
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hx : x ∈ region v n
      · simp [G, localMoment, indicator_of_mem hx]
      · simp [G, localMoment, indicator_of_notMem hx]
    · obtain ⟨n, hn⟩ := region_covers v x
      have hAt : G n x = ENNReal.ofReal (|v x| ^ p) := by
        simp [G, localMoment, indicator_of_mem hn]
      exact hAt ▸ le_iSup (fun n => G n x) n
  calc
    _ = ∫⁻ x : E4, (⨆ n, G n x) ∂μ := lintegral_congr (fun x => (hSup x).symm)
    _ = ⨆ n, ∫⁻ x : E4, G n x ∂μ := lintegral_iSup hMeas hMono
    _ ≤ _ := iSup_le (fun n => finite_local_moment p hp F A hA hDual n)

private theorem memLp_from_moment (p : ℝ) (hp : 0 < p) (F : L2Real)
    (hFin : (∫⁻ x : E4, ENNReal.ofReal (|F x| ^ p) ∂μ) < ⊤) :
    MemLp (fun x : E4 => F x) (ENNReal.ofReal p) μ := by
  have hMeas : AEStronglyMeasurable (fun x : E4 => |F x| ^ p) μ :=
    (abs_power_measurable (Lp.stronglyMeasurable F).measurable hp.le).aestronglyMeasurable
  have hInt : Integrable (fun x : E4 => |F x| ^ p) μ :=
    ⟨hMeas, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
      (fun x => Real.rpow_nonneg (abs_nonneg (F x)) p))).mpr hFin⟩
  apply (integrable_norm_rpow_iff (Lp.aestronglyMeasurable F)
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using hInt

run_cmd recordBoundary "ACTUAL_MONOTONE_GLOBAL_MOMENT_AND_MEMLP_END"

theorem original_real_l2_dual_test_controls_lp_moment :
    let μ : Measure E4 := volume;
      let H := Lp ℝ 2 μ;
      ∀ p : ℝ, 2 < p →
      let q : ℝ := p / (p - 1);
      ∀ (F : H) (A : ℝ), 0 ≤ A →
        (∀ h : H, MemLp (fun x : E4 => h x) (ENNReal.ofReal q) μ →
          |∫ x : E4, F x * h x ∂μ| ≤ A *
            (∫⁻ x : E4, ENNReal.ofReal (|h x| ^ q) ∂μ).toReal ^ (1 / q)) →
        MemLp (fun x : E4 => F x) (ENNReal.ofReal p) μ ∧
        (∫⁻ x : E4, ENNReal.ofReal (|F x| ^ p) ∂μ) ≤ ENNReal.ofReal (A ^ p) := by
  intro μ H p hp q F A hA hDual
  have hBound := whole_moment p hp F A hA hDual
  have hp0 : 0 < p := by linarith
  exact ⟨memLp_from_moment p hp0 F (hBound.trans_lt ENNReal.ofReal_lt_top), hBound⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateDualMomentTesting
