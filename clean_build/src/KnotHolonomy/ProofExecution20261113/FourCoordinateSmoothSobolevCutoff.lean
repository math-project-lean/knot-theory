import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Filter Set
open scoped ContDiff MeasureTheory Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothSobolevCutoff

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B314:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e3b61014ff00_B314_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B314" then
    IO.FS.withFile "B314_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev fixedBump : ContDiffBump (0 : E4) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private abbrev radius (n : ℕ) : ℝ := (n : ℝ) + 1

private abbrev scale (n : ℕ) : ℝ := (radius n)⁻¹

private abbrev cut (n : ℕ) (x : E4) : ℝ := fixedBump (scale n • x)

private abbrev cutProduct (g : E4 → ℝ) (n : ℕ) (x : E4) : ℝ := cut n x * g x

private abbrev D (f : E4 → ℝ) (i : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (basis i)

private theorem radius_positive (n : ℕ) : 0 < radius n := by
  change 0 < (n : ℝ) + 1
  positivity

private theorem scale_positive (n : ℕ) : 0 < scale n :=
  inv_pos.mpr (radius_positive n)

private theorem scale_le_one (n : ℕ) : scale n ≤ 1 := by
  have h : 1 ≤ radius n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  exact inv_le_one_of_one_le₀ h

private theorem directional_smooth {g : E4 → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 4) :
    ContDiff ℝ ∞ (D g i) := by
  have hDeriv : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact hDeriv.clm_apply contDiff_const

private theorem cut_smooth (n : ℕ) : ContDiff ℝ ∞ (cut n) :=
  fixedBump.contDiff.comp (contDiff_id.const_smul (scale n))

private theorem cutProduct_smooth {g : E4 → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ (cutProduct g n) :=
  (cut_smooth n).mul hg

private theorem cutProduct_compact (g : E4 → ℝ) (n : ℕ) :
    HasCompactSupport (cutProduct g n) := by
  have hCut : HasCompactSupport (cut n) :=
    fixedBump.hasCompactSupport.comp_smul (scale_positive n).ne'
  exact hCut.mul_right

private theorem cutProduct_eventually_eq (g : E4 → ℝ) (x : E4) :
    ∀ᶠ n : ℕ in atTop, cutProduct g n =ᶠ[𝓝 x] g := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hCast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hNorm : ‖x‖ < radius n := by
    change ‖x‖ < (n : ℝ) + 1
    linarith
  have hScaled : ‖scale n • x‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scale_positive n)]
    change (radius n)⁻¹ * ‖x‖ < 1
    rw [inv_mul_eq_div]
    exact (div_lt_iff₀ (radius_positive n)).mpr (by simpa only [one_mul] using hNorm)
  have hMem : scale n • x ∈ Metric.ball (0 : E4) fixedBump.rIn := by
    simpa only [fixedBump, Metric.mem_ball, dist_zero_right] using hScaled
  have hMap : Continuous (fun y : E4 => scale n • y) := continuous_id.const_smul (scale n)
  have hTendsto : Tendsto (fun y : E4 => scale n • y) (𝓝 x) (𝓝 (scale n • x)) :=
    hMap.continuousAt.tendsto
  have hNear := hTendsto.eventually
    (fixedBump.eventuallyEq_one_of_mem_ball hMem)
  filter_upwards [hNear] with y hy
  have hValue : cut n y = 1 := hy
  show cut n y * g y = g y
  rw [hValue, one_mul]

run_cmd recordBoundary "FIXED_DILATED_CUTOFF_AND_EVENTUAL_LOCAL_EQUALITY_END"

private theorem cut_directional (n : ℕ) (i : Fin 4) (x : E4) :
    D (cut n) i x = scale n * D fixedBump i (scale n • x) := by
  have hMap : HasFDerivAt (fun y : E4 => scale n • y)
      (scale n • ContinuousLinearMap.id ℝ E4) x :=
    (hasFDerivAt_id x).const_smul (scale n)
  have hSmooth : ContDiff ℝ ∞ (fixedBump : E4 → ℝ) := fixedBump.contDiff
  have hCut := ((hSmooth.differentiable (by simp) (scale n • x)).hasFDerivAt).comp x hMap
  change HasFDerivAt (cut n) _ x at hCut
  change fderiv ℝ (cut n) x (basis i) = _
  rw [hCut.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, D]

private theorem cutoff_directional_bounded (i : Fin 4) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (x : E4), |D (cut n) i x| ≤ M := by
  have hb : HasCompactSupport (D fixedBump i) :=
    HasCompactSupport.fderiv_apply ℝ fixedBump.hasCompactSupport (basis i)
  obtain ⟨M, hM⟩ := hb.exists_bound_of_continuous
    (directional_smooth fixedBump.contDiff i).continuous
  have hNonneg : 0 ≤ M := (norm_nonneg _).trans (hM (0 : E4))
  refine ⟨M, hNonneg, fun n x => ?_⟩
  rw [cut_directional, abs_mul, abs_of_pos (scale_positive n)]
  have hHere : |D fixedBump i (scale n • x)| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM (scale n • x)
  exact (mul_le_of_le_one_left (abs_nonneg _) (scale_le_one n)).trans hHere

private theorem cutoff_factor_bound (n : ℕ) (x : E4) : |cut n x - 1| ≤ 1 := by
  have hLo : 0 ≤ cut n x := fixedBump.nonneg
  have hHi : cut n x ≤ 1 := fixedBump.le_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem cutProduct_directional_error {g : E4 → ℝ} (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (i : Fin 4) (x : E4) :
    D (cutProduct g n) i x - D g i x =
      (cut n x - 1) * D g i x + D (cut n) i x * g x := by
  change fderiv ℝ (fun y => cut n y * g y) x (basis i) - D g i x = _
  rw [fderiv_fun_mul ((cut_smooth n).differentiable (by simp) x)
    (hg.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, smul_eq_mul, D]
  ring

private theorem square_mul_le {a b : ℝ} (ha : |a| ≤ 1) : (a * b) ^ 2 ≤ b ^ 2 := by
  have hSq : a ^ 2 ≤ 1 := by
    have h : |a| ≤ |(1 : ℝ)| := by simpa only [abs_one] using ha
    simpa only [one_pow] using sq_le_sq.mpr h
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) hSq

private theorem cutProduct_error_bound (g : E4 → ℝ) (n : ℕ) (x : E4) :
    ‖(cutProduct g n x - g x) ^ 2‖ ≤ (g x) ^ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hFactor : cutProduct g n x - g x = (cut n x - 1) * g x := by
    change cut n x * g x - g x = _
    ring
  rw [hFactor]
  exact square_mul_le (cutoff_factor_bound n x)

private theorem cutoff_jet_error_bound {g : E4 → ℝ} (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ (n : ℕ) (x : E4), |D (cut n) i x| ≤ M) (n : ℕ) (x : E4) :
    ‖(D (cutProduct g n) i x - D g i x) ^ 2‖ ≤
      2 * (D g i x) ^ 2 + (2 * M ^ 2) * (g x) ^ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), cutProduct_directional_error hg]
  let a : ℝ := (cut n x - 1) * D g i x
  let b : ℝ := D (cut n) i x * g x
  have ha : a ^ 2 ≤ (D g i x) ^ 2 := square_mul_le (cutoff_factor_bound n x)
  have hSquare : (D (cut n) i x) ^ 2 ≤ M ^ 2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg hM] using hBound n x)
  have hb : b ^ 2 ≤ M ^ 2 * (g x) ^ 2 := by
    change (D (cut n) i x * g x) ^ 2 ≤ _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hSquare (sq_nonneg _)
  change (a + b) ^ 2 ≤ _
  calc
    (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    _ ≤ _ := by linarith

run_cmd recordBoundary "EXACT_DERIVATIVE_ERRORS_AND_UNIFORM_SQUARE_DOMINATORS_END"

private theorem integral_tendsto_zero_of_dominated (F : ℕ → E4 → ℝ) (bound : E4 → ℝ)
    (hf : ∀ n, Continuous (F n)) (hBound : ∀ n x, ‖F n x‖ ≤ bound x)
    (hInt : Integrable bound volume) (hZero : ∀ x, ∀ᶠ n in atTop, F n x = 0) :
    Tendsto (fun n => ∫ x : E4, F n x) atTop (𝓝 0) := by
  have hLim : ∀ᵐ x : E4 ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    refine Eventually.of_forall fun x => ?_
    have hConst : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have heq : (fun n : ℕ => F n x) =ᶠ[atTop] (fun _ : ℕ => (0 : ℝ)) := hZero x
    exact hConst.congr' heq.symm
  have hConvergence := tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ : E4 => (0 : ℝ)) bound
    (Eventually.of_forall fun n => (hf n).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall (hBound n)) hInt hLim
  simpa only [integral_zero] using hConvergence

private theorem cutProduct_value_limit {g : E4 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hL2 : MemLp g 2 volume) :
    Tendsto (fun n : ℕ => ∫ x : E4, (cutProduct g n x - g x) ^ 2) atTop (𝓝 0) := by
  have hSqu : Integrable (fun x : E4 => (g x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hg.continuous.aestronglyMeasurable).mp hL2
  refine integral_tendsto_zero_of_dominated _ (fun x => (g x) ^ 2) ?_
    (cutProduct_error_bound g) hSqu ?_
  · intro n
    exact ((cutProduct_smooth hg n).continuous.sub hg.continuous).pow 2
  · intro x
    filter_upwards [cutProduct_eventually_eq g x] with n hn
    rw [hn.self_of_nhds, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem cutProduct_jet_limit {g : E4 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hL2 : MemLp g 2 volume) (i : Fin 4) (hDL2 : MemLp (D g i) 2 volume) :
    Tendsto (fun n : ℕ => ∫ x : E4, (D (cutProduct g n) i x - D g i x) ^ 2) atTop (𝓝 0) := by
  obtain ⟨M, hM, hBound⟩ := cutoff_directional_bounded i
  have hD : Continuous (D g i) := (directional_smooth hg i).continuous
  have hSqu : Integrable (fun x : E4 => (g x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hg.continuous.aestronglyMeasurable).mp hL2
  have hDSqu : Integrable (fun x : E4 => (D g i x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp hDL2
  have hInt : Integrable (fun x : E4 => 2 * (D g i x) ^ 2 + (2 * M ^ 2) * (g x) ^ 2) volume :=
    (hDSqu.const_mul 2).add (hSqu.const_mul (2 * M ^ 2))
  refine integral_tendsto_zero_of_dominated _ _ ?_
    (cutoff_jet_error_bound hg i hM hBound) hInt ?_
  · intro n
    exact ((directional_smooth (cutProduct_smooth hg n) i).continuous.sub hD).pow 2
  · intro x
    filter_upwards [cutProduct_eventually_eq g x] with n hn
    have hDeriv : D (cutProduct g n) i x = D g i x := by
      change fderiv ℝ (cutProduct g n) x (basis i) = fderiv ℝ g x (basis i)
      rw [hn.fderiv_eq]
    rw [hDeriv, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]

run_cmd recordBoundary "VALUE_AND_FOUR_FIRST_JET_SQUARE_INTEGRAL_LIMITS_END"

theorem original_smooth_l2_first_jet_cutoff_approximation :
    ∀ g : E4 → ℝ, ContDiff ℝ ∞ g → MemLp g 2 volume →
      let D := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (basis i);
      (∀ i : Fin 4, MemLp (D g i) 2 volume) →
      let χ : ContDiffBump (0 : E4) := ⟨1, 2, by norm_num, by norm_num⟩;
      let gN := fun (n : ℕ) (x : E4) => χ (((n : ℝ) + 1)⁻¹ • x) * g x;
      (∀ n : ℕ, ContDiff ℝ ∞ (gN n) ∧ HasCompactSupport (gN n)) ∧
      Tendsto (fun n : ℕ => ∫ x : E4, (gN n x - g x) ^ 2) atTop (𝓝 0) ∧
      ∀ i : Fin 4,
        Tendsto (fun n : ℕ => ∫ x : E4, (D (gN n) i x - D g i x) ^ 2) atTop (𝓝 0) := by
  intro g hg hL2 D hDL2 χ gN
  refine ⟨fun n => ⟨cutProduct_smooth hg n, cutProduct_compact g n⟩,
    cutProduct_value_limit hg hL2, fun i => cutProduct_jet_limit hg hL2 i (hDL2 i)⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothSobolevCutoff
