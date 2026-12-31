import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianKernelBounds
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianL2Operator
import KnotHolonomy.ProofExecution20261113.FourCoordinateSupportedL2Approximation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.MetricSpace.Thickening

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

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonCompactL2OffSupport

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B324:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f43b7a1ca403_B324_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B324" then
    IO.FS.withFile "B324_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev μ : Measure E4 := volume

private abbrev L2Real := Lp ℝ 2 μ

private abbrev kernel (i j : Fin 4) (x : E4) : ℝ :=
  (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
    (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3)

private abbrev ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem ε_pos (n : ℕ) : 0 < ε n := by
  unfold ε
  positivity

private theorem ε_tendsto : Tendsto ε atTop (𝓝 0) := by
  have hInv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hCast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hShift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one] using hCast
  exact hInv.comp hShift

private theorem choose_approximation (S : Set E4) (hS : IsCompact S) (f : L2Real)
    (hf : ((fun x : E4 => f x) =ᵐ[μ.restrict Sᶜ] (0 : E4 → ℝ))) :
    ∃ g : ℕ → E4 → ℝ, ∃ hLp : ∀ n, MemLp (g n) 2 μ,
      ∀ n : ℕ, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n) ∧
        tsupport (g n) ⊆ Metric.thickening (ε n) S ∧
        ‖(hLp n).toLp (g n) - f‖ < ε n ∧
        Integrable (fun x : E4 => |g n x - f x|) μ ∧
        (∫ x : E4, |g n x - f x| ∂μ) < ε n := by
  have hApprox (n : ℕ) :
      ∃ g : E4 → ℝ, ∃ hLp : MemLp g 2 μ,
        ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Metric.thickening (ε n) S ∧
        ‖hLp.toLp g - f‖ < ε n ∧ Integrable (fun x : E4 => |g x - f x|) μ ∧
        (∫ x : E4, |g x - f x| ∂μ) < ε n := by
    obtain ⟨J, _, _, hJ, hDensity⟩ :=
      KnotHolonomy.ProofExecution20261113.FourCoordinateSupportedL2Approximation.original_compact_support_local_smooth_l2_l1_density
        S (Metric.thickening (ε n) S) hS Metric.isOpen_thickening
        (Metric.self_subset_thickening (ε_pos n) S)
    obtain ⟨g, hgSmooth, hgCompact, hgSupport, hgLp, hgL2, hgL1, hgError⟩ :=
      hDensity f hf (ε n) (ε_pos n)
    exact ⟨g, hgLp, hgSmooth, hgCompact, hgSupport.trans hJ, hgL2, hgL1, hgError⟩
  choose g hg hData using hApprox
  exact ⟨g, hg, hData⟩

private theorem approximation_input_integrable (f : L2Real) (g : E4 → ℝ)
    (hg : Continuous g) (hgC : HasCompactSupport g)
    (hErr : Integrable (fun z : E4 => |g z - f z|) μ) : Integrable (fun z : E4 => f z) μ := by
  have hG : Integrable g μ := hg.integrable_of_hasCompactSupport hgC
  have hMeas : AEStronglyMeasurable (fun z : E4 => g z - f z) μ :=
    hg.aestronglyMeasurable.sub (Lp.aestronglyMeasurable f)
  have hDiff : Integrable (fun z : E4 => g z - f z) μ :=
    (integrable_norm_iff hMeas).mp (by simpa only [Real.norm_eq_abs] using hErr)
  exact (hG.sub hDiff).congr (Eventually.of_forall fun z => by
    change g z - (g z - f z) = f z
    ring)

run_cmd recordBoundary "ACTUAL_SUPPORTED_SMOOTH_L1_AND_L2_APPROXIMATION_END"

private theorem closed_separation (S : Set E4) (hS : IsClosed S) (x : E4) (hx : x ∉ S) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ S, d ≤ ‖x - z‖ := by
  obtain ⟨d, hd, hBall⟩ := Metric.isOpen_iff.mp hS.isOpen_compl x hx
  refine ⟨d, hd, fun z hz => ?_⟩
  have hDist : d ≤ dist z x := le_of_not_gt (fun h => hBall h hz)
  simpa only [dist_comm z x, dist_eq_norm] using hDist

private theorem thickening_separation {d δ : ℝ} {S : Set E4} {x z : E4}
    (hSep : ∀ w ∈ S, d ≤ ‖x - w‖) (hδ : δ ≤ d / 2)
    (hz : z ∈ Metric.thickening δ S) : d / 2 ≤ ‖x - z‖ := by
  obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.mp hz
  have hClose : ‖z - w‖ < δ := by simpa only [dist_eq_norm] using hzw
  have hTriangle : ‖x - w‖ ≤ ‖x - z‖ + ‖z - w‖ := by
    rw [show x - w = (x - z) + (z - w) by abel]
    exact norm_add_le _ _
  linarith [hSep w hw]

private abbrev kernelMajorant (r : ℝ) : ℝ := (5 / (2 * Real.pi ^ 2)) / r ^ 4

private theorem kernelMajorant_nonneg (r : ℝ) : 0 ≤ kernelMajorant r := by
  unfold kernelMajorant
  positivity

private theorem kernel_measurable (i j : Fin 4) : Measurable (kernel i j) := by
  have hCoord (k : Fin 4) : Measurable (fun x : E4 => x k) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) k).continuous.measurable
  have hNormSq : Measurable (fun x : E4 => ‖x‖ ^ 2) := measurable_norm.pow_const 2
  have hDen (p : ℕ) : Measurable (fun x : E4 => 2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ p) :=
    measurable_const.mul (hNormSq.pow_const p)
  have hNum : Measurable (fun x : E4 => (4 : ℝ) * x i * x j) :=
    (measurable_const.mul (hCoord i)).mul (hCoord j)
  exact (measurable_const.div (hDen 2)).sub (hNum.div (hDen 3))

private theorem kernel_mul_bound (i j : Fin 4) (x z : E4) (v : ℝ) {r : ℝ}
    (hr : 0 < r) (hSep : v ≠ 0 → r ≤ ‖x - z‖) :
    |kernel i j (x - z) * v| ≤ kernelMajorant r * |v| := by
  by_cases hZero : v = 0
  · simp only [hZero, mul_zero, abs_zero, le_refl]
  have hNorm := hSep hZero
  have hNz : x - z ≠ 0 := norm_pos_iff.mp (hr.trans_le hNorm)
  have hParent :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianKernelBounds.newton_hessian_kernel_size_and_derivative_bounds i j
  have hActual : |kernel i j (x - z)| ≤ (5 / (2 * Real.pi ^ 2)) / ‖x - z‖ ^ 4 :=
    (hParent.2 (x - z) hNz).1
  have hPow : r ^ 4 ≤ ‖x - z‖ ^ 4 := pow_le_pow_left₀ hr.le hNorm 4
  have hBound : (5 / (2 * Real.pi ^ 2)) / ‖x - z‖ ^ 4 ≤ kernelMajorant r :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hPow
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hActual.trans hBound) (abs_nonneg _)

private theorem kernel_mul_integrable (i j : Fin 4) (x : E4) {g : E4 → ℝ}
    (hg : Integrable g μ) {r : ℝ} (hr : 0 < r)
    (hSep : ∀ᵐ z ∂μ, g z ≠ 0 → r ≤ ‖x - z‖) :
    Integrable (fun z : E4 => kernel i j (x - z) * g z) μ := by
  have hShift : Measurable (fun z : E4 => x - z) :=
    (continuous_const.sub continuous_id).measurable
  have hMeas : AEStronglyMeasurable (fun z : E4 => kernel i j (x - z) * g z) μ :=
    ((kernel_measurable i j).comp hShift).aestronglyMeasurable.mul hg.aestronglyMeasurable
  refine (hg.abs.const_mul (kernelMajorant r)).mono' hMeas ?_
  exact hSep.mono (fun z hz => by
    simpa only [Real.norm_eq_abs] using kernel_mul_bound i j x z (g z) hr hz)

private abbrev kernelIntegral (i j : Fin 4) (g : E4 → ℝ) (x : E4) : ℝ :=
  ∫ z : E4, kernel i j (x - z) * g z ∂μ

private theorem local_kernel_limits (i j : Fin 4) (S : Set E4) (hS : IsClosed S)
    (f : E4 → ℝ) (hf : Integrable f μ) (hfSupport : ∀ᵐ z ∂μ, z ∉ S → f z = 0)
    (g : ℕ → E4 → ℝ) (hgInt : ∀ n, Integrable (g n) μ)
    (hgSupport : ∀ n, tsupport (g n) ⊆ Metric.thickening (ε n) S)
    (hErrorInt : ∀ n, Integrable (fun z : E4 => |g n z - f z|) μ)
    (hError : ∀ n, (∫ z : E4, |g n z - f z| ∂μ) < ε n)
    (x : E4) (hx : x ∉ S) :
    Integrable (fun z : E4 => kernel i j (x - z) * f z) μ ∧
    Tendsto (fun n => kernelIntegral i j (g n) x) atTop (𝓝 (kernelIntegral i j f x)) ∧
    ∀ᶠ n in atTop, x ∉ tsupport (g n) := by
  obtain ⟨d, hd, hSep⟩ := closed_separation S hS x hx
  have hSmall : ∀ᶠ n in atTop, ε n < d / 2 :=
    ε_tendsto.eventually (Iio_mem_nhds (half_pos hd))
  have hSepF : ∀ᵐ z ∂μ, f z ≠ 0 → d / 2 ≤ ‖x - z‖ := by
    filter_upwards [hfSupport] with z hz
    intro hfz
    have hzS : z ∈ S := by
      by_contra hNot
      exact hfz (hz hNot)
    exact (half_le_self hd.le).trans (hSep z hzS)
  have hSepG (n : ℕ) (hn : ε n < d / 2) {z : E4} (hz : z ∈ tsupport (g n)) :
      d / 2 ≤ ‖x - z‖ :=
    thickening_separation hSep hn.le (hgSupport n hz)
  have hOut : ∀ᶠ n in atTop, x ∉ tsupport (g n) := by
    filter_upwards [hSmall] with n hn
    intro hxInside
    have hLower := hSepG n hn hxInside
    rw [sub_self, norm_zero] at hLower
    exact (half_pos hd).not_ge hLower
  have hF := kernel_mul_integrable i j x hf (half_pos hd) hSepF
  refine ⟨hF, ?_, hOut⟩
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hMulLimit : Tendsto (fun n => kernelMajorant (d / 2) * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ε_tendsto.const_mul (kernelMajorant (d / 2))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hMulLimit
  filter_upwards [hSmall] with n hn
  have hSepGn : ∀ᵐ z ∂μ, g n z ≠ 0 → d / 2 ≤ ‖x - z‖ := by
    refine Eventually.of_forall fun z hNz => hSepG n hn ?_
    by_contra hNot
    exact hNz (image_eq_zero_of_notMem_tsupport hNot)
  have hG := kernel_mul_integrable i j x (hgInt n) (half_pos hd) hSepGn
  have hSplit (z : E4) :
      kernel i j (x - z) * g n z - kernel i j (x - z) * f z =
        kernel i j (x - z) * (g n z - f z) := (mul_sub _ _ _).symm
  have hAE : ∀ᵐ z ∂μ, |kernel i j (x - z) * (g n z - f z)| ≤
      kernelMajorant (d / 2) * |g n z - f z| := by
    filter_upwards [hSepF, hSepGn] with z hFz hGz
    apply kernel_mul_bound i j x z (g n z - f z) (half_pos hd)
    intro hDiff
    by_cases hGZero : g n z = 0
    · have hFNonzero : f z ≠ 0 := by
        intro hFZero
        exact hDiff (by rw [hGZero, hFZero, sub_self])
      exact hFz hFNonzero
    · exact hGz hGZero
  have hProdDiff : Integrable (fun z : E4 => kernel i j (x - z) * (g n z - f z)) μ :=
    (hG.sub hF).congr (Eventually.of_forall hSplit)
  change ‖kernelIntegral i j (g n) x - kernelIntegral i j f x‖ ≤ _
  rw [Real.norm_eq_abs]
  calc
    _ = |∫ z : E4, kernel i j (x - z) * (g n z - f z) ∂μ| := by
      unfold kernelIntegral
      rw [← integral_sub hG hF]
      exact congrArg abs (integral_congr_ae (Eventually.of_forall hSplit))
    _ ≤ ∫ z : E4, |kernel i j (x - z) * (g n z - f z)| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z : E4, kernelMajorant (d / 2) * |g n z - f z| ∂μ :=
      integral_mono_ae hProdDiff.abs ((hErrorInt n).const_mul (kernelMajorant (d / 2))) hAE
    _ = kernelMajorant (d / 2) * (∫ z : E4, |g n z - f z| ∂μ) := by rw [integral_const_mul]
    _ ≤ kernelMajorant (d / 2) * ε n :=
      mul_le_mul_of_nonneg_left (hError n).le (kernelMajorant_nonneg (d / 2))

run_cmd recordBoundary "ACTUAL_KERNEL_INTEGRABILITY_AND_POINTWISE_APPROXIMATION_LIMITS_END"

private theorem extend_off_support (i j : Fin 4) (T : L2Real →L[ℝ] L2Real)
    (hCore : ∀ g : E4 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∀ hg : MemLp g 2 μ,
        ((fun x : E4 => (T (hg.toLp g)) x) =ᵐ[μ.restrict (tsupport g)ᶜ] kernelIntegral i j g)) :
    ∀ S : Set E4, IsCompact S → ∀ f : L2Real,
      ((fun x : E4 => f x) =ᵐ[μ.restrict Sᶜ] (0 : E4 → ℝ)) →
      (∀ x : E4, x ∉ S → Integrable (fun z : E4 => kernel i j (x - z) * f z) μ) ∧
      ((fun x : E4 => (T f) x) =ᵐ[μ.restrict Sᶜ] kernelIntegral i j f) := by
  intro S hS f hfSupport
  obtain ⟨g, hg, hData⟩ := choose_approximation S hS f hfSupport
  have hgSmooth (n : ℕ) := (hData n).1
  have hgCompact (n : ℕ) := (hData n).2.1
  have hgSupport (n : ℕ) := (hData n).2.2.1
  have hLpBound (n : ℕ) := (hData n).2.2.2.1
  have hErrorInt (n : ℕ) := (hData n).2.2.2.2.1
  have hError (n : ℕ) := (hData n).2.2.2.2.2
  have hfInt : Integrable (fun z : E4 => f z) μ :=
    approximation_input_integrable f (g 0) (hgSmooth 0).continuous (hgCompact 0) (hErrorInt 0)
  have hSupport : ∀ᵐ z ∂μ, z ∉ S → f z = 0 :=
    (ae_restrict_iff' hS.isClosed.measurableSet.compl).mp hfSupport
  have hgInt (n : ℕ) : Integrable (g n) μ :=
    (hgSmooth n).continuous.integrable_of_hasCompactSupport (hgCompact n)
  have hLimits (x : E4) (hx : x ∉ S) :=
    local_kernel_limits i j S hS.isClosed (fun z : E4 => f z) hfInt hSupport
      g hgInt hgSupport hErrorInt hError x hx
  refine ⟨fun x hx => (hLimits x hx).1, ?_⟩
  have hLpTendsto : Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 f) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hLpBound n).le) ε_tendsto
  have hOpTendsto : Tendsto (fun n => T ((hg n).toLp (g n))) atTop (𝓝 (T f)) :=
    T.continuous.continuousAt.tendsto.comp hLpTendsto
  have hInMeasure : TendstoInMeasure μ (fun n x => (T ((hg n).toLp (g n))) x) atTop
      (fun x => (T f) x) :=
    tendstoInMeasure_of_tendsto_Lp hOpTendsto
  obtain ⟨ns, hns, hAE⟩ := hInMeasure.exists_seq_tendsto_ae
  have hCoreAE : ∀ᵐ x ∂μ, ∀ n : ℕ, x ∉ tsupport (g n) →
      (T ((hg n).toLp (g n))) x = kernelIntegral i j (g n) x := by
    refine ae_all_iff.2 fun n => ?_
    exact (ae_restrict_iff' (isClosed_tsupport (g n)).measurableSet.compl).mp
      (hCore (g n) (hgSmooth n) (hgCompact n) (hg n))
  filter_upwards [ae_restrict_of_ae hAE, ae_restrict_of_ae hCoreAE,
    ae_restrict_mem (μ := μ) hS.isClosed.measurableSet.compl] with x hxSub hxCore hxOut
  obtain ⟨_, hIntegral, hOut⟩ := hLimits x hxOut
  have hEventually : (fun n => (T ((hg (ns n)).toLp (g (ns n)))) x) =ᶠ[atTop]
      (fun n => kernelIntegral i j (g (ns n)) x) := by
    filter_upwards [hns.tendsto_atTop.eventually hOut] with n hn
    exact hxCore (ns n) hn
  have hLimit : Tendsto (fun n => kernelIntegral i j (g (ns n)) x) atTop
      (𝓝 (kernelIntegral i j f x)) :=
    hIntegral.comp hns.tendsto_atTop
  exact tendsto_nhds_unique hxSub (hLimit.congr' hEventually.symm)

run_cmd recordBoundary "ACTUAL_L2_OPERATOR_AE_OFF_SUPPORT_EXTENSION_END"

theorem original_newton_l2_operator_compact_off_support_kernel :
    let μ : Measure E4 := volume;
      let H := Lp ℝ 2 μ;
      let K := fun (i j : Fin 4) (x : E4) =>
        (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
          (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3);
      ∀ i j : Fin 4, ∃ T : H →L[ℝ] H, ‖T‖ ≤ 1 ∧
        (∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ hf : MemLp f 2 μ,
          let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
          let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
          let u := fun x : E4 => ∫ y : E4, Φ y * f (x - y) ∂μ;
          (fun x : E4 => (T (hf.toLp f)) x) =ᵐ[μ] D (D u i) j) ∧
        ∀ (S : Set E4), IsCompact S → ∀ f : H,
          ((fun x : E4 => f x) =ᵐ[μ.restrict Sᶜ] (0 : E4 → ℝ)) →
          (∀ x : E4, x ∉ S → Integrable (fun z : E4 => K i j (x - z) * f z) μ) ∧
          ((fun x : E4 => (T f) x) =ᵐ[μ.restrict Sᶜ]
            fun x : E4 => ∫ z : E4, K i j (x - z) * f z ∂μ) := by
  intro μ H K i j
  obtain ⟨T, hNorm, hCore⟩ :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonHessianL2Operator.original_newton_hessian_component_l2_operator
      i j
  refine ⟨T, hNorm, fun f hs hc hf => (hCore f hs hc hf).1, ?_⟩
  exact extend_off_support i j T (fun g hs hc hg => (hCore g hs hc hg).2)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonCompactL2OffSupport
