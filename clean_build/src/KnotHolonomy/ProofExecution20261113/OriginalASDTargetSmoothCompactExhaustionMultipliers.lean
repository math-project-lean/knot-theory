import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport

noncomputable section
open Set Filter Function MeasureTheory Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.SharedGeometry
open scoped _root_.Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTargetSmoothCompactExhaustionMultipliers

universe v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B989:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8f6abe2959e4_B989_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem l2_norm_eq_sqrt_integral {P F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] (μ : Measure P) (u : Lp F 2 μ) :
    ‖u‖ = Real.sqrt (∫ q, ‖u q‖ ^ 2 ∂μ) := by
  have hnonneg : 0 ≤ ∫ q, ‖u q‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) (Lp.memLp u)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [Real.sqrt_eq_rpow, one_div, ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _)]

private theorem tendsto_l2_cutoffs {P F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure P}
    (χ : ℕ → P → ℝ) (cut : ℕ → Lp F 2 μ →L[ℝ] Lp F 2 μ)
    (hBounds : ∀ n q, 0 ≤ χ n q ∧ χ n q ≤ 1)
    (hOne : ∀ q, ∀ᶠ n in atTop, χ n q = 1)
    (hRead : ∀ n u, (fun q => cut n u q) =ᵐ[μ] fun q => χ n q • u q)
    (u : Lp F 2 μ) : Tendsto (fun n => cut n u) atTop (𝓝 u) := by
  let d : ℕ → Lp F 2 μ := fun n => cut n u - u
  have hd : ∀ n, ∀ᵐ q ∂μ, d n q = (χ n q - 1) • u q := by
    intro n
    filter_upwards [Lp.coeFn_sub (cut n u) u, hRead n u] with q hsub hmul
    change (cut n u - u) q = _
    rw [hsub, Pi.sub_apply, hmul, sub_smul, one_smul]
  have hMeas : ∀ n, AEStronglyMeasurable (fun q => ‖d n q‖ ^ 2) μ := fun n =>
    ((Lp.aestronglyMeasurable (d n)).norm.aemeasurable.pow_const 2).aestronglyMeasurable
  have hInt : Integrable (fun q => ‖u q‖ ^ 2) μ :=
    (Lp.memLp u).integrable_norm_pow (by norm_num)
  have hBound : ∀ n, ∀ᵐ q ∂μ, ‖‖d n q‖ ^ 2‖ ≤ ‖u q‖ ^ 2 := by
    intro n
    filter_upwards [hd n] with q hq
    rw [Real.norm_of_nonneg (sq_nonneg _), hq, norm_smul, Real.norm_eq_abs]
    have hAbs : |χ n q - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hBounds n q).1], by linarith [(hBounds n q).2]⟩
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hAbs) 2
  have hLim : ∀ᵐ q ∂μ, Tendsto (fun n => ‖d n q‖ ^ 2) atTop (𝓝 ((fun _ : P => (0 : ℝ)) q)) := by
    filter_upwards [ae_all_iff.mpr hd] with q hq
    apply tendsto_const_nhds.congr'
    filter_upwards [hOne q] with n hn
    simp [hq n, hn]
  have hIntegral := tendsto_integral_of_dominated_convergence
    (fun q => ‖u q‖ ^ 2) hMeas hInt hBound hLim
  rw [integral_zero] at hIntegral
  have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hIntegral
  rw [Real.sqrt_zero] at hRoot
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hRoot.congr' (Eventually.of_forall fun n => (l2_norm_eq_sqrt_integral μ (d n)).symm)

run_cmd recordBoundary "L2_CONVERGENCE_DECL_DONE"

theorem the_original_physical_target_has_smooth_compact_exhaustion_multipliers :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let P := ASDGeometry.Complement G;
    letI : MeasurableSpace P := borel P;
    ∀ μ : Measure P,
      ∃ (C : CompactExhaustion P) (χ : ℕ → P → ℝ),
        (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ n) ∧
          tsupport (χ n) ⊆ C (n + 1) ∧
          (∀ q, 0 ≤ χ n q ∧ χ n q ≤ 1) ∧
          (∀ q ∈ C n, χ n q = 1)) ∧
        (∀ q : P, ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 q, χ n y = 1) ∧
        ∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F],
          ∃ cut : ℕ → Lp F 2 μ →L[ℝ] Lp F 2 μ,
            (∀ n, ‖cut n‖ ≤ 1) ∧
            (∀ n u, (fun q => cut n u q) =ᵐ[μ] fun q => χ n q • u q) ∧
            ∀ u : Lp F 2 μ, Tendsto (fun n => cut n u) atTop (𝓝 u) := by
  classical
  intro K d G P μ
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) P
  let C : CompactExhaustion P := CompactExhaustion.choice P
  have hCut : ∀ n : ℕ, ∃ f : P → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f ∧ range f ⊆ Icc 0 1 ∧
      support f = interior (C (n + 1)) ∧ (∀ q, q ∈ C n ↔ f q = 1) := fun n =>
    exists_contMDiff_support_eq_eq_one_iff (I := 𝓡 4) isOpen_interior
      (C.isCompact n).isClosed (C.subset_interior_succ n)
  choose χ hSmooth hRange hSupp hOne using hCut
  have hBounds : ∀ n q, 0 ≤ χ n q ∧ χ n q ≤ 1 := fun n q => hRange n ⟨q, rfl⟩
  have hGerm : ∀ q : P, ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 q, χ n y = 1 := by
    intro q
    obtain ⟨n₀, hq⟩ := C.exists_mem_nhds q
    filter_upwards [eventually_ge_atTop n₀] with n hn
    filter_upwards [hq] with y hy
    exact (hOne n y).mp (C.subset hn hy)
  refine ⟨C, χ, fun n => ⟨hSmooth n, ?_, hBounds n, fun q hq => (hOne n q).mp hq⟩, hGerm, ?_⟩
  · change closure (support (χ n)) ⊆ C (n + 1)
    rw [hSupp n]
    exact closure_minimal interior_subset (C.isCompact (n + 1)).isClosed
  · intro F _ _
    have hMultiplier : ∀ n, ∃ Q : Lp F 2 μ →L[ℝ] Lp F 2 μ,
        (∀ u, ‖Q u‖ ≤ 1 * ‖u‖) ∧
        ∀ u, (fun q => Q u q) =ᵐ[μ] fun q => χ n q • u q := by
      intro n
      refine OriginalASDLinearizationToNativeFredholm.actual_bounded_pointwise_linear_L2_multiplier
        μ (fun q (w : F) => χ n q • w) (fun q u v => smul_add (χ n q) u v)
        (fun q c u => smul_comm (χ n q) c u) ?_ 1 zero_le_one ?_
      · intro u
        exact (hSmooth n).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)
      · intro u
        exact Eventually.of_forall fun q => by
          rw [norm_smul, Real.norm_of_nonneg (hBounds n q).1]
          exact mul_le_mul_of_nonneg_right (hBounds n q).2 (norm_nonneg _)
    choose cut hNorm hRead using hMultiplier
    refine ⟨cut, fun n => ContinuousLinearMap.opNorm_le_bound _ zero_le_one (hNorm n), hRead, ?_⟩
    exact tendsto_l2_cutoffs χ cut hBounds
      (fun q => (hGerm q).mono fun n hq =>
        show q ∈ {y : P | χ n y = 1} from mem_of_mem_nhds hq) hRead

run_cmd recordBoundary "PHYSICAL_EXHAUSTION_DECL_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDTargetSmoothCompactExhaustionMultipliers
