import KnotHolonomy.ProofExecution20261113.OriginalEndCompactWeakTestsReachTheirActualGlobalPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalEndBoundedScalarSlicesEnterTheirActualClosedGraph

noncomputable section
open Set Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open SingularAnalysis SphereIntegration DiagonalCutoff ReferenceConnection
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalEndContinuousPrimitiveCutoffsKeepTheirActualGradientLimit

def ExpectedWholeB2436 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n →
    let P := Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let e := patchedConeFrame K (n : ℝ) 1
    let c := fun j : ℕ => nativeCutoff K (nativeCutoffWidth K j)
    let dc := fun (j : ℕ) (q : P) =>
      (WithLp.toLp 2 (fun i : Fin 3 =>
        mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (c j) q (e q i)) : E)
    (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (c j) ∧ HasCompactSupport (c j)) ∧
    ∀ (f : C(S3, ℝ)) (u : Lp E 2 μ),
      ∃ w : ℕ → Lp E 2 μ,
        (∀ j, ⇑(w j) =ᵐ[μ] fun q => c j q • u q + f q.val • dc j q) ∧
        Tendsto w atTop (𝓝 u)

open private coneGradient_continuous coneGradient_cutoff_sq from
  KnotHolonomy.ProofExecution20261113.OriginalEndCompactWeakTestsReachTheirActualGlobalPrimitive
open private cutoff_smooth inner_cutoff_radius_le cutoff_energy_integrable cutoff_smul_memLp
  cutoff_smul_toLp_tendsto toLp_tendsto_zero_of_energy from
  KnotHolonomy.ProofExecution20261113.OriginalEndBoundedScalarSlicesEnterTheirActualClosedGraph

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem the_original_end_continuous_primitive_cutoffs_keep_their_actual_gradient_limit :
    ExpectedWholeB2436 := by
  intro K n hn P E μ e c dc
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hc (j : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (c j) := cutoff_smooth K j
  refine ⟨fun j => ⟨hc j, nativeCutoff_hasCompactSupport K (nativeCutoffWidth_pos K j)
    (inner_cutoff_radius_le K j)⟩, ?_⟩
  intro f u
  let correction (j : ℕ) (q : P) : E := f q.val • dc j q
  let energy (j : ℕ) := nativeEnergy K (n : ℝ) 1 (nativeCutoffWidth K j)
  have hf : Continuous (fun q : P => f q.val) := f.continuous.comp continuous_subtype_val
  have hdc (j : ℕ) : Continuous (dc j) := coneGradient_continuous K hnReal.ne' (c j) (hc j)
  have hdcSq (j : ℕ) (q : P) : ‖dc j q‖ ^ 2 = energy j q :=
    coneGradient_cutoff_sq K hnReal.ne' (nativeCutoffWidth K j) q
  have hEnergyInt (j : ℕ) : Integrable (energy j) μ := cutoff_energy_integrable K hnReal j
  have hDcLp (j : ℕ) : MemLp (dc j) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hdc j).aestronglyMeasurable).mpr
    simpa only [hdcSq] using hEnergyInt j
  have hPoint (j : ℕ) (q : P) : ‖correction j q‖ ≤ ‖f‖ * ‖dc j q‖ := by
    change ‖f q.val • dc j q‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f q.val) (norm_nonneg _)
  have hCorrLp (j : ℕ) : MemLp (correction j) 2 μ :=
    (hDcLp j).of_le_mul (c := ‖f‖)
      (hf.aestronglyMeasurable.smul (hdc j).aestronglyMeasurable)
      (Eventually.of_forall (hPoint j))
  have hEnergyLimit : Tendsto (fun j => (∫ q, energy j q ∂μ) * ‖f‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, zero_mul, energy] using
      ((nativeEnergy_tendsto_zero K hnReal 1).comp (nativeCutoffWidth_tendsto K)).mul_const (‖f‖ ^ 2)
  have hCorrEnergy : Tendsto (fun j => ∫ q, ‖correction j q‖ ^ 2 ∂μ) atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) hEnergyLimit
    rw [← integral_mul_const]
    refine integral_mono ((memLp_two_iff_integrable_sq_norm (hCorrLp j).aestronglyMeasurable).mp
      (hCorrLp j)) ((hEnergyInt j).mul_const _) ?_
    intro q
    calc
      ‖correction j q‖ ^ 2 ≤ (‖f‖ * ‖dc j q‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 (hPoint j q)
      _ = energy j q * ‖f‖ ^ 2 := by rw [mul_pow, hdcSq, mul_comm]
  let scaled (j : ℕ) (q : P) : E := c j q • u q
  have hu : MemLp (⇑u) 2 μ := Lp.memLp u
  have hScaled (j : ℕ) : MemLp (scaled j) 2 μ := cutoff_smul_memLp K (n : ℝ) hu j
  let z (j : ℕ) := (hScaled j).toLp (scaled j)
  let r (j : ℕ) := (hCorrLp j).toLp (correction j)
  have hZ : Tendsto z atTop (𝓝 u) := by
    simpa only [z, Lp.toLp_coeFn] using cutoff_smul_toLp_tendsto K (n : ℝ) hu
  have hR : Tendsto r atTop (𝓝 (0 : Lp E 2 μ)) :=
    toLp_tendsto_zero_of_energy correction hCorrLp hCorrEnergy
  refine ⟨fun j => z j + r j, ?_, by simpa only [add_zero] using hZ.add hR⟩
  intro j
  filter_upwards [Lp.coeFn_add (z j) (r j), (hScaled j).coeFn_toLp, (hCorrLp j).coeFn_toLp]
    with q hAdd hZq hRq
  change (z j + r j) q = z j q + r j q at hAdd
  exact hAdd.trans (congrArg₂ (· + ·) hZq hRq)

end KnotHolonomy.ProofExecution20261113.OriginalEndContinuousPrimitiveCutoffsKeepTheirActualGradientLimit
