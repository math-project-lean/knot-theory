import KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows
import KnotHolonomy.ProofExecution20261113.OriginalEndScalarCurlHasItsActualSymmetricGreenPairing
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffWeightedLimit

noncomputable section

open Set Filter Function Topology Manifold Matrix Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace BigOperators Matrix Classical
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CovariantSobolev
open SingularAnalysis.DiagonalCutoff ReferenceConnection

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEndBoundedScalarCurlHasItsActualAxisGreenPairing

def ExpectedWholeB2381 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let e := patchedConeFrame K (n : ℝ) 1
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let F := ∀ q : P, TangentSpace (𝓡 3) q →L[ℝ] ℝ
    let T := fun (a : F) (q : P) => ContinuousMultilinearMap.ofSubsingleton ℝ
      (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
    let read0 := fun (a : F) (q : P) => (WithLp.toLp 2 (fun i => a q (e q i)) : E)
    let J := fun (a : F) (q : P) (i j : Fin 3) =>
      jetAt ℝ g D (T a) 1 q ![e q i,e q j]
    let rot := fun (a : F) (q : P) =>
      (WithLp.toLp 2 (![J a q 1 2 - J a q 2 1, J a q 2 0 - J a q 0 2,
        J a q 0 1 - J a q 1 0] : Fin 3 → ℝ) : E)
    ∀ a b : F, SmoothTensor ℝ (T a) → SmoothTensor ℝ (T b) →
      MemLp (read0 a) 2 μ → MemLp (read0 b) 2 μ →
      MemLp (rot a) 2 μ → MemLp (rot b) 2 μ →
      ∀ A : ℝ, 0 ≤ A → (∀ q, ‖read0 a q‖ ≤ A) →
        Integrable (fun q => ⟪read0 a q, rot b q⟫_ℝ) μ ∧
        Integrable (fun q => ⟪read0 b q, rot a q⟫_ℝ) μ ∧
        (∫ q, ⟪read0 a q, rot b q⟫_ℝ ∂μ) = (∫ q, ⟪read0 b q, rot a q⟫_ℝ ∂μ)

open OriginalEndScalarCutoffHasItsActualSpatialGraphRows
  (the_same_original_end_scalar_cutoff_has_its_actual_spatial_graph_rows)
open OriginalEndScalarCurlHasItsActualSymmetricGreenPairing
  (the_original_end_scalar_curl_has_its_actual_symmetric_green_pairing)
open private rowsCLM rowsCLM_eq rows_norm_le outer outer_norm_le continuous_outer
  differential_read_continuous from
  KnotHolonomy.ProofExecution20261113.OriginalEndScalarCutoffHasItsActualSpatialGraphRows

private abbrev P3 (K : Representative) := KnotHolonomy.Family.KnotComplement.Complement K
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev W3 := WithLp 2 (E3 × ℝ)

private def physicalDifferential (K : Representative) (n : ℕ) (f : P3 K → ℝ) (q : P3 K) : E3 :=
  WithLp.toLp 2 (fun i => mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q (patchedConeFrame K (n : ℝ) 1 q i))

private theorem cutoff_energy_eq (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (L : ℝ) (q : P3 K) :
    ‖physicalDifferential K n (nativeCutoff K L) q‖ ^ 2 = nativeEnergy K (n : ℝ) 1 L q := by
  rw [EuclideanSpace.real_norm_sq_eq, nativeEnergy, patchedConeCometric_eq_frame_sum K hn]
  simp only [pow_two, physicalDifferential, WithLp.ofLp_toLp]
  rfl

private theorem nativeCutoff_compact (K : Representative) (k : ℕ) :
    HasCompactSupport (nativeCutoff K (nativeCutoffWidth K k)) := by
  apply nativeCutoff_hasCompactSupport K (nativeCutoffWidth_pos K k)
  calc
    Real.exp (-2 * nativeCutoffWidth K k) ≤ Real.exp (-nativeCutoffWidth K k) :=
      Real.exp_le_exp.mpr (by linarith [nativeCutoffWidth_pos K k])
    _ ≤ innerRadius K := (nativeCutoffWidth_small K k).le
    _ ≤ outerRadius K := (innerRadius_lt_outerRadius K).le
    _ ≤ tubeRadius K := (outerRadius_lt_tubeRadius K).le

private def wedgeRead (z v : E3) : E3 := (WithLp.ofLp (rowsCLM (outer z v))).1

private theorem wedge_norm_le (z v : E3) : ‖wedgeRead z v‖ ≤ 2 * ‖z‖ * ‖v‖ := by
  calc
    _ ≤ ‖rowsCLM (outer z v)‖ := WithLp.norm_fst_le E3 (rowsCLM (outer z v))
    _ ≤ 2 * ‖outer z v‖ := rows_norm_le _
    _ ≤ 2 * (‖z‖ * ‖v‖) := mul_le_mul_of_nonneg_left (outer_norm_le z v) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

private theorem wedge_continuous : Continuous (fun z : E3 × E3 => wedgeRead z.1 z.2) :=
  (WithLp.continuous_fst 2 E3 ℝ).comp (rowsCLM.continuous.comp continuous_outer)

private theorem wedge_aestronglyMeasurable {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (f g : P → E3)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun q => wedgeRead (f q) (g q)) μ := by
  exact Continuous.comp_aestronglyMeasurable₂ (μ := μ) (g := wedgeRead) (f := f) (f' := g)
    wedge_continuous hf hg


private theorem inner_integral_eq_toLp {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {v w : P → E3} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    (∫ q, ⟪v q, w q⟫_ℝ ∂μ) = ⟪hv.toLp v, hw.toLp w⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with q hq hq'
  rw [hq, hq']

private theorem inner_integrable {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {v w : P → E3} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    Integrable (fun q => ⟪v q, w q⟫_ℝ) μ := by
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hv.toLp v) (hw.toLp w)).congr
  filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with q hq hq'
  rw [hq, hq']

private theorem pairing_vanishes_of_energy {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {v : P → E3} (hv : MemLp v 2 μ) (w : ℕ → P → E3)
    (hw : ∀ k, MemLp (w k) 2 μ)
    (hSq : Tendsto (fun k => ∫ q, ‖w k q‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ q, ⟪v q, w k q⟫_ℝ ∂μ) atTop (𝓝 0) := by
  let V := hv.toLp v
  let W (k : ℕ) := (hw k).toLp (w k)
  have hEnergy (k : ℕ) : ‖W k‖ ^ 2 = ∫ q, ‖w k q‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_integral_eq_toLp (hw k) (hw k)]
    simp only [real_inner_self_eq_norm_sq]
  have hNormSq : Tendsto (fun k => ‖W k‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hEnergy] using hSq
  have hNorm : Tendsto (fun k => ‖W k‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hNormSq
  have hBound (k : ℕ) : ‖∫ q, ⟪v q, w k q⟫_ℝ ∂μ‖ ≤ ‖V‖ * ‖W k‖ := by
    rw [inner_integral_eq_toLp hv (hw k)]
    exact norm_inner_le_norm V (W k)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hBound
    (by simpa only [mul_zero] using hNorm.const_mul ‖V‖)

private theorem cutoff_smooth (K : Representative) (k : ℕ) :
    ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (nativeCutoff K (nativeCutoffWidth K k)) :=
  nativeCutoff_contMDiff K (nativeCutoffWidth_pos K k)
    ((nativeCutoffWidth_small K k).trans (innerRadius_lt_outerRadius K)).le

private theorem cutoff_smul_memLp (K : Representative) (nu : ℝ) {w : P3 K → E3}
    (hw : MemLp w 2 (patchedConeMeasure K nu)) (k : ℕ) :
    MemLp (fun q => nativeCutoff K (nativeCutoffWidth K k) q • w q) 2 (patchedConeMeasure K nu) := by
  refine hw.of_le ((cutoff_smooth K k).continuous.aestronglyMeasurable.smul
    hw.aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
  have hRange := nativeCutoff_range K (nativeCutoffWidth K k) q
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hRange.1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hRange.2 (norm_nonneg (w q))

private theorem pairing_cutoff_tendsto (K : Representative) (nu : ℝ) {v w : P3 K → E3}
    (hv : MemLp v 2 (patchedConeMeasure K nu)) (hw : MemLp w 2 (patchedConeMeasure K nu)) :
    Tendsto (fun k => ∫ q, ⟪v q, nativeCutoff K (nativeCutoffWidth K k) q • w q⟫_ℝ
      ∂patchedConeMeasure K nu) atTop (𝓝 (∫ q, ⟪v q,w q⟫_ℝ ∂patchedConeMeasure K nu)) := by
  let μ := patchedConeMeasure K nu
  let c (k : ℕ) := nativeCutoff K (nativeCutoffWidth K k)
  let loss (k : ℕ) (q : P3 K) := nativeCutoffError K (nativeCutoffWidth K k) q • w q
  have hLoss (k : ℕ) : MemLp (loss k) 2 μ := by
    have hEq : loss k = w - fun q => c k q • w q := by
      funext q
      change (1 - c k q) • w q = w q - c k q • w q
      rw [sub_smul, one_smul]
    rw [hEq]
    exact hw.sub (cutoff_smul_memLp K nu hw k)
  have hWeight := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  have hSq : Tendsto (fun k => ∫ q, ‖loss k q‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    apply (nativeCutoff_weighted_error_tendsto K nu _ hWeight).congr'
    filter_upwards with k
    apply integral_congr_ae
    filter_upwards with q
    have hRange := nativeCutoffError_range K (nativeCutoffWidth K k) q
    change _ = ‖nativeCutoffError K (nativeCutoffWidth K k) q • w q‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg hRange.1]
  have hLossLimit := pairing_vanishes_of_energy hv loss hLoss hSq
  have hPoint (k : ℕ) (q : P3 K) :
      ⟪v q, c k q • w q⟫_ℝ = ⟪v q,w q⟫_ℝ - ⟪v q, loss k q⟫_ℝ := by
    rw [real_inner_smul_right]
    change c k q * ⟪v q,w q⟫_ℝ = ⟪v q,w q⟫_ℝ - ⟪v q, (1 - c k q) • w q⟫_ℝ
    rw [real_inner_smul_right]
    ring
  have hLimit := (tendsto_const_nhds (x := ∫ q, ⟪v q,w q⟫_ℝ ∂μ)).sub hLossLimit
  rw [sub_zero] at hLimit
  apply hLimit.congr
  intro k
  rw [← integral_sub (inner_integrable hv hw) (inner_integrable hv (hLoss k))]
  exact integral_congr_ae (Eventually.of_forall fun q => (hPoint k q).symm)

/-- The compact first-entry Green pairing extends across the actual removed axis
when the first physical zero row is bounded and the displayed rows are in L². -/
theorem the_original_end_bounded_scalar_curl_has_its_actual_axis_green_pairing :
    ExpectedWholeB2381 := by
  intro K n hn hnr P E μ g e D F T read0 J rot a b ha hb hα hβ hRotA hRotB A hA hBound
  have hnu : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let χ (k : ℕ) := nativeCutoff K (nativeCutoffWidth K k)
  let cut (k : ℕ) : F := fun q => χ k q • a q
  let grad (k : ℕ) := physicalDifferential K n (χ k)
  let commutator (k : ℕ) (q : P) := wedgeRead (grad k q) (read0 a q)
  let energy (k : ℕ) := nativeEnergy K (n : ℝ) 1 (nativeCutoffWidth K k)
  have hEnergyEq (k : ℕ) (q : P) : ‖grad k q‖ ^ 2 = energy k q :=
    cutoff_energy_eq K n hnr _ q
  have hEnergyInt (k : ℕ) : Integrable (energy k) μ :=
    nativeEnergy_integrable K (nativeCutoffWidth_pos K k) hnu 1 (nativeCutoffWidth_small K k)
  have hGrad (k : ℕ) : MemLp (grad k) 2 μ := by
    have hCont : Continuous (grad k) :=
      differential_read_continuous n hnr (χ k) (cutoff_smooth K k)
    apply (memLp_two_iff_integrable_sq_norm hCont.aestronglyMeasurable).mpr
    simpa only [hEnergyEq] using hEnergyInt k
  have hCorrBound (k : ℕ) (q : P) : ‖commutator k q‖ ≤ (2 * A) * ‖grad k q‖ := by
    calc
      _ ≤ 2 * ‖grad k q‖ * ‖read0 a q‖ := wedge_norm_le _ _
      _ ≤ 2 * ‖grad k q‖ * A := mul_le_mul_of_nonneg_left (hBound q) (by positivity)
      _ = _ := by ring
  have hCorr (k : ℕ) : MemLp (commutator k) 2 μ := by
    have hMeas : AEStronglyMeasurable (commutator k) μ :=
      wedge_aestronglyMeasurable μ (grad k) (read0 a)
        (hGrad k).aestronglyMeasurable hα.aestronglyMeasurable
    exact (hGrad k).of_le_mul (c := 2 * A) hMeas (Eventually.of_forall (hCorrBound k))
  have hCorrEnergy (k : ℕ) :
      (∫ q, ‖commutator k q‖ ^ 2 ∂μ) ≤ (∫ q, energy k q ∂μ) * (2 * A) ^ 2 := by
    rw [← integral_mul_const]
    apply integral_mono ((memLp_two_iff_integrable_sq_norm (hCorr k).aestronglyMeasurable).mp (hCorr k))
      ((hEnergyInt k).mul_const _)
    intro q
    change ‖commutator k q‖ ^ 2 ≤ energy k q * (2 * A) ^ 2
    rw [← hEnergyEq, mul_comm, ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hCorrBound k q)
  have hEnergyLimit :
      Tendsto (fun k => (∫ q, energy k q ∂μ) * (2 * A) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, zero_mul, energy] using
      ((nativeEnergy_tendsto_zero K hnu 1).comp (nativeCutoffWidth_tendsto K)).mul_const ((2 * A) ^ 2)
  have hCorrLimit :
      Tendsto (fun k => ∫ q, ⟪read0 b q, commutator k q⟫_ℝ ∂μ) atTop (𝓝 0) := by
    apply pairing_vanishes_of_energy hβ commutator hCorr
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hCorrEnergy hEnergyLimit
  have hGreen (k : ℕ) :
      (∫ q, ⟪χ k q • read0 a q, rot b q⟫_ℝ ∂μ) =
        (∫ q, ⟪read0 b q, χ k q • rot a q⟫_ℝ ∂μ) +
          ∫ q, ⟪read0 b q, commutator k q⟫_ℝ ∂μ := by
    obtain ⟨hCutSmooth, hCutZero, hCutJet, _, _, hCutCompact, _⟩ :=
      the_same_original_end_scalar_cutoff_has_its_actual_spatial_graph_rows
        K n hn hnr a (χ k) ha (cutoff_smooth K k)
    have hZeroCompact : HasCompactSupport (read0 (cut k)) :=
      (hCutCompact (nativeCutoff_compact K k)).2.1
    have hCompact (i : Fin 3) : HasCompactSupport (fun q : P => cut k q (e q i)) := by
      apply HasCompactSupport.intro hZeroCompact
      intro q hq
      exact congrArg (fun v : E => v i) (image_eq_zero_of_notMem_tsupport hq)
    have hCutRot (q : P) : rot (cut k) q = χ k q • rot a q + commutator k q := by
      have hComm : commutator k q = (WithLp.toLp 2 (![
          grad k q 1 * read0 a q 2 - grad k q 2 * read0 a q 1,
          grad k q 2 * read0 a q 0 - grad k q 0 * read0 a q 2,
          grad k q 0 * read0 a q 1 - grad k q 1 * read0 a q 0] : Fin 3 → ℝ) : E) := by
        exact congrArg (fun w : W3 => (WithLp.ofLp w).1)
          (rowsCLM_eq (outer (grad k q) (read0 a q)))
      have hJet (i j : Fin 3) :
          J (cut k) q i j = χ k q * J a q i j + grad k q i * read0 a q j :=
        hCutJet q i j
      have hDifference (i j : Fin 3) :
          J (cut k) q i j - J (cut k) q j i =
            χ k q * (J a q i j - J a q j i) +
              (grad k q i * read0 a q j - grad k q j * read0 a q i) := by
        rw [hJet i j, hJet j i]
        ring
      rw [hComm]
      apply WithLp.ofLp_injective 2
      funext i
      fin_cases i
      · exact hDifference 1 2
      · exact hDifference 2 0
      · exact hDifference 0 1

    have hCompactGreen := the_original_end_scalar_curl_has_its_actual_symmetric_green_pairing
      K n hn hnr (cut k) b hCutSmooth hb hCompact
    calc
      _ = ∫ q, ⟪read0 (cut k) q, rot b q⟫_ℝ ∂μ := by
        apply integral_congr_ae
        filter_upwards with q
        have hZeroAt : read0 (cut k) q = χ k q • read0 a q := hCutZero q
        exact congrArg (fun v : E => ⟪v, rot b q⟫_ℝ) hZeroAt.symm
      _ = ∫ q, ⟪read0 b q, rot (cut k) q⟫_ℝ ∂μ := hCompactGreen.2.2
      _ = _ := by
        rw [← integral_add (inner_integrable hβ (cutoff_smul_memLp K (n : ℝ) hRotA k))
          (inner_integrable hβ (hCorr k))]
        apply integral_congr_ae
        filter_upwards with q
        rw [hCutRot q, inner_add_right]
  have hLeft :
      Tendsto (fun k => ∫ q, ⟪χ k q • read0 a q, rot b q⟫_ℝ ∂μ)
        atTop (𝓝 (∫ q, ⟪read0 a q, rot b q⟫_ℝ ∂μ)) := by
    apply (pairing_cutoff_tendsto K (n : ℝ) hα hRotB).congr
    intro k
    apply integral_congr_ae
    filter_upwards with q
    rw [real_inner_smul_right, real_inner_smul_left]
  have hRight :
      Tendsto (fun k => ∫ q, ⟪χ k q • read0 a q, rot b q⟫_ℝ ∂μ)
        atTop (𝓝 (∫ q, ⟪read0 b q, rot a q⟫_ℝ ∂μ)) := by
    have h := (pairing_cutoff_tendsto K (n : ℝ) hβ hRotA).add hCorrLimit
    rw [add_zero] at h
    exact h.congr (fun k => (hGreen k).symm)
  exact ⟨inner_integrable hα hRotB, inner_integrable hβ hRotA, tendsto_nhds_unique hLeft hRight⟩


end KnotHolonomy.ProofExecution20261113.OriginalEndBoundedScalarCurlHasItsActualAxisGreenPairing
