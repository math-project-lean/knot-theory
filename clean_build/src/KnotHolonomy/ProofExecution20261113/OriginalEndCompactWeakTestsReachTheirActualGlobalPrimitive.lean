import KnotHolonomy.ProofExecution20261113.OriginalClosedAndWeaklyCoclosedEndScalarFormVanishes
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffWeightedLimit

noncomputable section

open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ContinuousMap InnerProductSpace ENNReal
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SingularAnalysis SphereIntegration FlatCorrespondence
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndCompactWeakTestsReachTheirActualGlobalPrimitive

def ExpectedActualWeakTestExtension : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n →
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let μ := patchedConeMeasure K (n : ℝ)
    let grad := fun (f : P → ℝ) (q : P) => (WithLp.toLp 2 (fun i : Fin 3 =>
      mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q (patchedConeFrame K (n : ℝ) 1 q i)) : E)
    ∀ (v : P → E), MemLp v 2 μ →
      (∀ f : P → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
        MemLp (grad f) 2 μ → (∫ q, ⟪v q, grad f q⟫_ℝ ∂μ) = 0) →
      ∀ f : P → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f →
        (∃ M : ℝ, ∀ q : P, ‖f q‖ ≤ M) → MemLp (grad f) 2 μ →
          (∫ q, ⟪v q, grad f q⟫_ℝ ∂μ) = 0

set_option linter.unusedVariables false in
def ExpectedWholeB2350 : Prop :=
  ExpectedActualWeakTestExtension ∧
  (let E3 := EuclideanSpace ℝ (Fin 3)
  let E := ℝ × E2
  ∀ (K : Representative) (n : ℕ) (p₀ : S3)
    (a : ∀ p : S3, TangentSpace (𝓡 3) p →L[ℝ] ℝ)
    (radius : Circle → ℝ) (aTube : Circle → E → E →L[ℝ] ℝ),
    0 < n →
    let Reg : Set S3 := (range K)ᶜ
    let chart := fun p : S3 => extChartAt (𝓡 3) p
    let U := fun s : Circle =>
      Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) (radius s)
    let Φ := fun (s : Circle) (x : E) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R := fun (c : CompatibleCover.deckSubgroup n) (x : E) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    (∀ p ∈ Reg,
      let e := chart p
      let coeff : E3 → E3 →L[ℝ] ℝ := fun x : E3 =>
        (a (e.symm x)).comp (mfderiv 𝓘(ℝ,E3) (𝓡 3) e.symm x)
      ∃ B : Set E3, IsOpen B ∧ Convex ℝ B ∧ e p ∈ B ∧ B ⊆ e.target ∧
        (∀ x ∈ B, e.symm x ∈ Reg) ∧ ContDiffOn ℝ ∞ coeff B ∧
        ∀ x ∈ B, ∀ v w : E3, fderiv ℝ coeff x v w = fderiv ℝ coeff x w v) →
    (∀ s,
      0 < radius s ∧ radius s ≤ tubeRadius K ∧
      ContDiffOn ℝ ∞ (aTube s) (U s) ∧
      (∀ x ∈ U s, ∀ v w : E, fderiv ℝ (aTube s) x v w = fderiv ℝ (aTube s) x w v) ∧
      (∀ c x, x ∈ U s → ∀ v : E, aTube s (R c x) (R c v) = aTube s x v) ∧
      (∀ x ∈ U s, x.2 ≠ 0 → ∀ v : E,
        aTube s x v = a (Φ s x) (mfderiv 𝓘(ℝ,E) (𝓡 3) (Φ s) x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))) →
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K (n : ℝ)
    let frame := fun q (i : Fin 3) => mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : P → S3) q (patchedConeFrame K (n : ℝ) 1 q i)
    let readForm := fun q : P =>
      (WithLp.toLp 2 (fun i : Fin 3 => a q.val (frame q i)) : E3)
    MemLp readForm 2 μ →
    (∀ f : P → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      let grad := fun q : P =>
        (WithLp.toLp 2 (fun i : Fin 3 =>
          mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q (patchedConeFrame K (n : ℝ) 1 q i)) : E3)
      MemLp grad 2 μ →
      (∫ q, ⟪readForm q, grad q⟫_ℝ ∂μ) = 0) →
    (∀ᵐ q ∂μ, readForm q = 0) ∧ ∀ᵐ q ∂μ, a q.val = 0)


set_option backward.isDefEq.respectTransparency false

open KnotHolonomy.Family.KnotComplement
open DiagonalCutoff GaugeGeometry ReferenceConnection
open scoped Topology

private abbrev TestModel := EuclideanSpace ℝ (Fin 3)

private def coneGradient (K : Representative) (ν : ℝ) (f : Complement K → ℝ)
    (q : Complement K) : TestModel :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q (patchedConeFrame K ν 1 q i))

private theorem coneGradient_continuous (K : Representative) {ν : ℝ} (hν : ν ≠ 0)
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f) :
    Continuous (coneGradient K ν f) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  exact ((mvfderiv_evaluation_contMDiff (𝓡 3) f hf).comp
    (patchedConeFrame_contMDiff K hν 1 i)).continuous

private theorem coneGradient_mul (K : Representative) (ν : ℝ)
    (c f : Complement K → ℝ)
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ c) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (q : Complement K) :
    coneGradient K ν (fun p => c p * f p) q =
      c q • coneGradient K ν f q + f q • coneGradient K ν c q := by
  ext i
  change mvfderiv (𝓡 3) (fun p => c p * f p) q (patchedConeFrame K ν 1 q i) =
    (c q • coneGradient K ν f q + f q • coneGradient K ν c q) i
  rw [mvfderiv_fun_mul ((hc q).mdifferentiableAt (by simp)) ((hf q).mdifferentiableAt (by simp))]
  rfl

private theorem coneGradient_cutoff_sq (K : Representative) {ν : ℝ} (hν : ν ≠ 0)
    (L : ℝ) (q : Complement K) :
    ‖coneGradient K ν (nativeCutoff K L) q‖ ^ 2 = nativeEnergy K ν 1 L q := by
  rw [EuclideanSpace.real_norm_sq_eq, nativeEnergy, patchedConeCometric_eq_frame_sum K hν]
  simp only [pow_two, coneGradient, WithLp.ofLp_toLp]
  rfl

private theorem inner_integral_eq_toLp {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {v w : P → TestModel} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    (∫ q, ⟪v q, w q⟫_ℝ ∂μ) = ⟪hv.toLp v, hw.toLp w⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with q hq hq'
  rw [hq, hq']

private theorem inner_integrable {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {v w : P → TestModel} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    Integrable (fun q => ⟪v q, w q⟫_ℝ) μ := by
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hv.toLp v) (hw.toLp w)).congr
  filter_upwards [hv.coeFn_toLp, hw.coeFn_toLp] with q hq hq'
  rw [hq, hq']

private theorem toLp_sq_eq_integral {P : Type*} [MeasurableSpace P] {μ : Measure P}
    {v : P → TestModel} (hv : MemLp v 2 μ) :
    ‖hv.toLp v‖ ^ 2 = ∫ q, ‖v q‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, ← inner_integral_eq_toLp hv hv]
  simp only [real_inner_self_eq_norm_sq]

private theorem inner_integral_tendsto_zero {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {v : P → TestModel} (hv : MemLp v 2 μ) (w : ℕ → P → TestModel)
    (hw : ∀ j, MemLp (w j) 2 μ)
    (hSq : Tendsto (fun j => ∫ q, ‖w j q‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ q, ⟪v q, w j q⟫_ℝ ∂μ) atTop (𝓝 0) := by
  let V := hv.toLp v
  let W (j : ℕ) := (hw j).toLp (w j)
  have hNormSq : Tendsto (fun j => ‖W j‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [W, toLp_sq_eq_integral] using hSq
  have hNorm : Tendsto (fun j => ‖W j‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hNormSq
  have hbnd : ∀ j, ‖∫ q, ⟪v q, w j q⟫_ℝ ∂μ‖ ≤ ‖V‖ * ‖W j‖ := by
    intro j
    rw [inner_integral_eq_toLp hv (hw j)]
    exact norm_inner_le_norm V (W j)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hbnd
    (by simpa only [mul_zero] using hNorm.const_mul ‖V‖)

theorem the_actual_compact_weak_tests_extend_to_bounded_smooth_tests :
    ExpectedActualWeakTestExtension := by
  intro K n hn P E μ grad v hv hWeak f hf hBound hfLp
  have hν : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let ν : ℝ := n
  obtain ⟨M₀, hM₀⟩ := hBound
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hfBound (q : P) : ‖f q‖ ≤ M := (hM₀ q).trans (le_max_left M₀ 0)
  let c (j : ℕ) := nativeCutoff K (nativeCutoffWidth K j)
  let e (j : ℕ) := nativeCutoffError K (nativeCutoffWidth K j)
  let U (j : ℕ) (q : P) : E := e j q • grad f q
  let W (j : ℕ) (q : P) : E := f q • grad (c j) q
  let test (j : ℕ) (q : P) := c j q * f q
  have hcSmooth (j : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (c j) :=
    nativeCutoff_contMDiff K (nativeCutoffWidth_pos K j)
      ((nativeCutoffWidth_small K j).trans (innerRadius_lt_outerRadius K)).le
  have heSmooth (j : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (e j) :=
    nativeCutoffError_contMDiff K (nativeCutoffWidth_pos K j)
      ((nativeCutoffWidth_small K j).trans (innerRadius_lt_outerRadius K)).le
  have hcEnergy (j : ℕ) (q : P) : ‖grad (c j) q‖ ^ 2 =
      nativeEnergy K ν 1 (nativeCutoffWidth K j) q :=
    coneGradient_cutoff_sq K hν.ne' _ q
  have hcEnergyInt (j : ℕ) : Integrable (nativeEnergy K ν 1 (nativeCutoffWidth K j)) μ :=
    nativeEnergy_integrable K (nativeCutoffWidth_pos K j) hν 1 (nativeCutoffWidth_small K j)
  have hcGradLp (j : ℕ) : MemLp (grad (c j)) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm
      (coneGradient_continuous K hν.ne' (c j) (hcSmooth j)).aestronglyMeasurable).mpr
    change Integrable (fun q : P => ‖grad (c j) q‖ ^ 2) μ
    simpa only [hcEnergy] using hcEnergyInt j
  have hULp (j : ℕ) : MemLp (U j) 2 μ := by
    refine hfLp.of_le ((heSmooth j).continuous.aestronglyMeasurable.smul hfLp.aestronglyMeasurable) ?_
    filter_upwards with q
    change ‖e j q • grad f q‖ ≤ ‖grad f q‖
    have hr := nativeCutoffError_range K (nativeCutoffWidth K j) q
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2 (norm_nonneg (grad f q))
  have hWLp (j : ℕ) : MemLp (W j) 2 μ := by
    refine (hcGradLp j).of_le_mul (c := M)
      (hf.continuous.aestronglyMeasurable.smul (hcGradLp j).aestronglyMeasurable) ?_
    filter_upwards with q
    rw [show W j q = f q • grad (c j) q from rfl, norm_smul]
    exact mul_le_mul_of_nonneg_right (hfBound q) (norm_nonneg _)
  -- The value defect is weighted by the original physical gradient energy.
  have hUSq : Tendsto (fun j => ∫ q, ‖U j q‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hweight := (memLp_two_iff_integrable_sq_norm hfLp.aestronglyMeasurable).mp hfLp
    have hval := nativeCutoff_weighted_error_tendsto K ν (fun q => ‖grad f q‖ ^ 2) hweight
    apply hval.congr'
    filter_upwards with j
    apply integral_congr_ae
    filter_upwards with q
    have hr := nativeCutoffError_range K (nativeCutoffWidth K j) q
    rw [show U j q = e j q • grad f q from rfl, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg hr.1]
  -- The derivative defect is controlled by the physical cutoff capacity.
  have hWBound (j : ℕ) : (∫ q, ‖W j q‖ ^ 2 ∂μ) ≤
      (∫ q, nativeEnergy K ν 1 (nativeCutoffWidth K j) q ∂μ) * M ^ 2 := by
    rw [← integral_mul_const]
    refine integral_mono ((memLp_two_iff_integrable_sq_norm (hWLp j).aestronglyMeasurable).mp
      (hWLp j)) ((hcEnergyInt j).mul_const _) ?_
    intro q
    change ‖f q • grad (c j) q‖ ^ 2 ≤ nativeEnergy K ν 1 (nativeCutoffWidth K j) q * M ^ 2
    rw [norm_smul, mul_pow, ← hcEnergy j q, mul_comm (‖grad (c j) q‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hM).2 (hfBound q)) (sq_nonneg _)
  have hWTop : Tendsto
      (fun j => (∫ q, nativeEnergy K ν 1 (nativeCutoffWidth K j) q ∂μ) * M ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, zero_mul] using
      ((nativeEnergy_tendsto_zero K hν 1).comp (nativeCutoffWidth_tendsto K)).mul_const (M ^ 2)
  have hWSq : Tendsto (fun j => ∫ q, ‖W j q‖ ^ 2 ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hWBound hWTop
  have hTestGrad (j : ℕ) :
      grad (test j) = fun q => grad f q + W j q - U j q := by
    funext q
    have ha : c j q • grad f q = grad f q - U j q := by
      change c j q • grad f q = grad f q - (1 - c j q) • grad f q
      rw [sub_smul, one_smul, sub_sub_cancel]
    have hm : grad (test j) q = c j q • grad f q + W j q :=
      coneGradient_mul K ν (c j) f (hcSmooth j) hf q
    rw [hm, ha]
    abel
  have hTestLp (j : ℕ) : MemLp (grad (test j)) 2 μ := by
    rw [hTestGrad j]
    exact (hfLp.add (hWLp j)).sub (hULp j)
  have hTestCompact (j : ℕ) : HasCompactSupport (test j) := by
    have hp := nativeCutoffWidth_pos K j
    have hExp : Real.exp (-2 * nativeCutoffWidth K j) ≤ tubeRadius K :=
      (Real.exp_le_exp.mpr (by linarith)).trans (((nativeCutoffWidth_small K j).trans
        (innerRadius_lt_outerRadius K)).trans (outerRadius_lt_tubeRadius K)).le
    exact (nativeCutoff_hasCompactSupport K hp hExp).mul_right
  have hWeakEq (j : ℕ) :
      (∫ q, ⟪v q, grad f q⟫_ℝ ∂μ) + (∫ q, ⟪v q, W j q⟫_ℝ ∂μ) -
        (∫ q, ⟪v q, U j q⟫_ℝ ∂μ) = 0 := by
    have hzero := hWeak (test j) ((hcSmooth j).mul hf) (hTestCompact j) (hTestLp j)
    rw [hTestGrad j] at hzero
    simp_rw [inner_sub_right, inner_add_right] at hzero
    have hAdd : Integrable (fun q : P => ⟪v q, grad f q⟫_ℝ + ⟪v q, W j q⟫_ℝ) μ :=
      (inner_integrable hv hfLp).add (inner_integrable hv (hWLp j))
    rw [integral_sub hAdd (inner_integrable hv (hULp j)),
      integral_add (inner_integrable hv hfLp) (inner_integrable hv (hWLp j))] at hzero
    exact hzero
  have hconst :
      (fun _ : ℕ => ∫ q, ⟪v q, grad f q⟫_ℝ ∂μ) =
        (fun j => (∫ q, ⟪v q, U j q⟫_ℝ ∂μ) - (∫ q, ⟪v q, W j q⟫_ℝ ∂μ)) := by
    funext j
    linarith [hWeakEq j]
  have ht : Tendsto (fun _ : ℕ => ∫ q, ⟪v q, grad f q⟫_ℝ ∂μ) atTop (𝓝 (0 : ℝ)) := by
    rw [hconst]
    simpa only [sub_zero] using
      (inner_integral_tendsto_zero hv U hULp hUSq).sub
        (inner_integral_tendsto_zero hv W hWLp hWSq)
  exact tendsto_nhds_unique tendsto_const_nhds ht

private theorem restrictedGradient_coordinate (K : Representative) (n : ℕ)
    (f : C(S3, ℝ)) (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ,ℝ) ∞ f (range K)ᶜ)
    (q : Complement K) (i : Fin 3) :
    mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (f ∘ (Subtype.val : Complement K → S3)) q
        (patchedConeFrame K (n : ℝ) 1 q i) =
      mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → S3) q
          (patchedConeFrame K (n : ℝ) 1 q i)) := by
  let val : Complement K → S3 := Subtype.val
  let w := patchedConeFrame K (n : ℝ) 1 q i
  let D := mfderiv (𝓡 3) (𝓡 3) val q
  let L := mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q.val
  have hVal : ContMDiff (𝓡 3) (𝓡 3) ∞ val := contMDiff_subtype_val
  have hfAt := (hf q.val q.property).contMDiffAt ((complement_isOpen K).mem_nhds q.property)
  have hchain := mfderiv_comp q (hfAt.mdifferentiableAt (by simp))
    ((hVal q).mdifferentiableAt (by simp))
  have hInclusion : D = ContinuousLinearMap.id ℝ TestModel :=
    OriginalASDRegularSourcePRO002NativeEndSpatialTangent.same_original_boundary_inclusion_derivative_is_identity K q
  change mfderiv (𝓡 3) 𝓘(ℝ,ℝ) (f ∘ val) q w = L (D w)
  calc
    _ = (L ∘L D) w := congrArg (fun A : TestModel →L[ℝ] ℝ => A w) hchain
    _ = _ := by
      rw [hInclusion]
      rfl

theorem the_original_end_compact_weak_tests_reach_their_actual_global_primitive :
    ExpectedWholeB2350 := by
  refine ⟨the_actual_compact_weak_tests_extend_to_bounded_smooth_tests, ?_⟩
  intro E3 E K n p₀ a radius aTube hn Reg chart U Φ R hReg hTube P μ frame readForm hLp hWeak
  refine OriginalClosedAndWeaklyCoclosedEndScalarFormVanishes.the_same_original_closed_and_weakly_coclosed_end_scalar_form_vanishes
    K n p₀ a radius aTube hn hReg hTube hLp ?_
  intro f hf _ hDerivativeLp
  let val : P → S3 := Subtype.val
  let fP : P → ℝ := f ∘ val
  have hVal : ContMDiff (𝓡 3) (𝓡 3) ∞ val := contMDiff_subtype_val
  have hfP : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ fP :=
    hf.comp_contMDiff hVal (fun q => q.property)
  have hBound : ∃ M : ℝ, ∀ q : P, ‖fP q‖ ≤ M :=
    ⟨‖f‖, fun q => f.norm_coe_le_norm q.val⟩
  have hRead : coneGradient K (n : ℝ) fP = fun q : P =>
      (WithLp.toLp 2 (fun i : Fin 3 =>
        mfderiv (𝓡 3) 𝓘(ℝ,ℝ) f q.val (frame q i)) : TestModel) := by
    funext q
    ext i
    exact restrictedGradient_coordinate K n f hf q i
  have hGradLp : MemLp (coneGradient K (n : ℝ) fP) 2 μ := by
    rw [hRead]
    exact hDerivativeLp
  have hzero := the_actual_compact_weak_tests_extend_to_bounded_smooth_tests
    K n hn readForm hLp hWeak fP hfP hBound hGradLp
  change (∫ q, ⟪readForm q, coneGradient K (n : ℝ) fP q⟫_ℝ ∂μ) = 0 at hzero
  rwa [hRead] at hzero

end KnotHolonomy.ProofExecution20261113.OriginalEndCompactWeakTestsReachTheirActualGlobalPrimitive
