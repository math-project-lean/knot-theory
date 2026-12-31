import KnotHolonomy.ProofExecution20261113.OriginalASDParallelTimeFunctionIsSmoothAcrossTheActualFullAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarOrbifoldCoreHasActualDeletedAxisApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1262:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_66c9c776b65a_B1262_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
let V := Model 4;
let AX : Set V := {x | ASDGeometry.normalProjection x = 0};
let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
let χ := fun (n : ℕ) (x : V) =>
  KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff.planeCutoff
    ((n : ℝ) + 1) (ASDGeometry.normalProjection x);
(volume : Measure V) AX = 0 ∧
∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F],
  ∀ (U : Set V), IsOpen U →
    let μ := (volume : Measure V).restrict U;
    let Test := fun (W : Set V) (f : V → F) =>
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ W;
    let cut := fun (n : ℕ) (f : V → F) x => χ n x • f x;
    (∀ (f : V → F), Test U f →
      (∀ n, Test (U \ AX) (cut n f)) ∧
      Tendsto (fun n => eLpNorm (fun x => cut n f x - f x) 2 μ) atTop (𝓝 0) ∧
      ∀ i : Fin 4, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (cut n f) x (d i) - fderiv ℝ f x (d i)) 2 μ) atTop (𝓝 0)) ∧
    ∀ (u : V → F) (du : Fin 4 → V → F),
      MemLp u 2 μ → (∀ i, MemLp (du i) 2 μ) →
      (∀ (i : Fin 4) (ψ : V → F), Test (U \ AX) ψ →
        (∫ x : V, inner ℝ (du i x) (ψ x) ∂μ) =
          -(∫ x : V, inner ℝ (u x) (fderiv ℝ ψ x (d i)) ∂μ)) →
      ∀ (i : Fin 4) (ψ : V → F), Test U ψ →
        Integrable (fun x : V => inner ℝ (du i x) (ψ x)) μ ∧
        Integrable (fun x : V => inner ℝ (u x) (fderiv ℝ ψ x (d i))) μ ∧
        (∫ x : V, inner ℝ (du i x) (ψ x) ∂μ) =
          -(∫ x : V, inner ℝ (u x) (fderiv ℝ ψ x (d i)) ∂μ)


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"


open KnotHolonomy.Dots.Development.SingularAnalysis
open DiagonalCutoff

private abbrev V4 := Model 4
private abbrev V2 := Model 2
private abbrev normalAxis : Set V4 := {x | ASDGeometry.normalProjection x = 0}
private abbrev coordDir (i : Fin 4) : V4 := EuclideanSpace.single i (1 : ℝ)

private def tangentNormal (x : V4) : V2 × ℂ :=
  WithLp.ofLp (originalActualComplexNormalSplit x)

private theorem tangentNormal_measPreserving :
    MeasurePreserving tangentNormal (volume : Measure V4) ((volume : Measure V2).prod volume) :=
  (WithLp.volume_preserving_ofLp V2 ℂ).comp originalActualComplexNormalSplit.measurePreserving

private theorem tangentNormal_continuous : Continuous tangentNormal :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ V2 ℂ).continuous.comp originalActualComplexNormalSplit.continuous

private theorem tangentNormal_normal (x : V4) :
    Complex.orthonormalBasisOneI.repr (tangentNormal x).2 = ASDGeometry.normalProjection x := by
  rw [show (tangentNormal x).2 = Complex.orthonormalBasisOneI.repr.symm
    (ASDGeometry.normalProjection x) from original_actual_complex_normal_split_normal_value x]
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply _

private theorem axis_volume_zero : (volume : Measure V4) normalAxis = 0 := by
  let S : Set (V2 × ℂ) := (univ : Set V2) ×ˢ ({0} : Set ℂ)
  have hmS : MeasurableSet S := MeasurableSet.univ.prod (measurableSet_singleton _)
  have hp : tangentNormal ⁻¹' S = normalAxis := by
    ext x
    simp only [S, mem_preimage, mem_prod, mem_univ, true_and, mem_singleton_iff, normalAxis, mem_ofPred_eq]
    rw [← tangentNormal_normal x, ← map_zero Complex.orthonormalBasisOneI.repr]
    exact Complex.orthonormalBasisOneI.repr.injective.eq_iff.symm
  rw [← hp, tangentNormal_measPreserving.measure_preimage hmS.nullMeasurableSet]
  simp [S, Measure.prod_prod]

private theorem normal_lintegral_on_compact_le (Q : Set V4) (hQ : IsCompact Q) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ F : V2 → ℝ≥0∞, Measurable F →
      (∫⁻ x in Q, F (ASDGeometry.normalProjection x)) ≤ M * ∫⁻ z : V2, F z := by
  obtain ⟨R,hR⟩ := (hQ.image (continuous_fst.comp tangentNormal_continuous)).isBounded.subset_closedBall
    (0 : V2)
  let D := Metric.closedBall (0 : V2) R
  let I : V2 → ℝ≥0∞ := D.indicator 1
  have hI : Measurable I := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  refine ⟨volume D,(isCompact_closedBall _ _).measure_lt_top.ne, ?_⟩
  intro F hF
  let g : ℂ → ℝ≥0∞ := F ∘ Complex.orthonormalBasisOneI.repr
  have hg : Measurable g := hF.comp Complex.orthonormalBasisOneI.repr.continuous.measurable
  calc
    _ ≤ ∫⁻ x : V4, I (tangentNormal x).1 * g (tangentNormal x).2 := by
      rw [← lintegral_indicator hQ.measurableSet]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ Q
      · have he : (tangentNormal x).1 ∈ D := hR ⟨x,hx,rfl⟩
        simp only [Set.indicator_of_mem hx,I,Set.indicator_of_mem he,Pi.one_apply,one_mul,
          g,Function.comp_apply,tangentNormal_normal]
        exact le_rfl
      · rw [Set.indicator_of_notMem hx]
        exact zero_le
    _ = ∫⁻ z : V2 × ℂ, I z.1 * g z.2 ∂((volume : Measure V2).prod volume) :=
      tangentNormal_measPreserving.lintegral_comp ((hI.comp measurable_fst).mul (hg.comp measurable_snd))
    _ = _ := by
      rw [lintegral_prod_mul hI.aemeasurable hg.aemeasurable]
      rw [show (∫⁻ z : V2, I z) = volume D from
        lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
      exact congrArg (fun t => volume D * t)
        (Complex.orthonormalBasisOneI.repr.measurePreserving.lintegral_comp hF)

run_cmd recordBoundary "SAME_REAL_TANGENT_NORMAL_HAAR_AND_AXIS_NULL"

private def width (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem width_pos (n : ℕ) : 0 < width n := by
  dsimp [width]
  positivity

private theorem width_tends : Tendsto width atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))

private def axisCutoff (n : ℕ) (x : V4) : ℝ :=
  planeCutoff (width n) (ASDGeometry.normalProjection x)

private theorem axisCutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (axisCutoff n) :=
  (planeCutoff_contDiff (width_pos n)).comp ASDGeometry.normalProjection.contDiff

private theorem axisCutoff_range (n : ℕ) (x : V4) :
    0 ≤ axisCutoff n x ∧ axisCutoff n x ≤ 1 :=
  planeCutoff_range _ _

private theorem axisCutoff_eventually_one {x : V4} (hx : x ∉ normalAxis) :
    ∀ᶠ n in atTop, axisCutoff n x = 1 :=
  width_tends.eventually (planeCutoff_eventually_one hx)

private theorem axisCutoff_zero_germ (n : ℕ) {x : V4} (hx : x ∈ normalAxis) :
    axisCutoff n =ᶠ[𝓝 x] (fun _ => 0) := by
  have ht : Tendsto ASDGeometry.normalProjection (𝓝 x) (𝓝 (0 : V2)) := by
    have h : Tendsto ASDGeometry.normalProjection (𝓝 x) (𝓝 (ASDGeometry.normalProjection x)) :=
      ASDGeometry.normalProjection.continuous.continuousAt
    rw [show ASDGeometry.normalProjection x = 0 from hx] at h
    exact h
  exact ht.eventually (planeCutoff_zero_germ (width_pos n))

private theorem axisCutoff_derivative_le (n : ℕ) (x v : V4) :
    ‖fderiv ℝ (axisCutoff n) x v‖ ≤
      |cutoffSlope (width n) ‖ASDGeometry.normalProjection x‖| * ‖ASDGeometry.normalProjection v‖ := by
  rw [show fderiv ℝ (axisCutoff n) x =
    (fderiv ℝ (planeCutoff (width n)) (ASDGeometry.normalProjection x)).comp ASDGeometry.normalProjection from
      ((((planeCutoff_contDiff (width_pos n)).differentiable (by simp) _).hasFDerivAt).comp x
        ASDGeometry.normalProjection.hasFDerivAt).fderiv]
  rw [ContinuousLinearMap.comp_apply, planeCutoff_fderiv (width_pos n)]
  simp only [cutoffDifferential, smul_apply, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [NormalCone.radialForm_apply]
  by_cases hz : ASDGeometry.normalProjection x = 0
  · simp [hz, NormalCone.radialUnit]
  · simpa only [NormalCone.radialUnit_norm hz, one_mul] using
      abs_real_inner_le_norm (NormalCone.radialUnit (ASDGeometry.normalProjection x))
        (ASDGeometry.normalProjection v)

private theorem plane_energy_along_width :
    Tendsto (fun n : ℕ => ∫⁻ z : V2, ENNReal.ofReal (planeEnergy (width n) z)) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => (2 * Real.pi * transitionEnergy) / width n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop width_tends
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 * Real.pi * transitionEnergy) / width n))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp he
  exact ht.congr fun n => (planeEnergy_lintegral (width_pos n)).symm

run_cmd recordBoundary "LITERAL_LOG_CUTOFF_SMOOTH_SUPPORT_AND_ENERGY"


private theorem eLpNorm_two_eq_sqrt {F : Type u} [NormedAddCommGroup F]
    (μ : Measure V4) {f : V4 → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ^ (1/2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]

private theorem norm_tends_from_squares {F : Type u} [NormedAddCommGroup F]
    (μ : Measure V4) (a : ℕ → V4 → F) (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (ht : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖a n x‖ ^ 2) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (a n) 2 μ) atTop (𝓝 0) := by
  have hp := ((ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto 0).comp ht
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)] at hp
  exact hp.congr fun n => (eLpNorm_two_eq_sqrt μ (ha n)).symm

private theorem cutoff_error_tends {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set V4) (f : V4 → F) (hf : MemLp f 2 ((volume : Measure V4).restrict U)) :
    Tendsto (fun n : ℕ => eLpNorm (fun x => (axisCutoff n x - 1) • f x) 2
      ((volume : Measure V4).restrict U)) atTop (𝓝 0) := by
  let μ : Measure V4 := volume.restrict U
  let a (n : ℕ) (x : V4) := (axisCutoff n x - 1) • f x
  have hM (n : ℕ) : AEStronglyMeasurable (a n) μ :=
    ((axisCutoff_smooth n).continuous.measurable.sub_const 1).aestronglyMeasurable.smul
      hf.aestronglyMeasurable
  have hI : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ≠ ⊤ := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using
      ((hasFiniteIntegral_iff_norm _).mp
        (hf.integrable_norm_pow (by norm_num)).hasFiniteIntegral).ne
  have hB (n : ℕ) : (fun x => ENNReal.ofReal (‖a n x‖ ^ 2)) ≤ᵐ[μ]
      (fun x => ENNReal.ofReal (‖f x‖ ^ 2)) := by
    apply Eventually.of_forall
    intro x
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have h01 := axisCutoff_range n x
    have hs : |axisCutoff n x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [h01.1], by linarith [h01.2]⟩
    simpa only [a, norm_smul, Real.norm_eq_abs] using mul_le_of_le_one_left (norm_nonneg (f x)) hs
  have hOutside : ∀ᵐ x ∂μ, x ∉ normalAxis := by
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq]
    have h : μ normalAxis ≤ volume normalAxis := (Measure.restrict_le_self (s := U)) normalAxis
    rw [axis_volume_zero] at h
    exact le_antisymm h zero_le
  have hPoint : ∀ᵐ x ∂μ, Tendsto (fun n => ENNReal.ofReal (‖a n x‖ ^ 2)) atTop
      (𝓝 ((0 : V4 → ℝ≥0∞) x)) := by
    filter_upwards [hOutside] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [axisCutoff_eventually_one hx] with n hn
    simp only [a, hn, sub_self, zero_smul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero, Pi.zero_apply]
  apply norm_tends_from_squares μ a hM
  have h := tendsto_lintegral_of_dominated_convergence'
    (fun x => ENNReal.ofReal (‖f x‖ ^ 2))
    (fun n => ((hM n).norm.aemeasurable.pow_const 2).ennreal_ofReal)
    hB hI hPoint
  simpa only [Pi.zero_apply, lintegral_zero] using h

private theorem cutoff_derivative_term_tends {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set V4) (f : V4 → F) (hf : Continuous f) (hc : HasCompactSupport f) (v : V4) :
    Tendsto (fun n : ℕ => eLpNorm (fun x => fderiv ℝ (axisCutoff n) x v • f x) 2
      ((volume : Measure V4).restrict U)) atTop (𝓝 0) := by
  let μ : Measure V4 := volume.restrict U
  let Q := tsupport f
  let a (n : ℕ) (x : V4) := fderiv ℝ (axisCutoff n) x v • f x
  let k := ‖ASDGeometry.normalProjection v‖
  have ha (n : ℕ) : Continuous (a n) :=
    (((axisCutoff_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const).smul hf
  obtain ⟨C,hC⟩ := (hc.image hf).isBounded.subset_closedBall (0 : F)
  have hC' (x : V4) (hx : x ∈ Q) : ‖f x‖ ≤ max C 0 := by
    have h := hC ⟨x,hx,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left _ _)
  let c : ℝ≥0∞ := ENNReal.ofReal ((max C 0 * k)^2)
  obtain ⟨M,hM,hVol⟩ := normal_lintegral_on_compact_le Q hc
  have hm (n : ℕ) : Measurable
      (fun x : V4 => ENNReal.ofReal (planeEnergy (width n) (ASDGeometry.normalProjection x))) :=
    ((planeEnergy_measurable (width n)).comp ASDGeometry.normalProjection.continuous.measurable).ennreal_ofReal
  have hb (n : ℕ) : (∫⁻ x, ENNReal.ofReal (‖a n x‖^2) ∂μ) ≤
      (c * M) * ∫⁻ z : V2, ENNReal.ofReal (planeEnergy (width n) z) := by
    calc
      _ ≤ ∫⁻ x : V4, ENNReal.ofReal (‖a n x‖^2) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ x in Q, ENNReal.ofReal (‖a n x‖^2) := by
        rw [← lintegral_indicator (isClosed_tsupport f).measurableSet]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ Q
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have hz : f x = 0 := Function.notMem_support.mp (fun hy => hx (subset_tsupport f hy))
          simp [a,hz]
      _ ≤ ∫⁻ x in Q, c * ENNReal.ofReal (planeEnergy (width n) (ASDGeometry.normalProjection x)) := by
        apply setLIntegral_mono' (isClosed_tsupport f).measurableSet
        intro x hx
        dsimp only [c]
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hn : ‖a n x‖ ≤ (max C 0 * k) *
            |cutoffSlope (width n) ‖ASDGeometry.normalProjection x‖| := by
          rw [show ‖a n x‖ = ‖fderiv ℝ (axisCutoff n) x v‖ * ‖f x‖ from norm_smul _ _]
          calc
            _ ≤ (|cutoffSlope (width n) ‖ASDGeometry.normalProjection x‖| * k) * (max C 0) :=
              mul_le_mul (axisCutoff_derivative_le n x v) (hC' x hx) (norm_nonneg _) (by positivity)
            _ = _ := by ring
        have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
        simpa only [planeEnergy, mul_pow, sq_abs] using hs
      _ = c * (∫⁻ x in Q, ENNReal.ofReal (planeEnergy (width n) (ASDGeometry.normalProjection x))) :=
        lintegral_const_mul c (hm n)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hVol _ (planeEnergy_measurable (width n)).ennreal_ofReal) zero_le
  have hp : c * M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  have ht := (ENNReal.continuous_const_mul hp).tendsto (0 : ℝ≥0∞)
  have hTop : Tendsto (fun n : ℕ => (c * M) * ∫⁻ z : V2, ENNReal.ofReal (planeEnergy (width n) z))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ht.comp plane_energy_along_width
  apply norm_tends_from_squares μ a (fun n => (ha n).aestronglyMeasurable)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop (fun _ => zero_le) hb

run_cmd recordBoundary "EXACT_VALUE_AND_LOG_ENERGY_L2_LIMITS"


private def AxisTest {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set V4) (f : V4 → F) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U

private def cutField {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (f : V4 → F) (x : V4) : F :=
  axisCutoff n x • f x

private theorem cutField_test {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V4} {f : V4 → F} (hf : AxisTest U f) (n : ℕ) :
    AxisTest (U \ normalAxis) (cutField n f) := by
  obtain ⟨hs,hc,hsub⟩ := hf
  have hS : tsupport (cutField n f) ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro x hx
    apply subset_tsupport f
    by_contra hx'
    have hz : f x = 0 := Function.notMem_support.mp hx'
    exact hx (by simp [cutField,hz])
  refine ⟨(axisCutoff_smooth n).smul hs,
    hc.of_isClosed_subset (isClosed_tsupport _) hS, ?_⟩
  intro x hx
  refine ⟨hsub (hS hx), ?_⟩
  intro haxis
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [axisCutoff_zero_germ n haxis] with y hy
  change axisCutoff n y = 0 at hy
  simp [cutField,hy]

private theorem test_memLp {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U W : Set V4} {f : V4 → F} (hf : AxisTest W f) :
    MemLp f 2 ((volume : Measure V4).restrict U) :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2.1

private theorem test_fderiv_memLp {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U W : Set V4} {f : V4 → F} (hf : AxisTest W f) (v : V4) :
    MemLp (fun x => fderiv ℝ f x v) 2 ((volume : Measure V4).restrict U) :=
  ((hf.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hf.2.1.fderiv_apply ℝ v)

private theorem cutoff_test_limits {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V4} {f : V4 → F} (hf : AxisTest U f) :
    (∀ n, AxisTest (U \ normalAxis) (cutField n f)) ∧
      Tendsto (fun n => eLpNorm (fun x => cutField n f x - f x) 2 (volume.restrict U))
        atTop (𝓝 0) ∧
      ∀ v : V4, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (cutField n f) x v -
        fderiv ℝ f x v) 2 (volume.restrict U)) atTop (𝓝 0) := by
  refine ⟨cutField_test hf, (cutoff_error_tends U f (test_memLp hf)).congr ?_, ?_⟩
  · intro n
    congr 1
    funext x
    simp only [cutField, sub_smul, one_smul]
  intro v
  let μ : Measure V4 := volume.restrict U
  let a (n : ℕ) (x : V4) := (axisCutoff n x - 1) • fderiv ℝ f x v
  let b (n : ℕ) (x : V4) := fderiv ℝ (axisCutoff n) x v • f x
  have hsplit (n : ℕ) : (fun x => fderiv ℝ (cutField n f) x v - fderiv ℝ f x v) =
      a n + b n := by
    funext x
    have hχ := (axisCutoff_smooth n).differentiable (by simp) x
    have hF := hf.1.differentiable (by simp) x
    change fderiv ℝ (fun y => axisCutoff n y • f y) x v - fderiv ℝ f x v = _
    rw [fderiv_fun_smul hχ hF]
    simp only [ContinuousLinearMap.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      Pi.add_apply, a, b, sub_smul, one_smul]
    abel
  have ha : Tendsto (fun n => eLpNorm (a n) 2 μ) atTop (𝓝 0) :=
    cutoff_error_tends U _ (test_fderiv_memLp hf v)
  have hb : Tendsto (fun n => eLpNorm (b n) 2 μ) atTop (𝓝 0) :=
    cutoff_derivative_term_tends U f hf.1.continuous hf.2.1 v
  have hsum : Tendsto (fun n => eLpNorm (a n) 2 μ + eLpNorm (b n) 2 μ) atTop (𝓝 0) := by
    simpa only [zero_add] using ha.add hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
  intro n
  change eLpNorm (fun x => fderiv ℝ (cutField n f) x v - fderiv ℝ f x v) 2 μ ≤
    eLpNorm (a n) 2 μ + eLpNorm (b n) 2 μ
  rw [hsplit n]
  exact eLpNorm_add_le (by norm_num)

run_cmd recordBoundary "EXACT_VALUE_AND_FOUR_FIRST_JET_NORM_LIMITS"

private theorem pairing_L2 {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure V4} {f g : V4 → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ ∧
      (∫ x, inner ℝ (f x) (g x) ∂μ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
  have he : (fun x => inner ℝ ((hf.toLp f) x) ((hg.toLp g) x)) =ᵐ[μ]
      (fun x => inner ℝ (f x) (g x)) := by
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [hx,hy]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr he, ?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae he.symm

private theorem pairing_tends {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {μ : Measure V4} {f : V4 → F} (hf : MemLp f 2 μ)
    (g : ℕ → V4 → F) (hg : ∀ n, MemLp (g n) 2 μ) {g₀ : V4 → F} (h₀ : MemLp g₀ 2 μ)
    (ht : Tendsto (fun n => eLpNorm (g n - g₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, inner ℝ (f x) (g n x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (f x) (g₀ x) ∂μ)) := by
  have hL : Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (h₀.toLp g₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg g₀ h₀).mpr ht
  have hp : Continuous (fun v : Lp F 2 μ => inner ℝ (hf.toLp f) v) :=
    continuous_const.inner continuous_id
  rw [(pairing_L2 hf h₀).2]
  exact ((hp.tendsto (h₀.toLp g₀)).comp hL).congr fun n => (pairing_L2 hf (hg n)).2.symm

private theorem extend_test_identity {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {U : Set V4} {w dw : V4 → F} (hw : MemLp w 2 (volume.restrict U))
    (hdw : MemLp dw 2 (volume.restrict U)) (v : V4)
    (hAway : ∀ f : V4 → F, AxisTest (U \ normalAxis) f →
      (∫ x : V4, inner ℝ (dw x) (f x) ∂volume.restrict U) =
        -(∫ x : V4, inner ℝ (w x) (fderiv ℝ f x v) ∂volume.restrict U))
    (f : V4 → F) (hf : AxisTest U f) :
    Integrable (fun x => inner ℝ (dw x) (f x)) (volume.restrict U) ∧
    Integrable (fun x => inner ℝ (w x) (fderiv ℝ f x v)) (volume.restrict U) ∧
    (∫ x : V4, inner ℝ (dw x) (f x) ∂volume.restrict U) =
      -(∫ x : V4, inner ℝ (w x) (fderiv ℝ f x v) ∂volume.restrict U) := by
  have hLp : MemLp f 2 (volume.restrict U) := test_memLp hf
  have hDLp := test_fderiv_memLp (U := U) hf v
  refine ⟨(pairing_L2 hdw hLp).1,(pairing_L2 hw hDLp).1,?_⟩
  obtain ⟨hCut,hValue,hDerivative⟩ := cutoff_test_limits hf
  have hLeft := pairing_tends hdw (fun n => cutField n f)
    (fun n => test_memLp (hCut n)) hLp hValue
  have hRight := (pairing_tends hw (fun n x => fderiv ℝ (cutField n f) x v)
    (fun n => test_fderiv_memLp (hCut n) v) hDLp (hDerivative v)).neg
  exact tendsto_nhds_unique hLeft (hRight.congr fun n => (hAway _ (hCut n)).symm)

run_cmd recordBoundary "SAME_MEASURED_WEAK_TESTS_ON_THE_FULL_AXIS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_deleted_axis_does_not_change_the_measured_weak_first_chart_jets : literalOriginalJudgment.{u} := by

  change (volume : Measure V4) normalAxis = 0 ∧ _
  refine ⟨axis_volume_zero,?_⟩
  intro F _ _ _ U _hU
  dsimp only
  constructor
  · intro f hf
    obtain ⟨hCut,hValue,hDerivative⟩ := cutoff_test_limits (show AxisTest U f from hf)
    exact ⟨hCut,hValue,fun i => hDerivative (coordDir i)⟩
  · intro w dw hw hdw hAway i f hf
    exact extend_test_identity hw (hdw i) (coordDir i) (hAway i) f hf

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_deleted_axis_does_not_change_the_measured_weak_first_chart_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis
