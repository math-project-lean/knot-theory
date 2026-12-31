import KnotHolonomy.ProofExecution20261113.OriginalASDNormalWeakEquationTestsWithItsEntireActualAngularGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasItsActualMeasuredAngularFirstAndMixedGraphs

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseTestsOnItsCompactWeakTimeAngularGraph

universe u

open scoped Convolution

private abbrev timeVol : Measure ℝ := (volume : Measure ℝ)
private abbrev TimeLp (V : Type u) [NormedAddCommGroup V] := Lp (α := ℝ) V 2 timeVol

local instance {V : Type u} [TopologicalSpace V] : SecondCountableTopologyEither ℝ V :=
  secondCountableTopologyEither_of_left ℝ V

private lemma eLpNorm_add_le_real {E : Type*} [NormedAddCommGroup E] {ν : Measure ℝ}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {f g : ℝ → E}
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν) :
    eLpNorm (fun t => f t + g t) p ν ≤ eLpNorm f p ν + eLpNorm g p ν := by
  calc
    eLpNorm (fun t => f t + g t) p ν
        ≤ eLpNorm (fun t => ‖f t‖ + ‖g t‖) p ν := by
          refine eLpNorm_mono_ae (hf.add hg) (Eventually.of_forall fun t => ?_)
          rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact norm_add_le (f t) (g t)
    _ ≤ eLpNorm (fun t => ‖f t‖) p ν + eLpNorm (fun t => ‖g t‖) p ν :=
          eLpNorm_add_le (f := fun t => ‖f t‖) (g := fun t => ‖g t‖) hp1
    _ = eLpNorm f p ν + eLpNorm g p ν := by
          rw [eLpNorm_norm _ hf, eLpNorm_norm _ hg]

private lemma time_pair_integrable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {f g : ℝ → V} (hf : MemLp f 2 timeVol) (hg : MemLp g 2 timeVol) :
    Integrable (fun t => inner ℂ (f t) (g t)) timeVol :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (ae_of_all _ fun t => norm_inner_le_norm (f t) (g t))

private lemma time_inner_from_ae {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (g p : TimeLp V) {v : ℝ → V}
    (h : (fun t => p t) =ᵐ[timeVol] v) :
    inner ℂ g p = ∫ t, inner ℂ (g t) (v t) ∂timeVol := by
  change (∫ t, inner ℂ (g t) (p t) ∂timeVol) = _
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]

/-! ### Part 1: Finite Hilbert-basis projections -/

private def modeEval {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (j : ℕ) : V →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap

private lemma modeEval_apply {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (j : ℕ) (x : V) : modeEval b j x = b.repr x j := rfl

private def finiteModes {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (n : ℕ) : V →L[ℂ] V :=
  ∑ j ∈ Finset.range n, (modeEval b j).smulRight (b j)

private lemma finiteModes_apply {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (n : ℕ) (x : V) :
    finiteModes b n x = ∑ j ∈ Finset.range n, b.repr x j • b j := by
  simp only [finiteModes, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, modeEval_apply]

private lemma finiteModes_repr {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (n : ℕ) (x : V) (j : ℕ) :
    b.repr (finiteModes b n x) j = if j < n then b.repr x j else 0 := by
  rw [b.repr_apply_apply, finiteModes_apply, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  by_cases hj : j < n
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Ne.symm hkj]
    · intro h
      exact absurd (Finset.mem_range.mpr hj) h
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro k hk
    have hjk : j ≠ k := by
      intro h
      subst h
      exact hj (Finset.mem_range.mp hk)
    simp [hjk]

private lemma finiteModes_norm {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (b : HilbertBasis ℕ ℂ V) (n : ℕ) (x : V) : ‖finiteModes b n x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  have h : ‖finiteModes b n x‖ ^ 2 = ∑ j ∈ Finset.range n, ‖b.repr x j‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), finiteModes_apply, b.orthonormal.inner_sum]
    simp only [map_sum, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [h]
  simpa only [b.repr_apply_apply] using
    b.orthonormal.sum_inner_products_le (s := Finset.range n) x

private lemma finiteModes_tendsto {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (b : HilbertBasis ℕ ℂ V) (x : V) :
    Tendsto (fun n => finiteModes b n x) atTop (𝓝 x) := by
  simpa only [finiteModes_apply] using (b.hasSum_repr x).tendsto_sum_nat

private lemma tendsto_finiteModes_eLpNorm {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (b : HilbertBasis ℕ ℂ V) (z : TimeLp V) :
    Tendsto (fun n => eLpNorm (fun t => finiteModes b n (z t) - z t) 2 timeVol) atTop (𝓝 0) := by
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2Top : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := by norm_num
  have h2toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hMeas : ∀ n : ℕ, AEStronglyMeasurable (fun t => finiteModes b n (z t) - z t) timeVol :=
    fun n => ((Lp.memLp z).continuousLinearMap_comp (finiteModes b n)).aestronglyMeasurable.sub
      (Lp.aestronglyMeasurable z)
  have hEq : (fun n => eLpNorm (fun t => finiteModes b n (z t) - z t) 2 timeVol) =
      (fun n => (∫⁻ t, ‖finiteModes b n (z t) - z t‖ₑ ^ (2 : ℝ) ∂timeVol) ^ (1 / (2 : ℝ))) := by
    funext n
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h20 h2Top (hMeas n), h2toReal]
  rw [hEq]
  have hLintLim :
      Tendsto (fun n => ∫⁻ t, ‖finiteModes b n (z t) - z t‖ₑ ^ (2 : ℝ) ∂timeVol) atTop (𝓝 0) := by
    let bound : ℝ → ℝ := fun t => 4 * ‖z t‖ ^ 2
    have hZ2 : Integrable (fun t => ‖z t‖ ^ 2) timeVol := by
      have hmul : Integrable ((fun t => ‖z t‖) * (fun t => ‖z t‖)) timeVol :=
        (Lp.memLp z).norm.integrable_mul (Lp.memLp z).norm
      have heq : (fun t => ‖z t‖ ^ 2) = (fun t => ‖z t‖) * (fun t => ‖z t‖) := by
        funext t; exact sq ‖z t‖
      rwa [heq]
    have hBoundInt : Integrable bound timeVol := hZ2.const_mul 4
    have hLe : ∀ n : ℕ, ∀ᵐ t ∂timeVol,
        ‖‖finiteModes b n (z t) - z t‖ ^ 2‖ ≤ bound t := by
      intro n
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖finiteModes b n (z t) - z t‖ ≤ 2 * ‖z t‖ := by
        calc
          ‖finiteModes b n (z t) - z t‖
              ≤ ‖finiteModes b n (z t)‖ + ‖z t‖ := norm_sub_le _ _
          _ ≤ ‖z t‖ + ‖z t‖ := add_le_add (finiteModes_norm b n (z t)) le_rfl
          _ = 2 * ‖z t‖ := by ring
      calc
        ‖finiteModes b n (z t) - z t‖ ^ 2
            ≤ (2 * ‖z t‖) ^ 2 := by
              nlinarith [norm_nonneg (finiteModes b n (z t) - z t), norm_nonneg (z t)]
        _ = 4 * ‖z t‖ ^ 2 := by ring
    have hIntN : ∀ n : ℕ, Integrable (fun t => ‖finiteModes b n (z t) - z t‖ ^ 2) timeVol :=
      fun n => hBoundInt.mono' ((hMeas n).norm.pow 2) (hLe n)
    have hLintEq : (fun n => ∫⁻ t, ‖finiteModes b n (z t) - z t‖ₑ ^ (2 : ℝ) ∂timeVol) =
        (fun n => ENNReal.ofReal (∫ t, ‖finiteModes b n (z t) - z t‖ ^ 2 ∂timeVol)) := by
      funext n
      rw [ofReal_integral_eq_lintegral_ofReal (hIntN n) (Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun t => ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hLintEq]
    have hPt : ∀ᵐ t ∂timeVol,
        Tendsto (fun n => ‖finiteModes b n (z t) - z t‖ ^ 2) atTop (𝓝 0) := by
      refine Eventually.of_forall fun t => ?_
      have hSub : Tendsto (fun n => finiteModes b n (z t) - z t) atTop (𝓝 0) := by
        simpa using (finiteModes_tendsto b (z t)).sub (tendsto_const_nhds (x := z t))
      have hCont : Continuous (fun v : V => ‖v‖ ^ 2) := continuous_norm.pow 2
      simpa only [Function.comp_def, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using
        (hCont.tendsto 0).comp hSub
    have hM2 : ∀ n : ℕ, AEStronglyMeasurable (fun t => ‖finiteModes b n (z t) - z t‖ ^ 2) timeVol :=
      fun n => (hMeas n).norm.pow 2
    have hRealLim :
        Tendsto (fun n => ∫ t, ‖finiteModes b n (z t) - z t‖ ^ 2 ∂timeVol) atTop (𝓝 0) := by
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence bound hM2 hBoundInt hLe hPt
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hRealLim
  have hContHalf : Continuous (fun x : ℝ≥0∞ => x ^ (1 / (2 : ℝ))) :=
    ENNReal.continuous_rpow_const
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    (hContHalf.tendsto 0).comp hLintLim

/-! ### Part 2: 1D Mollification, Young's inequality, L² convergence, and weak derivatives -/

private def mollEps1 (r : ℝ) (n : ℕ) : ℝ := r / ((n : ℝ) + 2)

private lemma mollEps1_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < mollEps1 r n := by
  unfold mollEps1; positivity

private lemma mollEps1_lt {r : ℝ} (hr : 0 < r) (n : ℕ) : mollEps1 r n < r := by
  unfold mollEps1
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma tendsto_mollEps1 (r : ℝ) : Tendsto (mollEps1 r) atTop (𝓝 0) := by
  unfold mollEps1
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private def mollBump1 {r : ℝ} (hr : 0 < r) (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := mollEps1 r n / 2
  rOut := mollEps1 r n
  rIn_pos := half_pos (mollEps1_pos hr n)
  rIn_lt_rOut := half_lt_self (mollEps1_pos hr n)

private def mollify1 {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : ContDiffBump (0 : ℝ)) (h : ℝ → V) : ℝ → V :=
  h ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, timeVol] (φ.normed timeVol)

private lemma eLpNorm_mollify1_le {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : ContDiffBump (0 : ℝ)) {h : ℝ → V} (hh : MemLp h 2 timeVol) :
    eLpNorm (mollify1 φ h) 2 timeVol ≤ eLpNorm h 2 timeVol := by
  let ρ : ℝ → ℝ := φ.normed timeVol
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2Top : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := by norm_num
  have h2toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hρ_meas : AEStronglyMeasurable ρ timeVol := φ.continuous_normed.aestronglyMeasurable
  have hConvMeas : AEStronglyMeasurable (mollify1 φ h) timeVol :=
    hh.aestronglyMeasurable.convolution _ hρ_meas
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h20 h2Top hConvMeas,
      eLpNorm_eq_lintegral_rpow_enorm_toReal h20 h2Top hh.aestronglyMeasurable, h2toReal]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hConj : Real.HolderConjugate (2 : ℝ) (2 : ℝ) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hρ_int : ∫⁻ z, ENNReal.ofReal (ρ z) ∂timeVol = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
      (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]
  have hPt : ∀ t : ℝ,
      ‖mollify1 φ h t‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (t - z)‖ₑ ^ (2 : ℝ) ∂timeVol := by
    intro t
    have hSwap : mollify1 φ h t = ∫ z, ρ z • h (t - z) ∂timeVol := by
      unfold mollify1
      rw [convolution_eq_swap]
      rfl
    rw [hSwap]
    have h1 : ‖∫ z, ρ z • h (t - z) ∂timeVol‖ₑ ≤
        ∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (t - z)‖ₑ ∂timeVol := by
      calc
        ‖∫ z, ρ z • h (t - z) ∂timeVol‖ₑ ≤ ∫⁻ z, ‖ρ z • h (t - z)‖ₑ ∂timeVol :=
          enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (t - z)‖ₑ ∂timeVol := by
          refine lintegral_congr fun z => ?_
          rw [enorm_smul, Real.enorm_eq_ofReal (φ.nonneg_normed z)]
    have hSubMeas : AEMeasurable (fun z => ‖h (t - z)‖ₑ) timeVol :=
      (hh.aestronglyMeasurable.comp_measurePreserving
        (Measure.measurePreserving_sub_left timeVol t)).enorm
    have hRhoAEM : AEMeasurable (fun z => ENNReal.ofReal (ρ z)) timeVol :=
      (φ.continuous_normed.measurable.ennreal_ofReal).aemeasurable
    have hHold :
        ∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (t - z)‖ₑ ∂timeVol ≤
          (∫⁻ z, ENNReal.ofReal (ρ z) ∂timeVol) ^ (1 / (2 : ℝ)) *
          (∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (t - z)‖ₑ ^ (2 : ℝ) ∂timeVol) ^ (1 / (2 : ℝ)) := by
      have hSplit : ∀ z,
          ENNReal.ofReal (ρ z) * ‖h (t - z)‖ₑ =
            (ENNReal.ofReal (ρ z) ^ (1 / (2 : ℝ))) *
            (ENNReal.ofReal (ρ z) ^ (1 / (2 : ℝ)) * ‖h (t - z)‖ₑ) := by
        intro z
        rw [← mul_assoc]
        congr 1
        rw [← ENNReal.rpow_add_of_nonneg (1 / (2 : ℝ)) (1 / (2 : ℝ)) (by norm_num) (by norm_num)]
        norm_num
      simp_rw [hSplit]
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq timeVol hConj
        (hRhoAEM.pow_const (1 / (2 : ℝ)))
        ((hRhoAEM.pow_const (1 / (2 : ℝ))).mul hSubMeas)
      refine hH.trans_eq ?_
      congr 1
      · congr 1
        refine lintegral_congr fun z => ?_
        rw [← ENNReal.rpow_mul]; norm_num
      · congr 1
        refine lintegral_congr fun z => ?_
        rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num
    rw [hρ_int, ENNReal.one_rpow, one_mul] at hHold
    calc
      ‖∫ z, ρ z • h (t - z) ∂timeVol‖ₑ ^ (2 : ℝ)
          ≤ ((∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (t - z)‖ₑ ^ (2 : ℝ) ∂timeVol) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow (h1.trans hHold) (by norm_num)
      _ = ∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (t - z)‖ₑ ^ (2 : ℝ) ∂timeVol := by
            rw [← ENNReal.rpow_mul]; norm_num
  have hProdAEM : AEMeasurable
      (Function.uncurry fun t z => ENNReal.ofReal (ρ z) * ‖h (t - z)‖ₑ ^ (2 : ℝ))
      (timeVol.prod timeVol) := by
    have h1 : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (ρ q.2)) (timeVol.prod timeVol) :=
      (φ.continuous_normed.comp continuous_snd).measurable.ennreal_ofReal.aemeasurable
    have h2 : AEMeasurable (fun q : ℝ × ℝ => ‖h (q.1 - q.2)‖ₑ ^ (2 : ℝ)) (timeVol.prod timeVol) :=
      ((hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant timeVol timeVol)).enorm).pow_const (2 : ℝ)
    exact h1.mul h2
  calc
    ∫⁻ t, ‖mollify1 φ h t‖ₑ ^ (2 : ℝ) ∂timeVol
        ≤ ∫⁻ t, ∫⁻ z, ENNReal.ofReal (ρ z) * ‖h (t - z)‖ₑ ^ (2 : ℝ) ∂timeVol ∂timeVol :=
          lintegral_mono hPt
    _ = ∫⁻ z, ∫⁻ t, ENNReal.ofReal (ρ z) * ‖h (t - z)‖ₑ ^ (2 : ℝ) ∂timeVol ∂timeVol :=
          lintegral_lintegral_swap hProdAEM
    _ = ∫⁻ z, ENNReal.ofReal (ρ z) * ∫⁻ t, ‖h (t - z)‖ₑ ^ (2 : ℝ) ∂timeVol ∂timeVol := by
          refine lintegral_congr fun z => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∫⁻ z, ENNReal.ofReal (ρ z) * ∫⁻ t, ‖h t‖ₑ ^ (2 : ℝ) ∂timeVol ∂timeVol := by
          refine lintegral_congr fun z => ?_
          congr 1
          exact lintegral_sub_right_eq_self (fun y => ‖h y‖ₑ ^ (2 : ℝ)) z
    _ = (∫⁻ z, ENNReal.ofReal (ρ z) ∂timeVol) * ∫⁻ t, ‖h t‖ₑ ^ (2 : ℝ) ∂timeVol :=
          lintegral_mul_const' _ _
            (by
              have hlt := hh.eLpNorm_lt_top
              rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h20 h2Top hh.aestronglyMeasurable,
                h2toReal] at hlt
              exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hlt |>.ne)
    _ = ∫⁻ t, ‖h t‖ₑ ^ (2 : ℝ) ∂timeVol := by rw [hρ_int, one_mul]

private lemma tendsto_mollify1_eLpNorm {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {r : ℝ} (hr : 0 < r) {h : ℝ → V} (hh : MemLp h 2 timeVol) :
    Tendsto (fun n => eLpNorm (fun t => mollify1 (mollBump1 hr n) h t - h t) 2 timeVol)
      atTop (𝓝 0) := by
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2Top : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := by norm_num
  have h2toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  let δ : ℝ≥0∞ := min (ε / 4) 1
  have hδ_pos : 0 < δ := lt_min (ENNReal.div_pos hε.ne' (by simp)) zero_lt_one
  have hδ_ne_top : δ ≠ (∞ : ℝ≥0∞) := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  obtain ⟨k, hk_supp, hk_close, hk_cont, hk_memLp⟩ :=
    hh.exists_hasCompactSupport_eLpNorm_sub_le h2Top hδ_pos.ne'
  obtain ⟨R₀, hR₀⟩ := hk_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max 1 R₀
  have hk_zero_out : ∀ y : ℝ, R < ‖y‖ → k y = 0 := by
    intro y hy
    by_contra hne
    have hcb := hR₀ (subset_tsupport k hne)
    simp only [Metric.mem_closedBall, dist_zero_right] at hcb
    linarith [le_max_right (1 : ℝ) R₀]
  let S : Set ℝ := Metric.closedBall (0 : ℝ) (R + r)
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hS_fin : timeVol S < (∞ : ℝ≥0∞) := measure_closedBall_lt_top
  have hS_pow_ne_top : (timeVol S) ^ (1 / (2 : ℝ)) ≠ (∞ : ℝ≥0∞) :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS_fin.ne).ne
  have hk_uc : UniformContinuous k := hk_supp.uniformContinuous_of_continuous hk_cont
  let Mvol : ℝ := ((timeVol S) ^ (1 / (2 : ℝ))).toReal + 1
  have hMvol_pos : 0 < Mvol := by positivity
  let η : ℝ := (δ.toReal / 2) / Mvol
  have hδ_toReal_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ_pos.ne' hδ_ne_top
  have hη_pos : 0 < η := div_pos (half_pos hδ_toReal_pos) hMvol_pos
  obtain ⟨τ, hτ_pos, hτ⟩ := Metric.uniformContinuous_iff.mp hk_uc η hη_pos
  have hEv : ∀ᶠ n : ℕ in atTop, mollEps1 r n < τ :=
    (tendsto_mollEps1 r).eventually (gt_mem_nhds hτ_pos)
  rw [Filter.eventually_atTop] at hEv
  obtain ⟨N, hN⟩ := hEv
  refine ⟨N, fun n hn => ?_⟩
  let φ := mollBump1 hr n
  let ρ := φ.normed timeVol
  have hTerm1 : eLpNorm (mollify1 φ (fun y => h y - k y)) 2 timeVol ≤ δ :=
    (eLpNorm_mollify1_le φ (hh.sub hk_memLp)).trans hk_close
  have hM2_pre : AEStronglyMeasurable (fun t => mollify1 φ k t - k t) timeVol :=
    (hk_memLp.aestronglyMeasurable.convolution _ φ.continuous_normed.aestronglyMeasurable).sub
      hk_memLp.aestronglyMeasurable
  have hTerm2 : eLpNorm (fun t => mollify1 φ k t - k t) 2 timeVol ≤ δ := by
    have hPt : ∀ t : ℝ, ‖mollify1 φ k t - k t‖ ≤ ‖S.indicator (fun _ => η) t‖ := by
      intro t
      have hSwap : mollify1 φ k t = ∫ z, ρ z • k (t - z) ∂timeVol := by
        unfold mollify1
        rw [convolution_eq_swap]
        rfl
      by_cases htS : t ∈ S
      · rw [Set.indicator_of_mem htS, Real.norm_of_nonneg hη_pos.le, hSwap]
        have hkt : k t = ∫ z, ρ z • k t ∂timeVol := by
          rw [integral_smul_const, φ.integral_normed, one_smul]
        have hInt1 : Integrable (fun z => ρ z • k (t - z)) timeVol :=
          (φ.continuous_normed.smul (hk_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
            φ.hasCompactSupport_normed.smul_right
        have hInt2 : Integrable (fun z => ρ z • k t) timeVol :=
          φ.integrable_normed.smul_const (k t)
        conv_lhs => rw [hkt]
        rw [← integral_sub hInt1 hInt2]
        have hBound : ∀ z : ℝ, ‖ρ z • k (t - z) - ρ z • k t‖ ≤ ρ z * η := by
          intro z
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed z)]
          by_cases hz : z ∈ Function.support ρ
          · rw [φ.support_normed_eq] at hz
            have hz_norm : ‖z‖ < mollEps1 r n := by simpa [φ, mollBump1] using hz
            have hdist : dist (t - z) t < τ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hz_norm.trans (hN n hn)
            have hkd : ‖k (t - z) - k t‖ < η := by
              rw [← dist_eq_norm]
              exact hτ hdist
            exact mul_le_mul_of_nonneg_left hkd.le (φ.nonneg_normed z)
          · have hz0 : φ.normed timeVol z = 0 := Function.notMem_support.mp hz
            dsimp only [ρ]
            rw [hz0, zero_mul, zero_mul]
        calc
          ‖∫ z, (ρ z • k (t - z) - ρ z • k t) ∂timeVol‖
              ≤ ∫ z, ‖ρ z • k (t - z) - ρ z • k t‖ ∂timeVol := norm_integral_le_integral_norm _
          _ ≤ ∫ z, ρ z * η ∂timeVol :=
                integral_mono (hInt1.sub hInt2).norm (φ.integrable_normed.mul_const η) hBound
          _ = η := by rw [integral_mul_const, φ.integral_normed, one_mul]
      · rw [Set.indicator_of_notMem htS, norm_zero, hSwap]
        have ht_gt : R + r < ‖t‖ := by
          simp only [S, Metric.mem_closedBall, dist_zero_right, not_le] at htS
          exact htS
        have hkt0 : k t = 0 := hk_zero_out t (by linarith)
        have hInt0 : (∫ z, ρ z • k (t - z) ∂timeVol) = 0 := by
          refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
          change ρ z • k (t - z) = 0
          by_cases hz : z ∈ Function.support ρ
          · rw [φ.support_normed_eq] at hz
            have hz_norm : ‖z‖ < mollEps1 r n := by simpa [φ, mollBump1] using hz
            have htz : R < ‖t - z‖ := by
              have htri : ‖t‖ ≤ ‖t - z‖ + ‖z‖ := by simpa using norm_le_norm_sub_add t z
              linarith [mollEps1_lt hr n]
            rw [hk_zero_out _ htz, smul_zero]
          · rw [Function.notMem_support.mp hz, zero_smul]
        rw [hInt0, hkt0, sub_zero, norm_zero]
    calc
      eLpNorm (fun t => mollify1 φ k t - k t) 2 timeVol
          ≤ eLpNorm (S.indicator (fun _ : ℝ => η)) 2 timeVol :=
            eLpNorm_mono_ae hM2_pre (Eventually.of_forall hPt)
      _ = ENNReal.ofReal η * (timeVol S) ^ (1 / (2 : ℝ)) := by
            rw [eLpNorm_indicator_const hS_meas.nullMeasurableSet h20 h2Top, h2toReal,
              Real.enorm_eq_ofReal hη_pos.le, mul_comm]
      _ ≤ δ := by
            have h1 : ENNReal.ofReal η * (timeVol S) ^ (1 / (2 : ℝ)) =
                ENNReal.ofReal (η * ((timeVol S) ^ (1 / (2 : ℝ))).toReal) := by
              rw [ENNReal.ofReal_mul hη_pos.le, ENNReal.ofReal_toReal hS_pow_ne_top]
            rw [h1, ← ENNReal.ofReal_toReal hδ_ne_top]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : ((timeVol S) ^ (1 / (2 : ℝ))).toReal ≤ Mvol := by dsimp [Mvol]; linarith
            calc
              η * ((timeVol S) ^ (1 / (2 : ℝ))).toReal
                  ≤ η * Mvol := mul_le_mul_of_nonneg_left hle hη_pos.le
              _ = δ.toReal / 2 := div_mul_cancel₀ _ hMvol_pos.ne'
              _ ≤ δ.toReal := half_le_self hδ_toReal_pos.le
  have hConvSub : ∀ t : ℝ,
      mollify1 φ h t - mollify1 φ k t = mollify1 φ (fun y => h y - k y) t := by
    intro t
    have hExH : ConvolutionExistsAt h ρ t (ContinuousLinearMap.lsmul ℝ ℝ).flip timeVol :=
      φ.hasCompactSupport_normed.convolutionExists_right _
        (hh.locallyIntegrable h12) φ.continuous_normed t
    have hExK : ConvolutionExistsAt k ρ t (ContinuousLinearMap.lsmul ℝ ℝ).flip timeVol :=
      φ.hasCompactSupport_normed.convolutionExists_right _
        (hk_memLp.locallyIntegrable h12) φ.continuous_normed t
    unfold mollify1
    rw [convolution_def, convolution_def, convolution_def, ← integral_sub hExH hExK]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [ρ]
    simp [smul_sub]
  have hDecomp :
      (fun t => mollify1 φ h t - h t) =
      (fun t => mollify1 φ (fun y => h y - k y) t + (mollify1 φ k t - k t) + (k t - h t)) := by
    funext t
    rw [← hConvSub t]
    abel
  have hM1 : AEStronglyMeasurable (mollify1 φ (fun y => h y - k y)) timeVol :=
    (hh.sub hk_memLp).aestronglyMeasurable.convolution _ φ.continuous_normed.aestronglyMeasurable
  have hM3 : AEStronglyMeasurable (fun t => k t - h t) timeVol :=
    hk_memLp.aestronglyMeasurable.sub hh.aestronglyMeasurable
  have hTerm3 : eLpNorm (fun t => k t - h t) 2 timeVol ≤ δ := by
    have hEq : (fun t => k t - h t) = -(h - k) := by funext t; simp
    rw [hEq, eLpNorm_neg]
    exact hk_close
  rw [hDecomp]
  calc
    eLpNorm (fun t => mollify1 φ (fun y => h y - k y) t + (mollify1 φ k t - k t) + (k t - h t))
        2 timeVol
        ≤ eLpNorm (fun t => mollify1 φ (fun y => h y - k y) t + (mollify1 φ k t - k t)) 2 timeVol +
          eLpNorm (fun t => k t - h t) 2 timeVol :=
            eLpNorm_add_le_real h12 (hM1.add hM2_pre) hM3
    _ ≤ (eLpNorm (mollify1 φ (fun y => h y - k y)) 2 timeVol +
          eLpNorm (fun t => mollify1 φ k t - k t) 2 timeVol) +
          eLpNorm (fun t => k t - h t) 2 timeVol :=
          add_le_add (eLpNorm_add_le_real h12 hM1 hM2_pre) le_rfl
    _ ≤ (δ + δ) + δ := add_le_add (add_le_add hTerm1 hTerm2) hTerm3
    _ = 3 * δ := by ring
    _ ≤ 3 * (ε / 4) := mul_le_mul_of_nonneg_left (min_le_left _ _) bot_le
    _ ≤ ε := by
          have h1 : (3 : ℝ≥0∞) * (ε / 4) ≤ 4 * (ε / 4) :=
            mul_le_mul_of_nonneg_right (by norm_num) bot_le
          exact h1.trans ENNReal.mul_div_le

private lemma mollify1_support_Icc {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {lo hi r : ℝ} (hr : 0 < r) (n : ℕ) {h : ℝ → V}
    (hZero : ∀ s : ℝ, s ∉ Set.Icc lo hi → h s = 0) :
    tsupport (mollify1 (mollBump1 hr n) h) ⊆ Set.Icc (lo - r) (hi + r) ∧
      HasCompactSupport (mollify1 (mollBump1 hr n) h) := by
  let φ := mollBump1 hr n
  let ρ := φ.normed timeVol
  have hSuppSub : Function.support (mollify1 φ h) ⊆ Set.Icc (lo - r) (hi + r) := by
    intro t ht
    by_contra hnot
    apply ht
    change (∫ s : ℝ, ρ (t - s) • h s ∂timeVol) = 0
    refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
    change ρ (t - s) • h s = 0
    by_cases hs : s ∈ Set.Icc lo hi
    · have hnotin : t - s ∉ Function.support ρ := by
        rw [φ.support_normed_eq]
        simp only [φ, mollBump1, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
        have hlt : mollEps1 r n < r := mollEps1_lt hr n
        simp only [Set.mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with hlo | hhi
        · have : r < s - t := by linarith [hs.1]
          rw [abs_of_neg (by linarith)]
          linarith
        · have : r < t - s := by linarith [hs.2]
          rw [abs_of_pos (by linarith)]
          linarith
      rw [Function.notMem_support.mp hnotin, zero_smul]
    · rw [hZero s hs, smul_zero]
  exact ⟨closure_minimal hSuppSub isClosed_Icc,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hSuppSub⟩

private lemma deriv_mollify1_finiteModes {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (b : HilbertBasis ℕ ℂ V)
    {r : ℝ} (hr : 0 < r) (n : ℕ) {u u' : TimeLp V}
    (hWeak : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      (∫ s : ℝ, χ s • u' s ∂timeVol) = -(∫ s : ℝ, deriv χ s • u s ∂timeVol))
    {u0 u0' : ℝ → V} (hu0_ae : u0 =ᵐ[timeVol] u) (hu0'_ae : u0' =ᵐ[timeVol] u')
    (hu0_int : Integrable u0 timeVol) :
    deriv (mollify1 (mollBump1 hr n) (fun s => finiteModes b n (u0 s))) =
      mollify1 (mollBump1 hr n) (fun s => finiteModes b n (u0' s)) := by
  let φ := mollBump1 hr n
  let ρ := φ.normed timeVol
  let A : V →L[ℝ] V := (finiteModes b n).restrictScalars ℝ
  have hAu0_int : Integrable (fun s => A (u0 s)) timeVol := A.integrable_comp hu0_int
  funext t
  have hFD := (φ.hasCompactSupport_normed (μ := timeVol)).hasFDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ).flip hAu0_int.locallyIntegrable
    (φ.contDiff_normed (μ := timeVol) (n := (1 : ℕ∞))) t
  have hDerivEq : deriv (mollify1 φ (fun s => A (u0 s))) t =
      ∫ s : ℝ, (deriv ρ (t - s)) • A (u0 s) ∂timeVol := by
    rw [← fderiv_apply_one_eq_deriv]
    have hfd : fderiv ℝ (mollify1 φ (fun s => A (u0 s))) t 1 =
        (((fun s => A (u0 s)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip.precompR ℝ, timeVol]
          (fderiv ℝ ρ)) t) 1 := by
      unfold mollify1
      rw [hFD.fderiv]
    rw [hfd, convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ).flip
      hAu0_int.locallyIntegrable ((φ.hasCompactSupport_normed (μ := timeVol)).fderiv ℝ)
      ((φ.contDiff_normed (μ := timeVol) (n := (1 : ℕ∞))).continuous_fderiv one_ne_zero)
      t (1 : ℝ)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change (fderiv ℝ ρ (t - s) 1) • A (u0 s) = _
    rw [fderiv_apply_one_eq_deriv]
  change deriv (mollify1 φ (fun s => A (u0 s))) t =
    ∫ s : ℝ, ρ (t - s) • A (u0' s) ∂timeVol
  rw [hDerivEq]
  let χ : ℝ → ℝ := fun s => ρ (t - s)
  have hχ_cd : ContDiff ℝ ∞ χ := φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hχ_supp : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall t (mollEps1 r n)) ?_
    intro s hs
    have hmem : t - s ∈ Function.support ρ := hs
    rw [φ.support_normed_eq] at hmem
    have hlt : ‖t - s‖ < mollEps1 r n := by simpa [φ, mollBump1] using hmem
    simp only [Metric.mem_closedBall, dist_eq_norm]
    rw [← norm_neg, neg_sub]
    exact hlt.le
  have hdχ : ∀ s : ℝ, deriv χ s = -deriv ρ (t - s) := by
    intro s
    have hsub : HasDerivAt (fun y : ℝ => t - y) (-1) s :=
      (hasDerivAt_id s).const_sub t
    have hρd : HasDerivAt ρ (deriv ρ (t - s)) (t - s) :=
      ((φ.contDiff_normed (μ := timeVol) (n := (1 : ℕ∞))).differentiable one_ne_zero _).hasDerivAt
    have hcomp : HasDerivAt χ (deriv ρ (t - s) * (-1)) s := hρd.comp s hsub
    rw [hcomp.deriv]
    ring
  have hχ_Lp : MemLp χ 2 timeVol := hχ_cd.continuous.memLp_of_hasCompactSupport hχ_supp
  have hdχ_Lp : MemLp (deriv χ) 2 timeVol :=
    (hχ_cd.continuous_deriv (by simp)).memLp_of_hasCompactSupport hχ_supp.deriv
  have hIntU' : Integrable (fun s => χ s • u' s) timeVol :=
    memLp_one_iff_integrable.mp (hχ_Lp.smul (Lp.memLp u'))
  have hIntU : Integrable (fun s => deriv χ s • u s) timeVol :=
    memLp_one_iff_integrable.mp (hdχ_Lp.smul (Lp.memLp u))
  have hApplied := congrArg A (hWeak χ hχ_cd hχ_supp)
  rw [map_neg, ← A.integral_comp_comm hIntU', ← A.integral_comp_comm hIntU] at hApplied
  have hLHS : (∫ s : ℝ, A (χ s • u' s) ∂timeVol) = ∫ s : ℝ, ρ (t - s) • A (u0' s) ∂timeVol := by
    refine integral_congr_ae ?_
    filter_upwards [hu0'_ae] with s hs
    rw [map_smul, hs]
  have hRHS : -(∫ s : ℝ, A (deriv χ s • u s) ∂timeVol) =
      ∫ s : ℝ, (deriv ρ (t - s)) • A (u0 s) ∂timeVol := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hu0_ae] with s hs
    rw [map_smul, hdχ s, neg_smul, neg_neg, hs]
  rw [← hLHS, ← hRHS, hApplied]

private lemma tendsto_finiteModes_mollify1_eLpNorm {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (b : HilbertBasis ℕ ℂ V)
    {r : ℝ} (hr : 0 < r) (z : TimeLp V) {z0 : ℝ → V} (hz0 : z0 =ᵐ[timeVol] z) :
    Tendsto (fun n => eLpNorm
      (fun t => mollify1 (mollBump1 hr n) (fun s => finiteModes b n (z0 s)) t - z t) 2 timeVol)
      atTop (𝓝 0) := by
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hModLim := tendsto_finiteModes_eLpNorm b z
  have hMolLim := tendsto_mollify1_eLpNorm hr (Lp.memLp z)
  have hSumLim : Tendsto (fun n =>
      eLpNorm (fun t => finiteModes b n (z t) - z t) 2 timeVol +
      eLpNorm (fun t => mollify1 (mollBump1 hr n) (fun s => z s) t - z t) 2 timeVol)
      atTop (𝓝 0) := by
    simpa using hModLim.add hMolLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSumLim (fun _ => bot_le)
    fun n => ?_
  let φ := mollBump1 hr n
  let ρ := φ.normed timeVol
  have hConvEq : ∀ t : ℝ,
      mollify1 φ (fun s => finiteModes b n (z0 s)) t =
        mollify1 φ (fun s => finiteModes b n (z s)) t := by
    intro t
    refine integral_congr_ae ?_
    filter_upwards [hz0] with s hs
    rw [hs]
  have hConvSub : ∀ t : ℝ,
      mollify1 φ (fun s => finiteModes b n (z s)) t - mollify1 φ (fun s => z s) t =
        mollify1 φ (fun s => finiteModes b n (z s) - z s) t := by
    intro t
    have hP_mem : MemLp (fun s => finiteModes b n (z s)) 2 timeVol :=
      (Lp.memLp z).continuousLinearMap_comp (finiteModes b n)
    have hEx1 : ConvolutionExistsAt (fun s => finiteModes b n (z s)) ρ t
        (ContinuousLinearMap.lsmul ℝ ℝ).flip timeVol :=
      φ.hasCompactSupport_normed.convolutionExists_right _
        (hP_mem.locallyIntegrable h12) φ.continuous_normed t
    have hEx2 : ConvolutionExistsAt (fun s => z s) ρ t
        (ContinuousLinearMap.lsmul ℝ ℝ).flip timeVol :=
      φ.hasCompactSupport_normed.convolutionExists_right _
        ((Lp.memLp z).locallyIntegrable h12) φ.continuous_normed t
    unfold mollify1
    rw [convolution_def, convolution_def, convolution_def, ← integral_sub hEx1 hEx2]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only [ρ]
    simp [smul_sub]
  have hDecomp :
      (fun t => mollify1 φ (fun s => finiteModes b n (z0 s)) t - z t) =
      (fun t => mollify1 φ (fun s => finiteModes b n (z s) - z s) t +
        (mollify1 φ (fun s => z s) t - z t)) := by
    funext t
    rw [hConvEq t, ← hConvSub t]
    abel
  have hDiffMem : MemLp (fun s => finiteModes b n (z s) - z s) 2 timeVol :=
    ((Lp.memLp z).continuousLinearMap_comp (finiteModes b n)).sub (Lp.memLp z)
  have hM1 : AEStronglyMeasurable (mollify1 φ (fun s => finiteModes b n (z s) - z s)) timeVol :=
    hDiffMem.aestronglyMeasurable.convolution _ φ.continuous_normed.aestronglyMeasurable
  have hM2 : AEStronglyMeasurable (fun t => mollify1 φ (fun s => z s) t - z t) timeVol :=
    ((Lp.aestronglyMeasurable z).convolution _ φ.continuous_normed.aestronglyMeasurable).sub
      (Lp.aestronglyMeasurable z)
  rw [hDecomp]
  exact (eLpNorm_add_le_real h12 hM1 hM2).trans
    (add_le_add (eLpNorm_mollify1_le φ hDiffMem) le_rfl)

private lemma memLp_mollify1_finiteModes {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (b : HilbertBasis ℕ ℂ V)
    {r : ℝ} (hr : 0 < r) (n : ℕ) {z : TimeLp V} {z0 : ℝ → V} (hz0 : z0 =ᵐ[timeVol] z) :
    MemLp (mollify1 (mollBump1 hr n) (fun s => finiteModes b n (z0 s))) 2 timeVol := by
  have hz0_mem : MemLp (fun s => finiteModes b n (z0 s)) 2 timeVol :=
    ((Lp.memLp z).ae_eq hz0.symm).continuousLinearMap_comp (finiteModes b n)
  exact lt_of_le_of_lt (eLpNorm_mollify1_le (mollBump1 hr n) hz0_mem) hz0_mem.eLpNorm_lt_top

private lemma tendsto_toLp_of_eLpNorm {V : Type u} [NormedAddCommGroup V]
    {f : ℕ → ℝ → V} (hf : ∀ n, MemLp (f n) 2 timeVol) (z : TimeLp V)
    (hLim : Tendsto (fun n => eLpNorm (fun t => f n t - z t) 2 timeVol) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 z) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hEq : (fun n => eLpNorm (((hf n).toLp (f n) : ℝ → V) - (z : ℝ → V)) 2 timeVol) =
      (fun n => eLpNorm (fun t => f n t - z t) 2 timeVol) := by
    funext n
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hf n).coeFn_toLp] with t ht
    simp [ht]
  rwa [hEq]

private lemma integrable_indicator_Icc {V : Type u} [NormedAddCommGroup V]
    (lo hi : ℝ) (z : TimeLp V) :
    Integrable ((Set.Icc lo hi).indicator z) timeVol := by
  rw [integrable_indicator_iff measurableSet_Icc]
  have : IsFiniteMeasure (timeVol.restrict (Set.Icc lo hi)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  exact ((Lp.memLp z).restrict (Set.Icc lo hi)).integrable one_le_two

private lemma mollify1_finiteModes_graph {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (b : HilbertBasis ℕ ℂ V)
    (freq : Bool → ℕ → ℝ) (e : Bool) (TB : V →ₗ.[ℂ] V)
    (hTB : ∀ x y, (x, y) ∈ TB.graph ↔
      ∀ j : ℕ, b.repr y j = ((freq e j : ℂ) ^ 2) * b.repr x j)
    {r : ℝ} (hr : 0 < r) (n : ℕ)
    {x w : TimeLp V} (hGraph : ∀ᵐ s ∂timeVol, (x s, w s) ∈ TB.graph)
    {x0 w0 : ℝ → V} (hx0_ae : x0 =ᵐ[timeVol] x) (hw0_ae : w0 =ᵐ[timeVol] w)
    (hx0_int : Integrable x0 timeVol) (hw0_int : Integrable w0 timeVol) (t : ℝ) :
    (mollify1 (mollBump1 hr n) (fun s => finiteModes b n (x0 s)) t,
      mollify1 (mollBump1 hr n) (fun s => finiteModes b n (w0 s)) t) ∈ TB.graph := by
  rw [hTB]
  intro j
  let φ := mollBump1 hr n
  let ρ := φ.normed timeVol
  let Ej : V →L[ℝ] ℂ := (modeEval b j).restrictScalars ℝ
  have hExX : Integrable (fun s => ρ (t - s) • finiteModes b n (x0 s)) timeVol :=
    φ.hasCompactSupport_normed.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (((finiteModes b n).restrictScalars ℝ).integrable_comp hx0_int).locallyIntegrable
      φ.continuous_normed t
  have hExW : Integrable (fun s => ρ (t - s) • finiteModes b n (w0 s)) timeVol :=
    φ.hasCompactSupport_normed.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
      (((finiteModes b n).restrictScalars ℝ).integrable_comp hw0_int).locallyIntegrable
      φ.continuous_normed t
  change Ej (∫ s : ℝ, ρ (t - s) • finiteModes b n (w0 s) ∂timeVol) =
    ((freq e j : ℂ) ^ 2) * Ej (∫ s : ℝ, ρ (t - s) • finiteModes b n (x0 s) ∂timeVol)
  rw [← Ej.integral_comp_comm hExW, ← Ej.integral_comp_comm hExX, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hGraph, hx0_ae, hw0_ae] with s hs hx hw
  rw [map_smul, map_smul]
  change (ρ (t - s) : ℂ) * b.repr (finiteModes b n (w0 s)) j =
    ((freq e j : ℂ) ^ 2) * ((ρ (t - s) : ℂ) * b.repr (finiteModes b n (x0 s)) j)
  rw [finiteModes_repr, finiteModes_repr]
  by_cases hj : j < n
  · simp only [hj, ↓reduceIte]
    rw [hx, hw, (hTB _ _).mp hs j]
    ring
  · simp only [hj, ↓reduceIte, mul_zero]

/-! ### Part 3: Main public theorem -/

theorem same_weighted_normal_inverse_tests_on_the_compact_weak_time_angular_graph :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (TB : V →ₗ.[ℂ] V),
    (∀ x y, (x,y) ∈ TB.graph ↔
      ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
    (∀ j : ℕ, 0 ≤ freq e j) →
    let dt := (volume : Measure ℝ);
    let L := Lp (α := ℝ) V 2 dt;
    let F := scalarFourierModes b;
    let q := normalWeight freq e;
    let τ := normalTimeFrequency;
    let ang := fun a : ℝ × ℕ => freq e a.2;
    ∀ (δ : ℝ) (T0 Tt Ttt Tww B : L →L[ℂ] L),
      (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) →
      (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
        fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (B f) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
      let κ := normalShift δ e;
      let Weak := fun (x y : L) =>
        ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
          (∫ t : ℝ, η t • y t ∂dt) = -(∫ t : ℝ, deriv η t • x t ∂dt);
      ∀ (lo hi : ℝ), lo < hi →
        ∀ (x xt xtt w : L), Weak x xt → Weak xt xtt →
          (∀ᵐ t ∂dt, (x t,w t) ∈ TB.graph) →
          (∀ᵐ t ∂dt, t ∉ Set.Icc lo hi → x t = 0 ∧ xt t = 0 ∧ xtt t = 0 ∧ w t = 0) →
          (∀ r : ℝ, 0 < r →
            ∃ (ψ η : ℕ → ℝ → V) (a at₁ at₂ b' : ℕ → L),
              (∀ n, ContDiff ℝ ∞ (ψ n) ∧ ContDiff ℝ ∞ (η n) ∧
                HasCompactSupport (ψ n) ∧ HasCompactSupport (η n) ∧
                tsupport (ψ n) ⊆ Set.Icc (lo-r) (hi+r) ∧
                tsupport (η n) ⊆ Set.Icc (lo-r) (hi+r) ∧
                (∀ t, (ψ n t,η n t) ∈ TB.graph) ∧
                (fun t : ℝ => a n t) =ᵐ[dt] ψ n ∧
                (fun t : ℝ => at₁ n t) =ᵐ[dt] deriv (ψ n) ∧
                (fun t : ℝ => at₂ n t) =ᵐ[dt] deriv (deriv (ψ n)) ∧
                (fun t : ℝ => b' n t) =ᵐ[dt] η n) ∧
              Tendsto a atTop (𝓝 x) ∧ Tendsto at₁ atTop (𝓝 xt) ∧
                Tendsto at₂ atTop (𝓝 xtt) ∧ Tendsto b' atTop (𝓝 w)) ∧
          ∀ f : L,
            let adjTest := w - xtt + ((2 * κ : ℝ) : ℂ) • xt - ((κ ^ 2 : ℝ) : ℂ) • x;
            Integrable (fun t => inner ℂ (B f t) (x t)) dt ∧
            Integrable (fun t => inner ℂ (T0 f t) (adjTest t)) dt ∧
            (∫ t : ℝ, inner ℂ (B f t) (x t) ∂dt) =
              ∫ t : ℝ, inner ℂ (T0 f t) (adjTest t) ∂dt := by
  intro V _ _ _ b freq e TB hTB hFreq dt L F q τ ang δ T0 Tt Ttt Tww B h0 ht htt hww hB κ Weak
    lo hi _ x xt xtt w hWeak1 hWeak2 hGraph hSupp
  have hApprox : ∀ r : ℝ, 0 < r →
      ∃ (ψ η : ℕ → ℝ → V) (a at₁ at₂ b' : ℕ → L),
        (∀ n, ContDiff ℝ ∞ (ψ n) ∧ ContDiff ℝ ∞ (η n) ∧
          HasCompactSupport (ψ n) ∧ HasCompactSupport (η n) ∧
          tsupport (ψ n) ⊆ Set.Icc (lo - r) (hi + r) ∧
          tsupport (η n) ⊆ Set.Icc (lo - r) (hi + r) ∧
          (∀ t, (ψ n t, η n t) ∈ TB.graph) ∧
          (fun t : ℝ => a n t) =ᵐ[dt] ψ n ∧
          (fun t : ℝ => at₁ n t) =ᵐ[dt] deriv (ψ n) ∧
          (fun t : ℝ => at₂ n t) =ᵐ[dt] deriv (deriv (ψ n)) ∧
          (fun t : ℝ => b' n t) =ᵐ[dt] η n) ∧
        Tendsto a atTop (𝓝 x) ∧ Tendsto at₁ atTop (𝓝 xt) ∧
          Tendsto at₂ atTop (𝓝 xtt) ∧ Tendsto b' atTop (𝓝 w) := by
    intro r hr
    let x0 : ℝ → V := (Set.Icc lo hi).indicator x
    let xt0 : ℝ → V := (Set.Icc lo hi).indicator xt
    let xtt0 : ℝ → V := (Set.Icc lo hi).indicator xtt
    let w0 : ℝ → V := (Set.Icc lo hi).indicator w
    have hx0_ae : x0 =ᵐ[timeVol] x := by
      filter_upwards [hSupp] with s hs
      by_cases hmem : s ∈ Set.Icc lo hi
      · simp [x0, hmem]
      · simp [x0, hmem, (hs hmem).1]
    have hxt0_ae : xt0 =ᵐ[timeVol] xt := by
      filter_upwards [hSupp] with s hs
      by_cases hmem : s ∈ Set.Icc lo hi
      · simp [xt0, hmem]
      · simp [xt0, hmem, (hs hmem).2.1]
    have hxtt0_ae : xtt0 =ᵐ[timeVol] xtt := by
      filter_upwards [hSupp] with s hs
      by_cases hmem : s ∈ Set.Icc lo hi
      · simp [xtt0, hmem]
      · simp [xtt0, hmem, (hs hmem).2.2.1]
    have hw0_ae : w0 =ᵐ[timeVol] w := by
      filter_upwards [hSupp] with s hs
      by_cases hmem : s ∈ Set.Icc lo hi
      · simp [w0, hmem]
      · simp [w0, hmem, (hs hmem).2.2.2]
    have hx0_int : Integrable x0 timeVol := integrable_indicator_Icc lo hi x
    have hxt0_int : Integrable xt0 timeVol := integrable_indicator_Icc lo hi xt
    have hw0_int : Integrable w0 timeVol := integrable_indicator_Icc lo hi w
    let ψ : ℕ → ℝ → V := fun n => mollify1 (mollBump1 hr n) (fun s => finiteModes b n (x0 s))
    let η : ℕ → ℝ → V := fun n => mollify1 (mollBump1 hr n) (fun s => finiteModes b n (w0 s))
    have hD1 : ∀ n, deriv (ψ n) = mollify1 (mollBump1 hr n) (fun s => finiteModes b n (xt0 s)) :=
      fun n => deriv_mollify1_finiteModes b hr n hWeak1 hx0_ae hxt0_ae hx0_int
    have hD2 : ∀ n, deriv (deriv (ψ n)) =
        mollify1 (mollBump1 hr n) (fun s => finiteModes b n (xtt0 s)) := by
      intro n
      rw [hD1 n]
      exact deriv_mollify1_finiteModes b hr n hWeak2 hxt0_ae hxtt0_ae hxt0_int
    have hMem0 : ∀ n, MemLp (ψ n) 2 timeVol :=
      fun n => memLp_mollify1_finiteModes b hr n hx0_ae
    have hMem1 : ∀ n, MemLp (deriv (ψ n)) 2 timeVol := fun n => by
      rw [hD1 n]
      exact memLp_mollify1_finiteModes b hr n hxt0_ae
    have hMem2 : ∀ n, MemLp (deriv (deriv (ψ n))) 2 timeVol := fun n => by
      rw [hD2 n]
      exact memLp_mollify1_finiteModes b hr n hxtt0_ae
    have hMemW : ∀ n, MemLp (η n) 2 timeVol :=
      fun n => memLp_mollify1_finiteModes b hr n hw0_ae
    let a : ℕ → L := fun n => (hMem0 n).toLp (ψ n)
    let at₁ : ℕ → L := fun n => (hMem1 n).toLp (deriv (ψ n))
    let at₂ : ℕ → L := fun n => (hMem2 n).toLp (deriv (deriv (ψ n)))
    let b' : ℕ → L := fun n => (hMemW n).toLp (η n)
    refine ⟨ψ, η, a, at₁, at₂, b', ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      have hψ_cd : ContDiff ℝ ∞ (ψ n) :=
        (mollBump1 hr n).hasCompactSupport_normed.contDiff_convolution_right _
          (((finiteModes b n).restrictScalars ℝ).integrable_comp hx0_int).locallyIntegrable
          (mollBump1 hr n).contDiff_normed
      have hη_cd : ContDiff ℝ ∞ (η n) :=
        (mollBump1 hr n).hasCompactSupport_normed.contDiff_convolution_right _
          (((finiteModes b n).restrictScalars ℝ).integrable_comp hw0_int).locallyIntegrable
          (mollBump1 hr n).contDiff_normed
      have hψ_supp := mollify1_support_Icc (lo := lo) (hi := hi) hr n
        (h := fun s => finiteModes b n (x0 s)) (fun s hs => by simp [x0, hs])
      have hη_supp := mollify1_support_Icc (lo := lo) (hi := hi) hr n
        (h := fun s => finiteModes b n (w0 s)) (fun s hs => by simp [w0, hs])
      refine ⟨hψ_cd, hη_cd, hψ_supp.2, hη_supp.2, hψ_supp.1, hη_supp.1, ?_,
        (hMem0 n).coeFn_toLp, (hMem1 n).coeFn_toLp, (hMem2 n).coeFn_toLp, (hMemW n).coeFn_toLp⟩
      intro t
      exact mollify1_finiteModes_graph b freq e TB hTB hr n hGraph hx0_ae hw0_ae hx0_int hw0_int t
    · exact tendsto_toLp_of_eLpNorm hMem0 x (tendsto_finiteModes_mollify1_eLpNorm b hr x hx0_ae)
    · refine tendsto_toLp_of_eLpNorm hMem1 xt ?_
      simpa only [hD1] using tendsto_finiteModes_mollify1_eLpNorm b hr xt hxt0_ae
    · refine tendsto_toLp_of_eLpNorm hMem2 xtt ?_
      simpa only [hD2] using tendsto_finiteModes_mollify1_eLpNorm b hr xtt hxtt0_ae
    · exact tendsto_toLp_of_eLpNorm hMemW w (tendsto_finiteModes_mollify1_eLpNorm b hr w hw0_ae)
  refine ⟨hApprox, fun f => ?_⟩
  intro adjTest
  refine ⟨time_pair_integrable (Lp.memLp (B f)) (Lp.memLp x),
    time_pair_integrable (Lp.memLp (T0 f)) (Lp.memLp adjTest), ?_⟩
  obtain ⟨ψ, η, a, at₁, at₂, b', hProp, ha_lim, hat1_lim, hat2_lim, hb_lim⟩ := hApprox 1 zero_lt_one
  let c1 : ℂ := ((2 * κ : ℝ) : ℂ)
  let c2 : ℂ := ((κ ^ 2 : ℝ) : ℂ)
  let adjSeq : ℕ → L := fun n => b' n - at₂ n + c1 • at₁ n - c2 • a n
  have hStep : ∀ n : ℕ, inner ℂ (B f) (a n) = inner ℂ (T0 f) (adjSeq n) := by
    intro n
    have hP := hProp n
    have hGrN : ∀ᵐ t ∂dt, (ψ n t, b' n t) ∈ TB.graph := by
      filter_upwards [hP.2.2.2.2.2.2.2.2.2.2] with t ht
      rw [ht]
      exact hP.2.2.2.2.2.2.1 t
    have hB1161 :=
      OriginalASDNormalWeakEquationTestsWithItsEntireActualAngularGraph.the_same_weighted_normal_source_satisfies_the_full_angular_graph_test_identity
        V b freq e TB hTB hFreq δ T0 Tt Ttt Tww B h0 ht htt hww hB f (ψ n) hP.1 hP.2.2.1 (b' n)
        hGrN
    have hAdjAe : (fun t : ℝ => adjSeq n t) =ᵐ[timeVol]
        (fun t : ℝ => b' n t - deriv (deriv (ψ n)) t + c1 • deriv (ψ n) t - c2 • ψ n t) := by
      filter_upwards [Lp.coeFn_sub (b' n - at₂ n + c1 • at₁ n) (c2 • a n),
        Lp.coeFn_add (b' n - at₂ n) (c1 • at₁ n), Lp.coeFn_sub (b' n) (at₂ n),
        Lp.coeFn_smul c1 (at₁ n), Lp.coeFn_smul c2 (a n),
        hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.1]
        with t h1 h2 h3 h4 h5 ha0 ha1 ha2
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at h1 h2 h3 h4 h5
      change (b' n - at₂ n + c1 • at₁ n - c2 • a n) t = _
      rw [h1, h2, h3, h4, h5, ha0, ha1, ha2]
    rw [time_inner_from_ae (B f) (a n) hP.2.2.2.2.2.2.2.1,
      time_inner_from_ae (T0 f) (adjSeq n) hAdjAe]
    exact hB1161.2.2
  have hAdjLim : Tendsto adjSeq atTop (𝓝 adjTest) :=
    ((hb_lim.sub hat2_lim).add (hat1_lim.const_smul c1)).sub (ha_lim.const_smul c2)
  have hLimL : Tendsto (fun n => inner ℂ (B f) (a n)) atTop (𝓝 (inner ℂ (B f) x)) :=
    ((innerSL ℂ (B f)).continuous.tendsto x).comp ha_lim
  have hLimR : Tendsto (fun n => inner ℂ (T0 f) (adjSeq n)) atTop (𝓝 (inner ℂ (T0 f) adjTest)) :=
    ((innerSL ℂ (T0 f)).continuous.tendsto adjTest).comp hAdjLim
  have hEqInner : inner ℂ (B f) x = inner ℂ (T0 f) adjTest := by
    simp_rw [hStep] at hLimL
    exact tendsto_nhds_unique hLimL hLimR
  simpa only [time_inner_from_ae (B f) x EventuallyEq.rfl,
    time_inner_from_ae (T0 f) adjTest EventuallyEq.rfl] using hEqInner

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseTestsOnItsCompactWeakTimeAngularGraph
