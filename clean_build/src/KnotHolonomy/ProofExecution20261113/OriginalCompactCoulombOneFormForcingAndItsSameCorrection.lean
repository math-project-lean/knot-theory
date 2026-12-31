import KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombInverseAlongItsActualCoefficientFamily
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualMeanZeroNeumannWeakInverse

noncomputable section
open Filter Set MeasureTheory KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 250000
namespace KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombOneFormForcingAndItsSameCorrection

private abbrev E4 := S4StereographicMetric.E4
private abbrev B : Set E4 := Metric.ball (0 : E4) 1
private abbrev S := ↥(Metric.sphere (0 : E4) 1)
private abbrev μ : Measure E4 := (volume : Measure E4).restrict B
private abbrev σ : Measure S := (volume : Measure E4).toSphere
private abbrev b := S4StereographicMetric.basis
private abbrev C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel

private lemma finite_μ : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono Metric.ball_subset_closedBall).trans_lt
    (isCompact_closedBall (0 : E4) 1).measure_lt_top

private lemma finite_σ : IsFiniteMeasure σ :=
  ⟨OriginalUnitBallHasItsActualOutwardFluxAndTraceBound.the_actual_unit_ball_flux_and_L2_trace_use_the_same_sphere_measure.2.1⟩

private lemma continuous_memLp_ball
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : E4 → D} (hf : Continuous f) (q : ℝ≥0∞) : MemLp f q μ := by
  have : IsFiniteMeasure μ := finite_μ
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable K ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact hK x (Metric.ball_subset_closedBall hx)

private lemma memLp_smul_const
    {X D : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : X → ℝ} (hf : MemLp f 2 ν) (e : D) :
    MemLp (fun x => f x • e) 2 ν := by
  have hMeas : AEStronglyMeasurable (fun x => f x • e) ν :=
    (continuous_id.smul continuous_const).comp_aestronglyMeasurable hf.aestronglyMeasurable
  exact (hf.const_mul ‖e‖).mono hMeas (Eventually.of_forall fun x => by
    rw [norm_smul, norm_mul, norm_norm, mul_comm])

private lemma sumCoord_memLp
    {X D I : Type*} [MeasurableSpace X] {ν : Measure X} [Fintype I]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (e : I → D) (w : I → Lp ℝ 2 ν) :
    MemLp (fun x : X => ∑ j : I, (w j : X → ℝ) x • e j) 2 ν :=
  memLp_finsetSum Finset.univ fun j _ => memLp_smul_const (Lp.memLp (w j)) (e j)

private lemma inner_L2_integrable_and_bound
    {X D : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {f g : X → D} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun x => inner ℝ (f x) (g x)) ν ∧
      ‖∫ x, inner ℝ (f x) (g x) ∂ν‖ ≤ (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := by
  have hMeas : AEStronglyMeasurable (fun x => inner ℝ (f x) (g x)) ν :=
    continuous_inner.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have hConj : Real.HolderConjugate (2 : ℝ) 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hPt : ∀ x : X, ‖inner ℝ (f x) (g x)‖ₑ ≤ ‖f x‖ₑ * ‖g x‖ₑ := by
    intro x
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm (f x) (g x))
  have hHold : ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂ν ≤ eLpNorm f 2 ν * eLpNorm g 2 ν := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hConj
      hf.aestronglyMeasurable.enorm hg.aestronglyMeasurable.enorm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat, Pi.mul_apply] using h1
  have hLint : ∫⁻ x, ‖inner ℝ (f x) (g x)‖ₑ ∂ν ≤ eLpNorm f 2 ν * eLpNorm g 2 ν :=
    (lintegral_mono hPt).trans hHold
  have hNeTop : eLpNorm f 2 ν * eLpNorm g 2 ν ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne
  have hInt : Integrable (fun x => inner ℝ (f x) (g x)) ν :=
    ⟨hMeas, hLint.trans_lt hNeTop.lt_top⟩
  have hEn : ‖∫ x, inner ℝ (f x) (g x) ∂ν‖ₑ ≤ eLpNorm f 2 ν * eLpNorm g 2 ν :=
    (enorm_integral_le_lintegral_enorm _).trans hLint
  have hToReal := ENNReal.toReal_mono hNeTop hEn
  rw [toReal_enorm, ENNReal.toReal_mul] at hToReal
  exact ⟨hInt, hToReal⟩

private lemma lp_pair_left_clm
    {X D : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (h2q : (2 : ℝ≥0∞) ≤ q) (hq_ne_top : q ≠ ⊤)
    (g : X → D) (hg : MemLp g 2 ν) :
    ∃ L : Lp D q ν →L[ℝ] ℝ, ∀ f : Lp D q ν, L f = ∫ x, inner ℝ (f x) (g x) ∂ν := by
  let volPow : ℝ≥0∞ := ν Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal)
  have hExp_nn : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / q.toReal := by
    have h2_le : (2 : ℝ) ≤ q.toReal := by
      have h := ENNReal.toReal_mono hq_ne_top h2q
      simpa only [ENNReal.toReal_ofNat] using h
    have h1 : 1 / q.toReal ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le (by norm_num) h2_le
    rw [ENNReal.toReal_ofNat]
    linarith
  have hVol_ne_top : volPow ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hExp_nn (measure_ne_top ν Set.univ)
  have hInt : ∀ f : Lp D q ν, Integrable (fun x => inner ℝ (f x) (g x)) ν := fun f =>
    (inner_L2_integrable_and_bound ((Lp.memLp f).mono_exponent h2q) hg).1
  let lin : Lp D q ν →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, inner ℝ (f x) (g x) ∂ν
      map_add' := fun f₁ f₂ => by
        rw [← integral_add (hInt f₁) (hInt f₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
        simp only [Pi.add_apply] at hx
        rw [hx, inner_add_left]
      map_smul' := fun r f => by
        change (∫ x, inner ℝ ((r • f) x) (g x) ∂ν) = r * ∫ x, inner ℝ (f x) (g x) ∂ν
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r f] with x hx
        simp only [Pi.smul_apply] at hx
        rw [hx, real_inner_smul_left] }
  let K : ℝ := volPow.toReal * (eLpNorm g 2 ν).toReal
  have hBound : ∀ f : Lp D q ν, ‖lin f‖ ≤ K * ‖f‖ := by
    intro f
    change ‖∫ x, inner ℝ (f x) (g x) ∂ν‖ ≤ K * ‖f‖
    have h1 := (inner_L2_integrable_and_bound ((Lp.memLp f).mono_exponent h2q) hg).2
    have h2 : eLpNorm f 2 ν ≤ eLpNorm f q ν * volPow :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2q (Lp.aestronglyMeasurable f)
    have hRHS_ne_top : eLpNorm f q ν * volPow ≠ ⊤ :=
      ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_lt_top.ne hVol_ne_top
    have h3 := ENNReal.toReal_mono hRHS_ne_top h2
    rw [ENNReal.toReal_mul, ← Lp.norm_def] at h3
    calc
      ‖∫ x, inner ℝ (f x) (g x) ∂ν‖
          ≤ (eLpNorm f 2 ν).toReal * (eLpNorm g 2 ν).toReal := h1
      _ ≤ (‖f‖ * volPow.toReal) * (eLpNorm g 2 ν).toReal :=
          mul_le_mul_of_nonneg_right h3 ENNReal.toReal_nonneg
      _ = K * ‖f‖ := by dsimp only [K]; ring
  exact ⟨lin.mkContinuous K hBound, fun _ => rfl⟩

private lemma lp_pair_right_clm
    {X D : Type*} [MeasurableSpace X] (ν : Measure X)
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (f : X → D) (hf : MemLp f 2 ν) (e : D) :
    ∃ L : Lp ℝ 2 ν →L[ℝ] ℝ, ∀ u : Lp ℝ 2 ν, L u = ∫ x, inner ℝ (f x) (u x • e) ∂ν := by
  have hInt : ∀ u : Lp ℝ 2 ν, Integrable (fun x => inner ℝ (f x) (u x • e)) ν := fun u =>
    (inner_L2_integrable_and_bound hf (memLp_smul_const (Lp.memLp u) e)).1
  let lin : Lp ℝ 2 ν →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∫ x, inner ℝ (f x) (u x • e) ∂ν
      map_add' := fun u₁ u₂ => by
        rw [← integral_add (hInt u₁) (hInt u₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u₁ u₂] with x hx
        simp only [Pi.add_apply] at hx
        rw [hx, add_smul, inner_add_right]
      map_smul' := fun r u => by
        change (∫ x, inner ℝ (f x) ((r • u) x • e) ∂ν) = r * ∫ x, inner ℝ (f x) (u x • e) ∂ν
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r u] with x hx
        simp only [Pi.smul_apply] at hx
        rw [hx, smul_eq_mul, mul_smul, real_inner_smul_right] }
  let K : ℝ := (eLpNorm f 2 ν).toReal * ‖e‖
  have hBound : ∀ u : Lp ℝ 2 ν, ‖lin u‖ ≤ K * ‖u‖ := by
    intro u
    change ‖∫ x, inner ℝ (f x) (u x • e) ∂ν‖ ≤ K * ‖u‖
    have h1 := (inner_L2_integrable_and_bound hf (memLp_smul_const (Lp.memLp u) e)).2
    have hNorm : eLpNorm (fun x => u x • e) 2 ν ≤ ENNReal.ofReal ‖e‖ * eLpNorm u 2 ν := by
      have hPt : ∀ x, ‖u x • e‖ ≤ ‖‖e‖ * u x‖ := fun x => by
        rw [norm_smul, norm_mul, norm_norm, mul_comm]
      calc
        eLpNorm (fun x => u x • e) 2 ν
            ≤ eLpNorm (fun x => ‖e‖ * u x) 2 ν :=
              eLpNorm_mono (memLp_smul_const (Lp.memLp u) e).aestronglyMeasurable hPt
        _ = ‖‖e‖‖ₑ * eLpNorm u 2 ν := eLpNorm_const_smul ‖e‖ u 2 ν
        _ = ENNReal.ofReal ‖e‖ * eLpNorm u 2 ν := by rw [← ofReal_norm, norm_norm]
    have hNeTop : ENNReal.ofReal ‖e‖ * eLpNorm u 2 ν ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp u).eLpNorm_lt_top.ne
    have h2 := ENNReal.toReal_mono hNeTop hNorm
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg e), ← Lp.norm_def] at h2
    calc
      ‖∫ x, inner ℝ (f x) (u x • e) ∂ν‖
          ≤ (eLpNorm f 2 ν).toReal * (eLpNorm (fun x => u x • e) 2 ν).toReal := h1
      _ ≤ (eLpNorm f 2 ν).toReal * (‖e‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
      _ = K * ‖u‖ := by dsimp only [K]; ring
  exact ⟨lin.mkContinuous K hBound, fun _ => rfl⟩

private lemma continuous_pair_sumCoord
    {X D I : Type*} [MeasurableSpace X] (ν : Measure X) [Fintype I]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (e : I → D) (f : X → D) (hf : MemLp f 2 ν) :
    Continuous (fun w : I → Lp ℝ 2 ν =>
      ∫ x : X, inner ℝ (f x) (∑ j : I, (w j : X → ℝ) x • e j) ∂ν) := by
  let L : I → Lp ℝ 2 ν →L[ℝ] ℝ := fun j => (lp_pair_right_clm ν f hf (e j)).choose
  have hL : ∀ (j : I) (u : Lp ℝ 2 ν), L j u = ∫ x, inner ℝ (f x) (u x • e j) ∂ν :=
    fun j => (lp_pair_right_clm ν f hf (e j)).choose_spec
  have hEq : (fun w : I → Lp ℝ 2 ν =>
      ∫ x : X, inner ℝ (f x) (∑ j : I, (w j : X → ℝ) x • e j) ∂ν) =
      fun w : I → Lp ℝ 2 ν => ∑ j : I, L j (w j) := by
    funext w
    have hInt : ∀ j : I, Integrable (fun x => inner ℝ (f x) ((w j : X → ℝ) x • e j)) ν :=
      fun j => (inner_L2_integrable_and_bound hf (memLp_smul_const (Lp.memLp (w j)) (e j))).1
    have hPoint : (fun x : X => inner ℝ (f x) (∑ j : I, (w j : X → ℝ) x • e j)) =
        fun x : X => ∑ j : I, inner ℝ (f x) ((w j : X → ℝ) x • e j) := by
      funext x
      exact inner_sum _ _ _
    rw [hPoint, integral_finsetSum Finset.univ fun j _ => hInt j]
    exact Finset.sum_congr rfl fun j _ => (hL j (w j)).symm
  rw [hEq]
  exact continuous_finsetSum Finset.univ fun j _ => (L j).continuous.comp (continuous_apply j)

private lemma bilinear_clm_integrable
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Fact (1 ≤ (4 : ℝ≥0∞))]
    (br : D →L[ℝ] D →L[ℝ] D)
    (c : Fin 4 → Lp D 4 μ) (u : E4 → D) (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    Integrable (fun x : E4 => br (c i x) (fderiv ℝ u x (b i))) μ := by
  have : IsFiniteMeasure μ := finite_μ
  obtain ⟨M, hM_pos, hM⟩ := br.isBoundedBilinearMap.bound
  have hc2 : MemLp (c i) 2 μ := (Lp.memLp (c i)).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hdu_cont : Continuous (fun x : E4 => fderiv ℝ u x (b i)) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdu2 : MemLp (fun x : E4 => fderiv ℝ u x (b i)) 2 μ := continuous_memLp_ball hdu_cont 2
  have hMeas : AEStronglyMeasurable (fun x : E4 => br (c i x) (fderiv ℝ u x (b i))) μ :=
    br.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (hc2.aestronglyMeasurable.prodMk hdu2.aestronglyMeasurable)
  have hConj : Real.HolderConjugate (2 : ℝ) 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hPt : ∀ x : E4, ‖br (c i x) (fderiv ℝ u x (b i))‖ₑ ≤
      ENNReal.ofReal M * (‖c i x‖ₑ * ‖fderiv ℝ u x (b i)‖ₑ) := by
    intro x
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hM_pos.le, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (hM (c i x) (fderiv ℝ u x (b i)))
  have hHold : ∫⁻ x : E4, ‖c i x‖ₑ * ‖fderiv ℝ u x (b i)‖ₑ ∂μ ≤
      eLpNorm (c i) 2 μ * eLpNorm (fun x : E4 => fderiv ℝ u x (b i)) 2 μ := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hConj
      hc2.aestronglyMeasurable.enorm hdu2.aestronglyMeasurable.enorm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hc2.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hdu2.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat, Pi.mul_apply] using h1
  have hLint : ∫⁻ x : E4, ‖br (c i x) (fderiv ℝ u x (b i))‖ₑ ∂μ ≤
      ENNReal.ofReal M * (eLpNorm (c i) 2 μ * eLpNorm (fun x : E4 => fderiv ℝ u x (b i)) 2 μ) :=
    (lintegral_mono hPt).trans <| by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left hHold bot_le
  exact ⟨hMeas, hLint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top hc2.eLpNorm_lt_top hdu2.eLpNorm_lt_top))⟩

private lemma smooth_one_form_green_identity
    {D I : Type*} [Fintype I] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (e : I → D)
    (a : Fin 4 → E4 → D) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (φ : I → E4 → ℝ) (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) :
    let sumCoord := fun v : I → ℝ => ∑ j : I, v j • e j
    let div := fun x : E4 => ∑ i : Fin 4, fderiv ℝ (a i) x (b i)
    let normal := fun θ : S => ∑ i : Fin 4, inner ℝ (b i) (θ : E4) • a i (θ : E4)
    (∑ i : Fin 4, ∫ x : E4, inner ℝ (a i x) (sumCoord (fun j => fderiv ℝ (φ j) x (b i))) ∂μ) =
      (∫ θ : S, inner ℝ (normal θ) (sumCoord (fun j => φ j (θ : E4))) ∂σ) +
      (∫ x : E4, inner ℝ (-div x) (sumCoord (fun j => φ j x)) ∂μ) := by
  intro sumCoord div normal
  have : IsFiniteMeasure μ := finite_μ
  let Ψ : E4 → D := fun x => sumCoord (fun j => φ j x)
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    ContDiff.sum fun j _ => (hφ j).smul (contDiff_const : ContDiff ℝ ∞ (fun _ : E4 => e j))
  have hΨ_deriv : ∀ (x : E4) (i : Fin 4),
      fderiv ℝ Ψ x (b i) = sumCoord (fun j => fderiv ℝ (φ j) x (b i)) := by
    intro x i
    have hTerm : ∀ j : I, HasFDerivAt (fun y : E4 => φ j y • e j)
        (((ContinuousLinearMap.id ℝ ℝ).smulRight (e j)).comp (fderiv ℝ (φ j) x)) x := fun j =>
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (e j)).hasFDerivAt.comp x
        ((hφ j).differentiable (by simp) x).hasFDerivAt
    have hSum := HasFDerivAt.sum (fun j (_ : j ∈ Finset.univ) => hTerm j)
    have hPsiEq : (∑ j : I, fun y : E4 => φ j y • e j) = Ψ := by
      funext y
      simp only [Ψ, sumCoord, Finset.sum_apply]
    rw [hPsiEq] at hSum
    rw [hSum.fderiv, _root_.sum_apply]
    rfl
  let g : Fin 4 → E4 → ℝ := fun i x => inner ℝ (a i x) (Ψ x)
  have hg_cd : ∀ i : Fin 4, ContDiff ℝ ∞ (g i) := fun i => (ha i).inner ℝ hΨ_cd
  have hg_deriv : ∀ (i : Fin 4) (x : E4),
      fderiv ℝ (g i) x (b i) =
        inner ℝ (a i x) (fderiv ℝ Ψ x (b i)) + inner ℝ (fderiv ℝ (a i) x (b i)) (Ψ x) := by
    intro i x
    have hIn := ((ha i).differentiable (by simp) x).hasFDerivAt.inner (𝕜 := ℝ)
      (hΨ_cd.differentiable (by simp) x).hasFDerivAt
    rw [hIn.fderiv]
    rfl
  let W : E4 → E4 := fun x => ∑ k : Fin 4, g k x • b k
  have hW_cd : ContDiff ℝ ∞ W :=
    ContDiff.sum fun k _ => (hg_cd k).smul (contDiff_const : ContDiff ℝ ∞ (fun _ : E4 => b k))
  have hW_div : ∀ x : E4,
      (∑ i : Fin 4, inner ℝ (fderiv ℝ W x (b i)) (b i)) =
        (∑ i : Fin 4, inner ℝ (a i x) (fderiv ℝ Ψ x (b i))) + inner ℝ (div x) (Ψ x) := by
    intro x
    have hComp : ∀ i : Fin 4, inner ℝ (fderiv ℝ W x (b i)) (b i) = fderiv ℝ (g i) x (b i) := by
      intro i
      have hTerm : ∀ k : Fin 4, HasFDerivAt (fun y : E4 => g k y • b k)
          (((ContinuousLinearMap.id ℝ ℝ).smulRight (b k)).comp (fderiv ℝ (g k) x)) x := fun k =>
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (b k)).hasFDerivAt.comp x
          ((hg_cd k).differentiable (by simp) x).hasFDerivAt
      have hSum := HasFDerivAt.sum (fun k (_ : k ∈ Finset.univ) => hTerm k)
      change HasFDerivAt W _ x at hSum
      rw [hSum.fderiv, _root_.sum_apply]
      change inner ℝ (∑ k : Fin 4, fderiv ℝ (g k) x (b i) • b k) (b i) = _
      rw [sum_inner]
      calc
        ∑ k : Fin 4, inner ℝ (fderiv ℝ (g k) x (b i) • b k) (b i)
            = ∑ k : Fin 4, fderiv ℝ (g k) x (b i) * inner ℝ (b k) (b i) :=
              Finset.sum_congr rfl fun k _ => real_inner_smul_left _ _ _
        _ = ∑ k : Fin 4, fderiv ℝ (g k) x (b i) * (if k = i then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun k _ => by
                have ho := orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal k i
                simp only [EuclideanSpace.basisFun_apply] at ho
                rw [show inner ℝ (b k) (b i) = if k = i then (1 : ℝ) else 0 from ho]
        _ = fderiv ℝ (g i) x (b i) := by simp
    calc
      ∑ i : Fin 4, inner ℝ (fderiv ℝ W x (b i)) (b i)
          = ∑ i : Fin 4, (inner ℝ (a i x) (fderiv ℝ Ψ x (b i)) +
              inner ℝ (fderiv ℝ (a i) x (b i)) (Ψ x)) :=
            Finset.sum_congr rfl fun i _ => by rw [hComp i, hg_deriv i x]
      _ = (∑ i : Fin 4, inner ℝ (a i x) (fderiv ℝ Ψ x (b i))) +
            ∑ i : Fin 4, inner ℝ (fderiv ℝ (a i) x (b i)) (Ψ x) := Finset.sum_add_distrib
      _ = (∑ i : Fin 4, inner ℝ (a i x) (fderiv ℝ Ψ x (b i))) + inner ℝ (div x) (Ψ x) := by
            rw [← sum_inner]
  have hW_flux : ∀ θ : S,
      inner ℝ (W (θ : E4)) (θ : E4) = inner ℝ (normal θ) (Ψ (θ : E4)) := by
    intro θ
    change inner ℝ (∑ i : Fin 4, inner ℝ (a i (θ : E4)) (Ψ (θ : E4)) • b i) (θ : E4) =
      inner ℝ (∑ i : Fin 4, inner ℝ (b i) (θ : E4) • a i (θ : E4)) (Ψ (θ : E4))
    rw [sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left, mul_comm]
  have hFluxEq :=
    (OriginalUnitBallHasItsActualOutwardFluxAndTraceBound.the_actual_unit_ball_flux_and_L2_trace_use_the_same_sphere_measure.2.2.2
      Set.univ isOpen_univ (subset_univ _)).1 W (hW_cd.of_le (by simp)).contDiffOn
  have hIntTerm : ∀ i : Fin 4,
      Integrable (fun x : E4 => inner ℝ (a i x) (fderiv ℝ Ψ x (b i))) μ := by
    intro i
    have hCont : Continuous (fun x : E4 => inner ℝ (a i x) (fderiv ℝ Ψ x (b i))) :=
      (ha i).continuous.inner ((hΨ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact (continuous_memLp_ball hCont 1).integrable le_rfl
  have hIntDiv : Integrable (fun x : E4 => inner ℝ (div x) (Ψ x)) μ := by
    have hDivCont : Continuous div :=
      continuous_finsetSum Finset.univ fun i _ =>
        ((ha i).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (continuous_memLp_ball (hDivCont.inner hΨ_cd.continuous) 1).integrable le_rfl
  have hIntSum : Integrable (fun x : E4 => ∑ i : Fin 4, inner ℝ (a i x) (fderiv ℝ Ψ x (b i))) μ :=
    integrable_finsetSum Finset.univ fun i _ => hIntTerm i
  have hEq : (∑ i : Fin 4, ∫ x : E4, inner ℝ (a i x) (fderiv ℝ Ψ x (b i)) ∂μ) +
      (∫ x : E4, inner ℝ (div x) (Ψ x) ∂μ) =
      ∫ θ : S, inner ℝ (normal θ) (Ψ (θ : E4)) ∂σ := by
    have hMain := hFluxEq.2.2
    simp_rw [hW_div, hW_flux] at hMain
    rw [integral_add hIntSum hIntDiv, integral_finsetSum Finset.univ fun i _ => hIntTerm i] at hMain
    exact hMain
  have hNeg : (∫ x : E4, inner ℝ (-div x) (Ψ x) ∂μ) = -(∫ x : E4, inner ℝ (div x) (Ψ x) ∂μ) := by
    simp_rw [inner_neg_left]
    exact integral_neg _
  have hLHS_eq :
      (∑ i : Fin 4, ∫ x : E4, inner ℝ (a i x) (sumCoord (fun j => fderiv ℝ (φ j) x (b i))) ∂μ) =
        ∑ i : Fin 4, ∫ x : E4, inner ℝ (a i x) (fderiv ℝ Ψ x (b i)) ∂μ :=
    Finset.sum_congr rfl fun i _ =>
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hΨ_deriv x i])
  rw [hLHS_eq]
  change _ = (∫ θ : S, inner ℝ (normal θ) (Ψ (θ : E4)) ∂σ) +
    (∫ x : E4, inner ℝ (-div x) (Ψ x) ∂μ)
  rw [hNeg]
  linarith

set_option backward.isDefEq.respectTransparency false in
private lemma originalModelCommutator_inner_adj (X Y ξ : C₀) :
    inner ℝ
      (KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear X Y)
      ξ =
    inner ℝ X
      (KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear Y ξ) := by
  let br := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
  let V := KnotHolonomy.FullContracts20261013.ASDSectors.SU2Model
  let toE := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointFiber.toEnd V
  have hSkew : ∀ U : C₀, (toE U).adjoint = -(toE U) := by
    intro U
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact skewAdjoint.mem_iff.mp U.property.1
  have hInner : ∀ U W : C₀,
      inner ℝ U W =
        ((1 / 2 : ℂ) * LinearMap.trace ℂ V (((toE U).adjoint.comp (toE W)).toLinearMap)).re := by
    intro U W
    change (inner ℂ (U.val : KnotHolonomy.FullContracts20261013.ASDAdjoint.FrobeniusEnd V) W.val).re = _
    rw [KnotHolonomy.FullContracts20261013.ASDAdjoint.FrobeniusEnd.inner_eq_trace]
    rfl
  rw [hInner (br X Y) ξ, hInner X (br Y ξ), hSkew (br X Y), hSkew X]
  congr 1
  congr 1
  have hXY : toE (br X Y) = (toE X).comp (toE Y) - (toE Y).comp (toE X) := rfl
  have hYZ : toE (br Y ξ) = (toE Y).comp (toE ξ) - (toE ξ).comp (toE Y) := rfl
  rw [hXY, hYZ]
  let a : Module.End ℂ V := (toE X).toLinearMap
  let bL : Module.End ℂ V := (toE Y).toLinearMap
  let z : Module.End ℂ V := (toE ξ).toLinearMap
  have hLHS : ((-( (toE X).comp (toE Y) - (toE Y).comp (toE X) )).comp (toE ξ)).toLinearMap =
      bL * (a * z) - a * (bL * z) := by
    apply LinearMap.ext
    intro v
    change -(toE X (toE Y (toE ξ v)) - toE Y (toE X (toE ξ v))) =
      toE Y (toE X (toE ξ v)) - toE X (toE Y (toE ξ v))
    exact neg_sub _ _
  have hRHS : ((-(toE X)).comp ((toE Y).comp (toE ξ) - (toE ξ).comp (toE Y))).toLinearMap =
      a * (z * bL) - a * (bL * z) := by
    apply LinearMap.ext
    intro v
    change -(toE X (toE Y (toE ξ v) - toE ξ (toE Y v))) =
      toE X (toE ξ (toE Y v)) - toE X (toE Y (toE ξ v))
    rw [map_sub, neg_sub]
  rw [hLHS, hRHS, map_sub, map_sub, LinearMap.trace_mul_comm ℂ bL (a * z), mul_assoc]

private lemma one_form_forcing_from_opaque
    {D I ETraceSnd EJetSnd : Type}
    [Fintype I]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup ETraceSnd] [NormedSpace ℝ ETraceSnd]
    [NormedAddCommGroup EJetSnd] [NormedSpace ℝ EJetSnd]
    (basis : OrthonormalBasis I ℝ D)
    (br : D →L[ℝ] D →L[ℝ] D)
    (hbr_adj : ∀ X Y ξ : D, inner ℝ (br X Y) ξ = inner ℝ X (br Y ξ))
    (H : Submodule ℝ (PiLp 2 (fun _ : Fin 5 => Lp ℝ 2 μ)))
    (constant : ℝ →L[ℝ] H)
    (trace : H →L[ℝ] Lp ℝ 2 σ)
    (hH_closure : (H : Set (PiLp 2 (fun _ : Fin 5 => Lp ℝ 2 μ))) =
      closure {a : PiLp 2 (fun _ : Fin 5 => Lp ℝ 2 μ) | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
        ((a 0 : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] f ∧
        ∀ i : Fin 4, ((a i.succ : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] fun x => fderiv ℝ f x (b i)})
    (hConst1 :
      (((constant 1).val 0 : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] (fun _ => (1 : ℝ)) ∧
      ((trace (constant 1) : Lp ℝ 2 σ) : S → ℝ) =ᵐ[σ] (fun _ => (1 : ℝ)) ∧
      (∀ i : Fin 4, (constant 1).val i.succ = 0))
    (hSmoothTrace : ∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] fun x => fderiv ℝ f x (b i)) →
      ((trace v : Lp ℝ 2 σ) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4)))
    {p : ℝ} (hp₂ : 2 < p) (ep : ℝ≥0∞) (hep : ep = ENNReal.ofReal p) [Fact (1 ≤ ep)]
    (Trace : Submodule ℝ (Lp D ep σ × ETraceSnd))
    [CompleteSpace Trace]
    (W : Submodule ℝ (Lp D ep μ × ((Fin 4 → Lp D ep μ) × EJetSnd)))
    (defect : (Lp D ep μ × Trace) →L[ℝ] D)
    (hDefect : ∀ y : Lp D ep μ × Trace,
      defect y = (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ))
    (lapV : W →L[ℝ] Lp D ep μ)
    (Wa : Submodule ℝ W)
    (J : LinearMap.ker defect.toLinearMap →L[ℝ] Wa)
    [Fact (1 ≤ (4 : ℝ≥0∞))]
    (Gate : Submodule ℝ (Fin 4 → Lp D 4 μ))
    (hGateSet : (Gate : Set (Fin 4 → Lp D 4 μ)) =
      {c | ∀ u : E4 → D, ContDiff ℝ ∞ u → HasCompactSupport u →
        (∫ x : E4, (∑ i : Fin 4, br (c i x) (fderiv ℝ u x (b i))) ∂μ) = 0})
    (Pbr : Gate → Wa →L[ℝ] LinearMap.ker defect.toLinearMap)
    (hPbr_all : ∀ (c : Gate) (a : Wa),
      MemLp (fun x : E4 => ∑ i : Fin 4, br (c.val i x) (a.val.val.2.1 i x)) ep μ ∧
      Integrable (fun x : E4 => ∑ i : Fin 4, br (c.val i x) (a.val.val.2.1 i x)) μ ∧
      (∫ x : E4, (∑ i : Fin 4, br (c.val i x) (a.val.val.2.1 i x)) ∂μ) = 0 ∧
      (fun x : E4 => (Pbr c a).val.1 x) =ᵐ[μ]
        (fun x : E4 => ∑ i : Fin 4, br (c.val i x) (a.val.val.2.1 i x)) ∧
      (Pbr c a).val.2 = 0)
    (Small : Set Gate)
    {K : ℝ} (hK_nn : 0 ≤ K)
    (Nop : Gate → Wa →L[ℝ] Wa)
    (Sol : Gate → LinearMap.ker defect.toLinearMap →L[ℝ] Wa)
    (hSol1 : ∀ c ∈ Small,
      (∀ x : Wa, Nop c (x + J (Pbr c x)) = x ∧ Nop c x + J (Pbr c (Nop c x)) = x) ∧
      (∀ x : Wa, ‖(Nop c x).val.val‖ ≤ 2 * ‖x.val.val‖) ∧ Sol c = (Nop c).comp J ∧
      (∀ y : LinearMap.ker defect.toLinearMap, ‖(Sol c y).val.val‖ ≤ K * ‖y.val‖) ∧
      ∀ y : LinearMap.ker defect.toLinearMap,
        let a := Sol c y
        a = J (y - Pbr c a) ∧
        lapV a.val + (Pbr c a).val.1 = y.val.1 ∧
        (∀ a' : Wa, a' = J (y - Pbr c a') → a' = a) ∧
        ∀ v : I → H,
          (∑ i : Fin 4, ∫ x : E4,
            inner ℝ (a.val.val.2.1 i x)
              (∑ j : I, ((v j).val i.succ : Lp ℝ 2 μ) x • basis j) ∂μ) =
            -(∫ θ : S, inner ℝ (y.val.2.val.1 θ)
              (∑ j : I, (trace (v j) : Lp ℝ 2 σ) θ • basis j) ∂σ) -
            (∫ x : E4, inner ℝ
              (y.val.1 x - ∑ i : Fin 4, br (c.val i x) (a.val.val.2.1 i x))
              (∑ j : I, ((v j).val 0 : Lp ℝ 2 μ) x • basis j) ∂μ))
    (hSolDeriv : ∀ (c : ℝ → Gate) (y : ℝ → LinearMap.ker defect.toLinearMap) (t : ℝ)
      (hc : Gate) (hy : LinearMap.ker defect.toLinearMap),
      c t ∈ Small → HasDerivAt c hc t → HasDerivAt y hy t →
      HasDerivAt (fun s => Sol (c s) (y s)) (Sol (c t) (hy - Pbr hc (Sol (c t) (y t)))) t) :
    let sumCoord := fun (v : I → ℝ) => ∑ a : I, v a • basis a
    let U := Lp D ep μ
    let Data := U × Trace
    let Ya := LinearMap.ker defect.toLinearMap
    let Coeff := Fin 4 → Lp D 4 μ
    let R := fun (c : Coeff) (a : Wa) (x : E4) => ∑ i : Fin 4, br (c i x) (a.val.val.2.1 i x)
    let TestJet := fun (v : I → H) (k : Fin 5) (x : E4) =>
      sumCoord (fun j => ((v j).val k : Lp ℝ 2 μ) x)
    let TestTrace := fun (v : I → H) (θ : S) =>
      sumCoord (fun j => (trace (v j) : Lp ℝ 2 σ) θ)
    let IsGreen := fun (z : Coeff × Data) =>
      ∀ v : I → H,
        (∑ i : Fin 4, ∫ x : E4, inner ℝ (z.1 i x) (TestJet v i.succ x) ∂μ) =
          (∫ θ : S, inner ℝ (z.2.2.val.1 θ) (TestTrace v θ) ∂σ) +
          (∫ x : E4, inner ℝ (z.2.1 x) (TestJet v 0 x) ∂μ)
    ∃ Z : Submodule ℝ (Coeff × Data),
      (Z : Set (Coeff × Data)) = {z | IsGreen z} ∧
      IsClosed (Z : Set (Coeff × Data)) ∧ CompleteSpace Z ∧
      ∃ Force : Z →L[ℝ] Ya,
        (∀ z : Z, (Force z).val = z.val.2 ∧ ‖Force z‖ ≤ ‖z‖) ∧
        (∀ a : Fin 4 → E4 → D, (∀ i, ContDiff ℝ ∞ (a i)) →
          let div := fun x : E4 => ∑ i : Fin 4, fderiv ℝ (a i) x (b i)
          let normal := fun θ : S =>
            ∑ i : Fin 4, inner ℝ (b i) (θ : E4) • a i (θ : E4)
          ∀ (a₄ : Coeff) (f : U) (h : Trace),
            (∀ i, (fun x => a₄ i x) =ᵐ[μ] a i) →
            (fun x => f x) =ᵐ[μ] (fun x => -div x) →
            (fun θ => h.val.1 θ) =ᵐ[σ] normal →
            ∃ z : Z, z.val = (a₄, (f, h)) ∧ (Force z).val = (f, h)) ∧
        let Z0 := LinearMap.ker Force.toLinearMap
        ∃ (ToGate : Z0 →L[ℝ] Gate) (Correct : Gate → Z →L[ℝ] Wa),
          (∀ a : Z0, (ToGate a).val = a.val.val.1) ∧
          (∀ c : Gate, Correct c = (Sol c).comp Force) ∧
          (∀ c ∈ Small, ∀ z : Z,
            let u := Correct c z
            ‖u.val.val‖ ≤ K * ‖z‖ ∧
            u = J (Force z - Pbr c u) ∧
            (∀ u' : Wa, u' = J (Force z - Pbr c u') → u' = u) ∧
            lapV u.val + (Pbr c u).val.1 - z.val.2.1 = 0 ∧
            ∀ v : I → H,
              (∑ i : Fin 4, ∫ x : E4,
                inner ℝ (z.val.1 i x + u.val.val.2.1 i x)
                  (TestJet v i.succ x) ∂μ) =
                ∫ x : E4, inner ℝ (R c.val u x) (TestJet v 0 x) ∂μ) ∧
          (∀ (c : ℝ → Z0) (a : ℝ → Z) (t : ℝ) (hc : Gate) (ha : Ya),
            ToGate (c t) ∈ Small →
            HasDerivAt (fun s => ToGate (c s)) hc t →
            HasDerivAt (fun s => Force (a s)) ha t →
            HasDerivAt (fun s => Correct (ToGate (c s)) (a s))
              (Sol (ToGate (c t))
                (ha - Pbr hc (Correct (ToGate (c t)) (a t)))) t) := by
  intro sumCoord U Data Ya Coeff R TestJet TestTrace IsGreen
  have : IsFiniteMeasure μ := finite_μ
  have : IsFiniteMeasure σ := finite_σ
  have h2_le_4 : (2 : ℝ≥0∞) ≤ 4 := by norm_num
  have h4_ne_top : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h2_le_ep : (2 : ℝ≥0∞) ≤ ep := by
    rw [hep]
    simpa using ENNReal.ofReal_le_ofReal hp₂.le
  have hep_ne_top : ep ≠ ⊤ := by
    rw [hep]
    exact ENNReal.ofReal_ne_top
  have hTestJet_memLp : ∀ (v : I → H) (k : Fin 5), MemLp (TestJet v k) 2 μ :=
    fun v k => sumCoord_memLp (fun j => basis j) (fun j => (v j).val k)
  have hTestTrace_memLp : ∀ v : I → H, MemLp (TestTrace v) 2 σ :=
    fun v => sumCoord_memLp (fun j => basis j) (fun j => trace (v j))
  let greenFunctional : (I → H) → (Coeff × Data) →L[ℝ] ℝ := fun v =>
    let L1 : Fin 4 → Lp D 4 μ →L[ℝ] ℝ := fun i =>
      (lp_pair_left_clm μ h2_le_4 h4_ne_top (TestJet v i.succ) (hTestJet_memLp v i.succ)).choose
    let L2 : Lp D ep σ →L[ℝ] ℝ :=
      (lp_pair_left_clm σ h2_le_ep hep_ne_top (TestTrace v) (hTestTrace_memLp v)).choose
    let L3 : U →L[ℝ] ℝ :=
      (lp_pair_left_clm μ h2_le_ep hep_ne_top (TestJet v 0) (hTestJet_memLp v 0)).choose
    (∑ i : Fin 4, (L1 i).comp ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ Coeff Data))) -
      (L2.comp ((ContinuousLinearMap.fst ℝ (Lp D ep σ) ETraceSnd).comp
        (Trace.subtypeL.comp ((ContinuousLinearMap.snd ℝ U Trace).comp (ContinuousLinearMap.snd ℝ Coeff Data))))) -
      (L3.comp ((ContinuousLinearMap.fst ℝ U Trace).comp (ContinuousLinearMap.snd ℝ Coeff Data)))
  have hGreenVal : ∀ (v : I → H) (z : Coeff × Data),
      greenFunctional v z =
        (∑ i : Fin 4, ∫ x : E4, inner ℝ (z.1 i x) (TestJet v i.succ x) ∂μ) -
          (∫ θ : S, inner ℝ (z.2.2.val.1 θ) (TestTrace v θ) ∂σ) -
          (∫ x : E4, inner ℝ (z.2.1 x) (TestJet v 0 x) ∂μ) := by
    intro v z
    dsimp only [greenFunctional]
    simp only [sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
    have h1 : ∀ i : Fin 4,
        (lp_pair_left_clm μ h2_le_4 h4_ne_top (TestJet v i.succ) (hTestJet_memLp v i.succ)).choose (z.1 i) =
          ∫ x : E4, inner ℝ (z.1 i x) (TestJet v i.succ x) ∂μ :=
      fun i => (lp_pair_left_clm μ h2_le_4 h4_ne_top (TestJet v i.succ) (hTestJet_memLp v i.succ)).choose_spec (z.1 i)
    have h2 :
        (lp_pair_left_clm σ h2_le_ep hep_ne_top (TestTrace v) (hTestTrace_memLp v)).choose z.2.2.val.1 =
          ∫ θ : S, inner ℝ (z.2.2.val.1 θ) (TestTrace v θ) ∂σ :=
      (lp_pair_left_clm σ h2_le_ep hep_ne_top (TestTrace v) (hTestTrace_memLp v)).choose_spec z.2.2.val.1
    have h3 :
        (lp_pair_left_clm μ h2_le_ep hep_ne_top (TestJet v 0) (hTestJet_memLp v 0)).choose z.2.1 =
          ∫ x : E4, inner ℝ (z.2.1 x) (TestJet v 0 x) ∂μ :=
      (lp_pair_left_clm μ h2_le_ep hep_ne_top (TestJet v 0) (hTestJet_memLp v 0)).choose_spec z.2.1
    change (∑ i : Fin 4,
        (lp_pair_left_clm μ h2_le_4 h4_ne_top (TestJet v i.succ) (hTestJet_memLp v i.succ)).choose (z.1 i)) -
      (lp_pair_left_clm σ h2_le_ep hep_ne_top (TestTrace v) (hTestTrace_memLp v)).choose z.2.2.val.1 -
      (lp_pair_left_clm μ h2_le_ep hep_ne_top (TestJet v 0) (hTestJet_memLp v 0)).choose z.2.1 = _
    rw [h2, h3]
    congr 2
    exact Finset.sum_congr rfl fun i _ => h1 i
  let Z : Submodule ℝ (Coeff × Data) := ⨅ v : I → H, LinearMap.ker (greenFunctional v).toLinearMap
  have hZSet : (Z : Set (Coeff × Data)) = {z | IsGreen z} := by
    ext z
    simp only [Z, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, Set.mem_ofPred_eq, IsGreen]
    constructor
    · intro h v
      have hv := h v
      rw [hGreenVal v z] at hv
      linarith
    · intro h v
      rw [hGreenVal v z, h v]
      ring
  have hZClosed : IsClosed (Z : Set (Coeff × Data)) := by
    have hInter : (Z : Set (Coeff × Data)) = ⋂ v : I → H, (greenFunctional v) ⁻¹' {0} := by
      ext z
      simp only [Z, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    rw [hInter]
    exact isClosed_iInter fun v => isClosed_singleton.preimage (greenFunctional v).continuous
  have hZComplete : CompleteSpace Z := hZClosed.completeSpace_coe
  have hZGreen : ∀ z : Z, IsGreen z.val := by
    intro z
    have hz : z.val ∈ (Z : Set (Coeff × Data)) := z.property
    rwa [hZSet] at hz
  have hDefectZero : ∀ z : Z, z.val.2 ∈ Ya := by
    intro z
    change defect z.val.2 = 0
    rw [hDefect z.val.2]
    let w : D := (∫ x : E4, z.val.2.1 x ∂μ) + (∫ θ : S, z.val.2.2.val.1 θ ∂σ)
    have hInt1 : Integrable (z.val.2.1 : E4 → D) μ :=
      memLp_one_iff_integrable.mp ((Lp.memLp z.val.2.1).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ ep))
    have hInt2 : Integrable (z.val.2.2.val.1 : S → D) σ :=
      memLp_one_iff_integrable.mp ((Lp.memLp z.val.2.2.val.1).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ ep))
    have hCoordZero : ∀ a : I, inner ℝ (basis a) w = 0 := by
      intro a
      classical
      let va : I → H := fun j => if j = a then constant 1 else 0
      have hGradZero : ∀ i : Fin 4, TestJet va i.succ =ᵐ[μ] fun _ : E4 => (0 : D) := by
        intro i
        have hEach : ∀ j : I, (((va j).val i.succ : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] fun _ => (0 : ℝ) := by
          intro j
          by_cases hja : j = a
          · have hv : (va j).val i.succ = 0 := by simp [va, hja, hConst1.2.2 i]
            rw [hv]
            exact Lp.coeFn_zero ℝ 2 μ
          · have hv : (va j).val i.succ = 0 := by simp [va, hja]
            rw [hv]
            exact Lp.coeFn_zero ℝ 2 μ
        filter_upwards [ae_all_iff.mpr hEach] with x hx
        change ∑ j : I, ((va j).val i.succ : Lp ℝ 2 μ) x • basis j = 0
        exact Finset.sum_eq_zero fun j _ => by rw [hx j, zero_smul]
      have hValConst : TestJet va 0 =ᵐ[μ] fun _ : E4 => basis a := by
        have hEach : ∀ j : I, (((va j).val 0 : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ]
            fun _ => if j = a then (1 : ℝ) else 0 := by
          intro j
          by_cases hja : j = a
          · subst hja
            simpa [va] using hConst1.1
          · have hv : (va j).val 0 = 0 := by simp [va, hja]
            rw [hv]
            filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
            simpa [hja] using hx
        filter_upwards [ae_all_iff.mpr hEach] with x hx
        change ∑ j : I, ((va j).val 0 : Lp ℝ 2 μ) x • basis j = basis a
        calc
          ∑ j : I, ((va j).val 0 : Lp ℝ 2 μ) x • basis j
              = ∑ j : I, (if j = a then (1 : ℝ) else 0) • basis j :=
                Finset.sum_congr rfl fun j _ => by rw [hx j]
          _ = basis a := by simp
      have hTrConst : TestTrace va =ᵐ[σ] fun _ : S => basis a := by
        have hEach : ∀ j : I, ((trace (va j) : Lp ℝ 2 σ) : S → ℝ) =ᵐ[σ]
            fun _ => if j = a then (1 : ℝ) else 0 := by
          intro j
          by_cases hja : j = a
          · subst hja
            simpa [va] using hConst1.2.1
          · have hv : trace (va j) = 0 := by simp [va, hja]
            rw [hv]
            filter_upwards [Lp.coeFn_zero ℝ 2 σ] with θ hθ
            simpa [hja] using hθ
        filter_upwards [ae_all_iff.mpr hEach] with θ hθ
        change ∑ j : I, (trace (va j) : Lp ℝ 2 σ) θ • basis j = basis a
        calc
          ∑ j : I, (trace (va j) : Lp ℝ 2 σ) θ • basis j
              = ∑ j : I, (if j = a then (1 : ℝ) else 0) • basis j :=
                Finset.sum_congr rfl fun j _ => by rw [hθ j]
          _ = basis a := by simp
      have hG := hZGreen z va
      have hLHS : (∑ i : Fin 4, ∫ x : E4, inner ℝ (z.val.1 i x) (TestJet va i.succ x) ∂μ) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hZeroInt : (∫ x : E4, inner ℝ (z.val.1 i x) (TestJet va i.succ x) ∂μ) =
            ∫ x : E4, (0 : ℝ) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hGradZero i] with x hx
          rw [hx, inner_zero_right]
        rw [hZeroInt, integral_zero]
      have hBulk : (∫ x : E4, inner ℝ (z.val.2.1 x) (TestJet va 0 x) ∂μ) =
          inner ℝ (basis a) (∫ x : E4, z.val.2.1 x ∂μ) := by
        calc
          ∫ x : E4, inner ℝ (z.val.2.1 x) (TestJet va 0 x) ∂μ
              = ∫ x : E4, (innerSL ℝ (basis a)) (z.val.2.1 x) ∂μ := by
                refine integral_congr_ae ?_
                filter_upwards [hValConst] with x hx
                rw [hx, real_inner_comm]
                rfl
          _ = (innerSL ℝ (basis a)) (∫ x : E4, z.val.2.1 x ∂μ) :=
                (innerSL ℝ (basis a)).integral_comp_comm hInt1
          _ = inner ℝ (basis a) (∫ x : E4, z.val.2.1 x ∂μ) := rfl
      have hBdry : (∫ θ : S, inner ℝ (z.val.2.2.val.1 θ) (TestTrace va θ) ∂σ) =
          inner ℝ (basis a) (∫ θ : S, z.val.2.2.val.1 θ ∂σ) := by
        calc
          ∫ θ : S, inner ℝ (z.val.2.2.val.1 θ) (TestTrace va θ) ∂σ
              = ∫ θ : S, (innerSL ℝ (basis a)) (z.val.2.2.val.1 θ) ∂σ := by
                refine integral_congr_ae ?_
                filter_upwards [hTrConst] with θ hθ
                rw [hθ, real_inner_comm]
                rfl
          _ = (innerSL ℝ (basis a)) (∫ θ : S, z.val.2.2.val.1 θ ∂σ) :=
                (innerSL ℝ (basis a)).integral_comp_comm hInt2
          _ = inner ℝ (basis a) (∫ θ : S, z.val.2.2.val.1 θ ∂σ) := rfl
      rw [hLHS, hBulk, hBdry] at hG
      change inner ℝ (basis a) ((∫ x : E4, z.val.2.1 x ∂μ) + (∫ θ : S, z.val.2.2.val.1 θ ∂σ)) = 0
      rw [inner_add_right]
      linarith
    have hRep : w = ∑ a : I, inner ℝ (basis a) w • basis a := by
      have hr := (basis.sum_repr w).symm
      refine hr.trans (Finset.sum_congr rfl fun a _ => ?_)
      rw [basis.repr_apply_apply]
    change w = 0
    rw [hRep]
    exact Finset.sum_eq_zero fun a _ => by rw [hCoordZero a, zero_smul]
  let ForceLin : Z →ₗ[ℝ] Ya :=
    { toFun := fun z => ⟨z.val.2, hDefectZero z⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Force : Z →L[ℝ] Ya :=
    ⟨ForceLin, (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  have hForceProps : ∀ z : Z, (Force z).val = z.val.2 ∧ ‖Force z‖ ≤ ‖z‖ := fun z =>
    ⟨rfl, norm_snd_le z.val⟩
  have hSmoothInZ :
      ∀ a : Fin 4 → E4 → D, (∀ i, ContDiff ℝ ∞ (a i)) →
        let div := fun x : E4 => ∑ i : Fin 4, fderiv ℝ (a i) x (b i)
        let normal := fun θ : S => ∑ i : Fin 4, inner ℝ (b i) (θ : E4) • a i (θ : E4)
        ∀ (a₄ : Coeff) (f : U) (h : Trace),
          (∀ i, (fun x => a₄ i x) =ᵐ[μ] a i) →
          (fun x => f x) =ᵐ[μ] (fun x => -div x) →
          (fun θ => h.val.1 θ) =ᵐ[σ] normal →
          ∃ z : Z, z.val = (a₄, (f, h)) ∧ (Force z).val = (f, h) := by
    intro a ha div normal a₄ f h ha₄ hf hh
    let z0 : Coeff × Data := (a₄, (f, h))
    have hSmoothZero : ∀ v : I → H,
        (∀ j : I, ∃ φ : E4 → ℝ, ContDiff ℝ ∞ φ ∧
          (((v j).val 0 : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] φ ∧
          ∀ i : Fin 4, (((v j).val i.succ : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] fun x => fderiv ℝ φ x (b i)) →
        greenFunctional v z0 = 0 := by
      intro v hv
      let φ : I → E4 → ℝ := fun j => (hv j).choose
      have hφ_cd : ∀ j : I, ContDiff ℝ ∞ (φ j) := fun j => (hv j).choose_spec.1
      have hφ_val : ∀ j : I, (((v j).val 0 : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] φ j :=
        fun j => (hv j).choose_spec.2.1
      have hφ_grad : ∀ (j : I) (i : Fin 4),
          (((v j).val i.succ : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] fun x => fderiv ℝ (φ j) x (b i) :=
        fun j => (hv j).choose_spec.2.2
      have hφ_trace : ∀ j : I, ((trace (v j) : Lp ℝ 2 σ) : S → ℝ) =ᵐ[σ] fun θ : S => φ j (θ : E4) :=
        fun j => hSmoothTrace (v j) (φ j) (hφ_cd j) (hφ_val j) (hφ_grad j)
      have hLHS : (∑ i : Fin 4, ∫ x : E4, inner ℝ (a₄ i x) (TestJet v i.succ x) ∂μ) =
          ∑ i : Fin 4, ∫ x : E4, inner ℝ (a i x) (sumCoord (fun j => fderiv ℝ (φ j) x (b i))) ∂μ := by
        refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
        filter_upwards [ha₄ i, ae_all_iff.mpr (fun j => hφ_grad j i)] with x hxa hxg
        rw [hxa]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by dsimp only; rw [hxg j]
      have hBdry : (∫ θ : S, inner ℝ (h.val.1 θ) (TestTrace v θ) ∂σ) =
          ∫ θ : S, inner ℝ (normal θ) (sumCoord (fun j => φ j (θ : E4))) ∂σ := by
        refine integral_congr_ae ?_
        filter_upwards [hh, ae_all_iff.mpr hφ_trace] with θ hθ htr
        rw [hθ]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by dsimp only; rw [htr j]
      have hBulk : (∫ x : E4, inner ℝ (f x) (TestJet v 0 x) ∂μ) =
          ∫ x : E4, inner ℝ (-div x) (sumCoord (fun j => φ j x)) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hf, ae_all_iff.mpr hφ_val] with x hxf hxv
        rw [hxf]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by dsimp only; rw [hxv j]
      rw [hGreenVal v z0]
      change (∑ i : Fin 4, ∫ x : E4, inner ℝ (a₄ i x) (TestJet v i.succ x) ∂μ) -
          (∫ θ : S, inner ℝ (h.val.1 θ) (TestTrace v θ) ∂σ) -
          (∫ x : E4, inner ℝ (f x) (TestJet v 0 x) ∂μ) = 0
      rw [hLHS, hBdry, hBulk, smooth_one_form_green_identity (fun j => basis j) a ha φ hφ_cd]
      ring
    have hContTest : Continuous (fun v : I → H => greenFunctional v z0) := by
      have hEq : (fun v : I → H => greenFunctional v z0) =
          fun v : I → H =>
            (∑ i : Fin 4, ∫ x : E4, inner ℝ (a₄ i x) (TestJet v i.succ x) ∂μ) -
              (∫ θ : S, inner ℝ (h.val.1 θ) (TestTrace v θ) ∂σ) -
              (∫ x : E4, inner ℝ (f x) (TestJet v 0 x) ∂μ) := by
        funext v
        exact hGreenVal v z0
      rw [hEq]
      have hCont1 : Continuous (fun v : I → H =>
          ∑ i : Fin 4, ∫ x : E4, inner ℝ (a₄ i x) (TestJet v i.succ x) ∂μ) := by
        refine continuous_finsetSum Finset.univ fun i _ => ?_
        have hMap : Continuous (fun v : I → H => fun j : I => ((v j).val i.succ : Lp ℝ 2 μ)) :=
          continuous_pi fun j =>
            (PiLp.continuous_apply 2 (fun _ : Fin 5 => Lp ℝ 2 μ) i.succ).comp
              (continuous_subtype_val.comp (continuous_apply j))
        exact (continuous_pair_sumCoord μ (fun j => basis j) (a₄ i)
          ((Lp.memLp (a₄ i)).mono_exponent h2_le_4)).comp hMap
      have hCont2 : Continuous (fun v : I → H =>
          ∫ θ : S, inner ℝ (h.val.1 θ) (TestTrace v θ) ∂σ) := by
        have hMap : Continuous (fun v : I → H => fun j : I => trace (v j)) :=
          continuous_pi fun j => trace.continuous.comp (continuous_apply j)
        exact (continuous_pair_sumCoord σ (fun j => basis j) (h.val.1)
          ((Lp.memLp h.val.1).mono_exponent h2_le_ep)).comp hMap
      have hCont3 : Continuous (fun v : I → H =>
          ∫ x : E4, inner ℝ (f x) (TestJet v 0 x) ∂μ) := by
        have hMap : Continuous (fun v : I → H => fun j : I => ((v j).val 0 : Lp ℝ 2 μ)) :=
          continuous_pi fun j =>
            (PiLp.continuous_apply 2 (fun _ : Fin 5 => Lp ℝ 2 μ) 0).comp
              (continuous_subtype_val.comp (continuous_apply j))
        exact (continuous_pair_sumCoord μ (fun j => basis j) f
          ((Lp.memLp f).mono_exponent h2_le_ep)).comp hMap
      exact (hCont1.sub hCont2).sub hCont3
    have hMemZ : z0 ∈ (Z : Set (Coeff × Data)) := by
      rw [hZSet]
      intro v
      have hSeq : ∀ j : I, ∃ seq : ℕ → H,
          (∀ n : ℕ, ∃ φ : E4 → ℝ, ContDiff ℝ ∞ φ ∧
            (((seq n).val 0 : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] φ ∧
            ∀ i : Fin 4, (((seq n).val i.succ : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] fun x => fderiv ℝ φ x (b i)) ∧
          Tendsto seq atTop (𝓝 (v j)) := by
        intro j
        have hvj : (v j).val ∈ closure {a : PiLp 2 (fun _ : Fin 5 => Lp ℝ 2 μ) |
            ∃ φ : E4 → ℝ, ContDiff ℝ ∞ φ ∧
            ((a 0 : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] φ ∧
            ∀ i : Fin 4, ((a i.succ : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ] fun x => fderiv ℝ φ x (b i)} := by
          rw [← hH_closure]
          exact (v j).property
        obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp hvj
        refine ⟨fun n => ⟨s n, by change s n ∈ (H : Set _); rw [hH_closure]; exact subset_closure (hs_mem n)⟩,
          fun n => hs_mem n, tendsto_subtype_rng.mpr hs_lim⟩
      let Vseq : ℕ → I → H := fun n j => (hSeq j).choose n
      have hVseq_lim : Tendsto Vseq atTop (𝓝 v) :=
        tendsto_pi_nhds.mpr fun j => (hSeq j).choose_spec.2
      have hVseq_zero : ∀ n : ℕ, greenFunctional (Vseq n) z0 = 0 :=
        fun n => hSmoothZero (Vseq n) fun j => (hSeq j).choose_spec.1 n
      have hLim : Tendsto (fun n => greenFunctional (Vseq n) z0) atTop (𝓝 (greenFunctional v z0)) :=
        (hContTest.tendsto v).comp hVseq_lim
      have hLim0 : Tendsto (fun n => greenFunctional (Vseq n) z0) atTop (𝓝 0) := by
        simpa only [hVseq_zero] using tendsto_const_nhds
      have hv0 : greenFunctional v z0 = 0 := tendsto_nhds_unique hLim hLim0
      rw [hGreenVal v z0] at hv0
      linarith
    exact ⟨⟨z0, hMemZ⟩, rfl, rfl⟩
  let Z0 := LinearMap.ker Force.toLinearMap
  have hToGateMem : ∀ a : Z0, a.val.val.1 ∈ Gate := by
    intro a
    change a.val.val.1 ∈ (Gate : Set Coeff)
    rw [hGateSet]
    intro u hu _hcs
    let c : Coeff := a.val.val.1
    have hDataZero : a.val.val.2 = 0 := by
      have ha0 : Force a.val = 0 := a.property
      exact congrArg Subtype.val ha0
    have hGreenZero : ∀ v : I → H,
        (∑ i : Fin 4, ∫ x : E4, inner ℝ (c i x) (TestJet v i.succ x) ∂μ) = 0 := by
      intro v
      have hG := hZGreen a.val v
      have h1 : a.val.val.2.1 = 0 := congrArg Prod.fst hDataZero
      have h2 : a.val.val.2.2.val.1 = 0 := by
        have hTr : a.val.val.2.2 = 0 := congrArg Prod.snd hDataZero
        exact congrArg (fun t : Trace => t.val.1) hTr
      have hInt1 : (∫ x : E4, inner ℝ (a.val.val.2.1 x) (TestJet v 0 x) ∂μ) = 0 := by
        rw [h1]
        have hZ : (∫ x : E4, inner ℝ ((0 : U) x) (TestJet v 0 x) ∂μ) = ∫ x : E4, (0 : ℝ) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_zero D ep μ] with x hx
          rw [hx, Pi.zero_apply, inner_zero_left]
        rw [hZ, integral_zero]
      have hInt2 : (∫ θ : S, inner ℝ (a.val.val.2.2.val.1 θ) (TestTrace v θ) ∂σ) = 0 := by
        rw [h2]
        have hZ : (∫ θ : S, inner ℝ ((0 : Lp D ep σ) θ) (TestTrace v θ) ∂σ) =
            ∫ θ : S, (0 : ℝ) ∂σ := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_zero D ep σ] with θ hθ
          rw [hθ, Pi.zero_apply, inner_zero_left]
        rw [hZ, integral_zero]
      rw [hInt1, hInt2, add_zero] at hG
      exact hG
    let valInt : D := ∫ x : E4, (∑ i : Fin 4, br (c i x) (fderiv ℝ u x (b i))) ∂μ
    have hIntTerm : ∀ i : Fin 4, Integrable (fun x : E4 => br (c i x) (fderiv ℝ u x (b i))) μ :=
      fun i => bilinear_clm_integrable br c u hu i
    have hIntSum : Integrable (fun x : E4 => ∑ i : Fin 4, br (c i x) (fderiv ℝ u x (b i))) μ :=
      integrable_finsetSum Finset.univ fun i _ => hIntTerm i
    have hInnerSelf : inner ℝ valInt valInt = 0 := by
      let ξ : D := valInt
      let Tξ : D →L[ℝ] D := br.flip ξ
      let w : E4 → D := fun x => Tξ (u x)
      have hw_cd : ContDiff ℝ ∞ w := Tξ.contDiff.comp hu
      have hw_deriv : ∀ (x : E4) (i : Fin 4),
          fderiv ℝ w x (b i) = br (fderiv ℝ u x (b i)) ξ := by
        intro x i
        have hd := Tξ.hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt
        change HasFDerivAt w _ x at hd
        rw [hd.fderiv]
        rfl
      let φ : I → E4 → ℝ := fun j x => inner ℝ (basis j) (w x)
      have hφ_cd : ∀ j : I, ContDiff ℝ ∞ (φ j) :=
        fun j => (innerSL ℝ (basis j)).contDiff.comp hw_cd
      have hφ_deriv : ∀ (j : I) (x : E4) (i : Fin 4),
          fderiv ℝ (φ j) x (b i) = inner ℝ (basis j) (fderiv ℝ w x (b i)) := by
        intro j x i
        have hd := (innerSL ℝ (basis j)).hasFDerivAt.comp x (hw_cd.differentiable (by simp) x).hasFDerivAt
        change HasFDerivAt (φ j) _ x at hd
        rw [hd.fderiv]
        rfl
      have hφ_mem0 : ∀ j : I, MemLp (φ j) 2 μ := fun j => continuous_memLp_ball (hφ_cd j).continuous 2
      have hφ_mem1 : ∀ (j : I) (i : Fin 4), MemLp (fun x => fderiv ℝ (φ j) x (b i)) 2 μ :=
        fun j i => continuous_memLp_ball
          (((hφ_cd j).continuous_fderiv (by simp)).clm_apply continuous_const) 2
      let vA : I → PiLp 2 (fun _ : Fin 5 => Lp ℝ 2 μ) := fun j =>
        WithLp.toLp 2 (Fin.cases ((hφ_mem0 j).toLp (φ j))
          (fun i => (hφ_mem1 j i).toLp (fun x => fderiv ℝ (φ j) x (b i))))
      have hvA_mem : ∀ j : I, vA j ∈ (H : Set (PiLp 2 (fun _ : Fin 5 => Lp ℝ 2 μ))) := by
        intro j
        rw [hH_closure]
        refine subset_closure ⟨φ j, hφ_cd j, (hφ_mem0 j).coeFn_toLp, fun i => (hφ_mem1 j i).coeFn_toLp⟩
      let v : I → H := fun j => ⟨vA j, hvA_mem j⟩
      have hTestGrad : ∀ i : Fin 4, TestJet v i.succ =ᵐ[μ] fun x : E4 => br (fderiv ℝ u x (b i)) ξ := by
        intro i
        have hEach : ∀ j : I, (((v j).val i.succ : Lp ℝ 2 μ) : E4 → ℝ) =ᵐ[μ]
            fun x => fderiv ℝ (φ j) x (b i) :=
          fun j => (hφ_mem1 j i).coeFn_toLp
        filter_upwards [ae_all_iff.mpr hEach] with x hx
        change ∑ j : I, ((v j).val i.succ : Lp ℝ 2 μ) x • basis j = br (fderiv ℝ u x (b i)) ξ
        calc
          ∑ j : I, ((v j).val i.succ : Lp ℝ 2 μ) x • basis j
              = ∑ j : I, fderiv ℝ (φ j) x (b i) • basis j :=
                Finset.sum_congr rfl fun j _ => by rw [hx j]
          _ = ∑ j : I, inner ℝ (basis j) (fderiv ℝ w x (b i)) • basis j :=
                Finset.sum_congr rfl fun j _ => by rw [hφ_deriv j x i]
          _ = ∑ j : I, (basis.repr (fderiv ℝ w x (b i)) j) • basis j :=
                Finset.sum_congr rfl fun j _ => by rw [basis.repr_apply_apply]
          _ = fderiv ℝ w x (b i) := basis.sum_repr (fderiv ℝ w x (b i))
          _ = br (fderiv ℝ u x (b i)) ξ := hw_deriv x i
      calc
        inner ℝ valInt ξ
            = inner ℝ ξ valInt := real_inner_comm _ _
        _ = (innerSL ℝ ξ) (∫ x : E4, (∑ i : Fin 4, br (c i x) (fderiv ℝ u x (b i))) ∂μ) := rfl
        _ = ∫ x : E4, (innerSL ℝ ξ) (∑ i : Fin 4, br (c i x) (fderiv ℝ u x (b i))) ∂μ :=
              ((innerSL ℝ ξ).integral_comp_comm hIntSum).symm
        _ = ∫ x : E4, (∑ i : Fin 4, inner ℝ (br (c i x) (fderiv ℝ u x (b i))) ξ) ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              change inner ℝ ξ (∑ i : Fin 4, br (c i x) (fderiv ℝ u x (b i))) = _
              rw [real_inner_comm, sum_inner]
        _ = ∑ i : Fin 4, ∫ x : E4, inner ℝ (br (c i x) (fderiv ℝ u x (b i))) ξ ∂μ :=
              integral_finsetSum Finset.univ fun i _ =>
                (((innerSL ℝ ξ).comp (ContinuousLinearMap.id ℝ D)).integrable_comp (hIntTerm i)).congr
                  (Eventually.of_forall fun x => real_inner_comm _ _)
        _ = ∑ i : Fin 4, ∫ x : E4, inner ℝ (c i x) (TestJet v i.succ x) ∂μ := by
              refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
              filter_upwards [hTestGrad i] with x hx
              rw [hx, hbr_adj]
        _ = 0 := hGreenZero v
    exact inner_self_eq_zero.mp hInnerSelf
  let ToGateLin : Z0 →ₗ[ℝ] Gate :=
    { toFun := fun a => ⟨a.val.val.1, hToGateMem a⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ToGate : Z0 →L[ℝ] Gate :=
    ⟨ToGateLin, (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  let Correct : Gate → Z →L[ℝ] Wa := fun c => (Sol c).comp Force
  refine ⟨Z, hZSet, hZClosed, hZComplete, Force, hForceProps, hSmoothInZ, ToGate, Correct,
    fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro c hc z
    let y : Ya := Force z
    let u : Wa := Correct c z
    have hSmall := hSol1 c hc
    have hNormY : ‖u.val.val‖ ≤ K * ‖y.val‖ := hSmall.2.2.2.1 y
    have hProps := hSmall.2.2.2.2 y
    have hNormZ : ‖u.val.val‖ ≤ K * ‖z‖ :=
      hNormY.trans (mul_le_mul_of_nonneg_left (hForceProps z).2 hK_nn)
    have hLapZero : lapV u.val + (Pbr c u).val.1 - z.val.2.1 = 0 :=
      sub_eq_zero.mpr hProps.2.1
    refine ⟨hNormZ, hProps.1, hProps.2.2.1, hLapZero, fun v => ?_⟩
    have hG := hZGreen z v
    have hW := hProps.2.2.2 v
    have hIntZ1 : ∀ i : Fin 4, Integrable (fun x : E4 => inner ℝ (z.val.1 i x) (TestJet v i.succ x)) μ :=
      fun i => (inner_L2_integrable_and_bound ((Lp.memLp (z.val.1 i)).mono_exponent h2_le_4)
        (hTestJet_memLp v i.succ)).1
    have hIntU1 : ∀ i : Fin 4, Integrable (fun x : E4 => inner ℝ (u.val.val.2.1 i x) (TestJet v i.succ x)) μ :=
      fun i => (inner_L2_integrable_and_bound ((Lp.memLp (u.val.val.2.1 i)).mono_exponent h2_le_ep)
        (hTestJet_memLp v i.succ)).1
    have hIntZ2 : Integrable (fun x : E4 => inner ℝ (z.val.2.1 x) (TestJet v 0 x)) μ :=
      (inner_L2_integrable_and_bound ((Lp.memLp z.val.2.1).mono_exponent h2_le_ep)
        (hTestJet_memLp v 0)).1
    have hIntR : Integrable (fun x : E4 => inner ℝ (R c.val u x) (TestJet v 0 x)) μ :=
      (inner_L2_integrable_and_bound ((hPbr_all c u).1.mono_exponent h2_le_ep)
        (hTestJet_memLp v 0)).1
    have hSumSplit :
        (∑ i : Fin 4, ∫ x : E4, inner ℝ (z.val.1 i x + u.val.val.2.1 i x) (TestJet v i.succ x) ∂μ) =
          (∑ i : Fin 4, ∫ x : E4, inner ℝ (z.val.1 i x) (TestJet v i.succ x) ∂μ) +
          (∑ i : Fin 4, ∫ x : E4, inner ℝ (u.val.val.2.1 i x) (TestJet v i.succ x) ∂μ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_add (hIntZ1 i) (hIntU1 i)]
      exact integral_congr_ae (Eventually.of_forall fun x => inner_add_left _ _ _)
    have hSubSplit :
        (∫ x : E4, inner ℝ (z.val.2.1 x - R c.val u x) (TestJet v 0 x) ∂μ) =
          (∫ x : E4, inner ℝ (z.val.2.1 x) (TestJet v 0 x) ∂μ) -
          (∫ x : E4, inner ℝ (R c.val u x) (TestJet v 0 x) ∂μ) := by
      rw [← integral_sub hIntZ2 hIntR]
      exact integral_congr_ae (Eventually.of_forall fun x => inner_sub_left _ _ _)
    change (∑ i : Fin 4, ∫ x : E4, inner ℝ (u.val.val.2.1 i x) (TestJet v i.succ x) ∂μ) =
      -(∫ θ : S, inner ℝ (z.val.2.2.val.1 θ) (TestTrace v θ) ∂σ) -
      (∫ x : E4, inner ℝ (z.val.2.1 x - R c.val u x) (TestJet v 0 x) ∂μ) at hW
    rw [hSumSplit, hG, hW, hSubSplit]
    ring
  · intro c a t hc ha hct hc_deriv ha_deriv
    exact hSolDeriv (fun s => ToGate (c s)) (fun s => Force (a s)) t hc ha hct hc_deriv ha_deriv


private def inheritedTerm (name : Lean.Name) (offset : Nat) (args : Array Lean.Name) :
    Lean.Elab.Tactic.TacticM Lean.Expr := do
  let ctx ← Lean.getLCtx
  let some decl := ctx.findFromUserName? name |
    throwError s!"Unknown inherited fact {name}"
  let mut value := Lean.Expr.fvar decl.fvarId
  for _ in [:offset] do
    value := Lean.Expr.proj ``And 1 value
  for arg in args do
    let some x := ctx.findFromUserName? arg |
      throwError s!"Unknown inherited argument {arg}"
    value := Lean.mkApp value (.fvar x.fvarId)
  return value

private def inheritedConjunct (name : Lean.Name) (offset : Nat) :
    Lean.Elab.Tactic.TacticM Lean.Expr := do
  return Lean.Expr.proj ``And 0 (← inheritedTerm name offset #[])

private def forwardConjuncts (name : Lean.Name) (offset count : Nat) :
    Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let mut target ← goal.getType
    let mut inherited ← inheritedTerm name offset #[]
    let mut fields : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
    for _ in [:count] do
      let targetHead ← Lean.Meta.whnf target
      let args := targetHead.getAppArgs
      unless targetHead.getAppFn.isConstOf ``And && args.size == 2 do
        throwError s!"Expected a conjunction while extending {name}"
      fields := fields.push (args[0]!, args[1]!, Lean.Expr.proj ``And 0 inherited)
      target := args[1]!
      inherited := Lean.Expr.proj ``And 1 inherited
    let rest ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar target
    let mut value := rest
    for (leftType, rightType, left) in fields.reverse do
      value := Lean.mkAppN (Lean.mkConst ``And.intro) #[leftType, rightType, left, value]
    goal.assign value
    Lean.Elab.Tactic.replaceMainGoal [rest.mvarId!]

private def forwardWitness (name : Lean.Name) (offset : Nat) (args : Array Lean.Name)
    (witness evidence : Lean.Name) : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let inherited ← inheritedTerm name offset args
    let src ← Lean.Meta.whnf (← Lean.Meta.inferType inherited)
    let dst ← Lean.Meta.whnf (← goal.getType)
    let sa := src.getAppArgs
    let da := dst.getAppArgs
    let .const n levels := dst.getAppFn |
      throwError s!"Expected an existential goal while extending {name}"
    unless n == ``Exists && src.getAppFn.isConstOf ``Exists && sa.size == 2 && da.size == 2 do
      throwError s!"Expected matched existential heads while extending {name}"
    Lean.Meta.withLocalDecl witness .default da[0]! fun x =>
      Lean.Meta.withLocalDecl evidence .default (Lean.mkApp sa[1]! x).headBeta fun h =>
      do
          let rest ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp da[1]! x).headBeta
          let fn ← Lean.Meta.mkLambdaFVars #[x, h] rest
          let value := Lean.mkAppN (Lean.mkConst ``Exists.imp levels)
            #[da[0]!, sa[1]!, da[1]!, fn, inherited]
          goal.assign value
          Lean.Elab.Tactic.replaceMainGoal [rest.mvarId!]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem the_actual_ball_one_form_supplies_the_compatible_coulomb_input_and_its_correction :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lapC := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dc u i) C x (b i);
  let normalC := fun (u : E4 → ℝ) (θ : S) =>
    fderivWithin ℝ u C (θ : E4) (θ : E4);
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  0 < V ∧
  ∃ (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
    (H : Set A) = Weak ∧ (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧
    (∀ u v : H, (u.val 0 : F) = v.val 0 → u = v) ∧
    (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) ∧
    (∀ (t : ℝ), avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0)) ∧
    (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) ∧
    (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) ∧
    (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
    let test := fun (d : G) (u v : H) =>
      (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
          (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
    ∃ P : Submodule ℝ G,
      (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
      IsClosed (P : Set G) ∧
      ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
        (∀ d : P,
          let u : H := (inverse d).val;
          avg u = 0 ∧
          ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
          (∀ v : H, test d.val u v) ∧
          (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u)) ∧
        (∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a) ∧
        ∀ (p : ℝ) (hp₂ : 2 < p),
          let ep := ENNReal.ofReal p;
          letI : Fact (1 ≤ ep) := ⟨by
            have h : (1 : ℝ) ≤ p := by linarith
            simpa [ep] using ENNReal.ofReal_le_ofReal h⟩;
          let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
          let surf := fun h : E4 → ℝ =>
            (∫⁻ x : S, ENNReal.ofReal (|h (x : E4)| ^ p) ∂σ) +
            ∫⁻ q : S × S, ENNReal.ofReal (|h (q.2 : E4) - h (q.1 : E4)| ^ p /
              (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
          let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
          let W₂ := fun f : E4 → ℝ => N f + (∑ i : Fin 4, N (dc f i)) +
            ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc f i) j);
          ∃ Aₚ > (0 : ℝ),
            (∀ (d₀ : P) (fSmooth hSmooth : E4 → ℝ),
              ContDiff ℝ ∞ fSmooth → ContDiff ℝ ∞ hSmooth →
              surf hSmooth < ⊤ →
              (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
              (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ]
                (fun θ : S => hSmooth (θ : E4)) →
              let u : H := (inverse d₀).val;
              ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
                ContDiffOn ℝ ∞ uSmooth C ∧
                ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
                (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
                EqOn (lapC uSmooth) fSmooth C ∧
                (∀ θ : S, normalC uSmooth θ = hSmooth (θ : E4)) ∧
                ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
                (∫ x : E4, uSmooth x ∂μ) = 0 ∧
                (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
                TendstoUniformlyOn approximants uSmooth atTop C ∧
                (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
                TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C ∧
                MemLp uSmooth ep μ ∧ (∀ i : Fin 4, MemLp (dc uSmooth i) ep μ) ∧
                (∀ i j : Fin 4, MemLp (dc (dc uSmooth i) j) ep μ) ∧
                W₂ uSmooth ≤ Aₚ * (N fSmooth + (surf hSmooth).toReal ^ (1 / p))) ∧
            let BN := fun h : S → ℝ =>
              (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            let Jp := Lp ℝ ep μ;
            (∀ (data : P) (h : S → ℝ),
              let f : E4 → ℝ := (WithLp.ofLp data.val).1;
              MemLp f ep μ → Measurable h → BN h < ⊤ →
              (((WithLp.ofLp data.val).2 : M) : S → ℝ) =ᵐ[σ] h →
              let u : H := (inverse data).val;
              ∃ (U₀ : Jp) (U₁ : Fin 4 → Jp) (U₂ : Fin 4 → Fin 4 → Jp),
                (fun x : E4 => U₀ x) =ᵐ[μ] ((u.val 0 : F) : E4 → ℝ) ∧
                (∀ i : Fin 4, (fun x : E4 => U₁ i x) =ᵐ[μ] ((u.val i.succ : F) : E4 → ℝ)) ∧
                (∀ i j : Fin 4, ∀ ψ : E4 → ℝ,
                  ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, U₂ i j x * ψ x ∂μ) = -(∫ x : E4, U₁ i x * d ψ j x ∂μ)) ∧
                (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                N (fun x : E4 => U₀ x) + (∑ i : Fin 4, N (fun x : E4 => U₁ i x)) +
                  (∑ i : Fin 4, ∑ j : Fin 4, N (fun x : E4 => U₂ i j x)) ≤
                    Aₚ * (N f + (BN h).toReal ^ (1 / p))) ∧
            let C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel;
            letI : MeasurableSpace C₀ := borel C₀;
            letI : BorelSpace C₀ := ⟨rfl⟩;
            let I := Fin (Module.finrank ℝ C₀);
            let basis := stdOrthonormalBasis ℝ C₀;
            let coord := fun (a : I) (z : C₀) => (basis.repr z) a;
            let sumCoord := fun (v : I → ℝ) => ∑ a : I, v a • basis a;
            let VNorm := fun (f : E4 → C₀) => (eLpNorm f ep μ).toReal;
            let VB := fun h : S → C₀ =>
              (∫⁻ x : S, ENNReal.ofReal (‖h x‖ ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (‖h q.2 - h q.1‖ ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            ∃ lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap),
              (∀ (datum : I → P) (a : I), lift datum a = inverse (datum a)) ∧
              (∀ (f : E4 → C₀) (h : S → C₀),
                MemLp f 2 μ → MemLp f ep μ → Measurable h → MemLp h 2 σ → VB h < ⊤ →
                (∫ x : E4, f x ∂μ) + (∫ θ : S, h θ ∂σ) = 0 →
                ∃ datum : I → P,
                  (∀ a : I, (((WithLp.ofLp (datum a).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                    (fun x => coord a (f x))) ∧
                  (∀ a : I, (((WithLp.ofLp (datum a).val).2 : M) : S → ℝ) =ᵐ[σ]
                    (fun θ => -(coord a (h θ)))) ∧
                  let u := fun a : I => (lift datum a).val;
                  let J := fun (v : I → H) (k : Fin 5) (x : E4) =>
                    sumCoord (fun a => ((v a).val k : F) x);
                  let T := fun (v : I → H) (θ : S) => sumCoord (fun a => (trace (v a) : M) θ);
                  let testV := fun (w v : I → H) =>
                    (∑ i : Fin 4, ∫ x : E4, inner ℝ (J w i.succ x) (J v i.succ x) ∂μ) =
                      -(∫ θ : S, inner ℝ (h θ) (T v θ) ∂σ) -
                      (∫ x : E4, inner ℝ (f x) (J v 0 x) ∂μ);
                  (∀ a, avg (u a) = 0) ∧ (∫ x : E4, J u 0 x ∂μ) = 0 ∧
                  (∀ v : I → H, testV u v) ∧
                  (∀ w : I → H, (∀ a, avg (w a) = 0) → (∀ v : I → H, testV w v) → w = u) ∧
                  ∃ (U₀ : E4 → C₀) (U₁ : Fin 4 → E4 → C₀) (U₂ : Fin 4 → Fin 4 → E4 → C₀),
                    U₀ =ᵐ[μ] J u 0 ∧
                    (∀ i : Fin 4, U₁ i =ᵐ[μ] J u i.succ) ∧
                    MemLp U₀ ep μ ∧ (∀ i, MemLp (U₁ i) ep μ) ∧
                    (∀ i j, MemLp (U₂ i j) ep μ) ∧
                    (∀ i j, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                      tsupport ψ ⊆ B →
                      (∫ x : E4, ψ x • U₂ i j x ∂μ) = -(∫ x : E4, d ψ j x • U₁ i x ∂μ)) ∧
                    (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                    VNorm U₀ + (∑ i : Fin 4, VNorm (U₁ i)) +
                      (∑ i : Fin 4, ∑ j : Fin 4, VNorm (U₂ i j)) ≤
                        (Module.finrank ℝ C₀ : ℝ) * Aₚ *
                          (VNorm f + (VB h).toReal ^ (1 / p))) ∧
              let B₀ := Lp C₀ ep σ;
              let B₁ := Lp C₀ ep (σ.prod σ);
              let gap := fun (h : S → C₀) (q : S × S) =>
                ((dS q.1 q.2) ^ ((p + 2) / p))⁻¹ • (h q.2 - h q.1);
              let U := Lp C₀ ep μ;
              let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U));
              let Weak := fun (f g : U) (i : Fin 4) =>
                ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ);
              ∃ (Trace : Submodule ℝ (B₀ × B₁)) (W : Submodule ℝ Jets),
                (Trace : Set (B₀ × B₁)) =
                  {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} ∧
                (W : Set Jets) = {a | (∀ i : Fin 4, Weak a.1 (a.2.1 i) i) ∧
                  (∀ i j : Fin 4, Weak (a.2.1 i) (a.2.2 i j) j)} ∧
                IsClosed (Trace : Set (B₀ × B₁)) ∧ IsClosed (W : Set Jets) ∧
                CompleteSpace Trace ∧ CompleteSpace W ∧ Function.Injective (fun a : W => a.val.1) ∧
                let Data := U × Trace;
                ∃ (defect : Data →L[ℝ] C₀) (avgV : W →L[ℝ] C₀) (lapV : W →L[ℝ] U),
                  (∀ y : Data, defect y =
                    (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)) ∧
                  (∀ a : W, avgV a = V⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) ∧
                  (∀ a : W, lapV a = ∑ i : Fin 4, a.val.2.2 i i) ∧
                  let Ya := LinearMap.ker defect.toLinearMap;
                  let Wa := LinearMap.ker avgV.toLinearMap;
                  IsClosed (Ya : Set Data) ∧ IsClosed (Wa : Set W) ∧
                  CompleteSpace Ya ∧ CompleteSpace Wa ∧
                  ∃ J : Ya →L[ℝ] Wa,
                    (∀ y : Ya, ‖(J y).val.val‖ ≤ 3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ * ‖y.val‖) ∧
                    (∀ y : Ya,
                      let f : E4 → C₀ := y.val.1;
                      let h : S → C₀ := y.val.2.val.1;
                      let a : W := (J y).val;
                      lapV a = y.val.1 ∧
                      ∃ datum : I → P,
                        (∀ j : I, (((WithLp.ofLp (datum j).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                          (fun x => coord j (f x))) ∧
                        (∀ j : I, (((WithLp.ofLp (datum j).val).2 : M) : S → ℝ) =ᵐ[σ]
                          (fun θ => -(coord j (h θ)))) ∧
                        let u := fun j : I => (lift datum j).val;
                        let JH := fun (v : I → H) (k : Fin 5) (x : E4) =>
                          sumCoord (fun j => ((v j).val k : F) x);
                        let TH := fun (v : I → H) (θ : S) => sumCoord (fun j => (trace (v j) : M) θ);
                        ((fun x : E4 => a.val.1 x) =ᵐ[μ] JH u 0) ∧
                        (∀ i : Fin 4, (fun x : E4 => a.val.2.1 i x) =ᵐ[μ] JH u i.succ) ∧
                        (∀ v : I → H,
                          (∑ i : Fin 4, ∫ x : E4, inner ℝ (a.val.2.1 i x) (JH v i.succ x) ∂μ) =
                            -(∫ θ : S, inner ℝ (h θ) (TH v θ) ∂σ) -
                            (∫ x : E4, inner ℝ (f x) (JH v 0 x) ∂μ))) ∧
                    (p < 4 →
                      let bracket := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear;
                      let R := fun (c : Fin 4 → Lp C₀ 4 μ) (a : Wa) (x : E4) =>
                        ∑ i : Fin 4, bracket (c i x) (a.val.val.2.1 i x);
                      let NoFlux := fun (c : Fin 4 → Lp C₀ 4 μ) =>
                        ∀ u : E4 → C₀, ContDiff ℝ ∞ u → HasCompactSupport u →
                          (∫ x : E4, (∑ i : Fin 4, bracket (c i x)
                            (fderiv ℝ u x (b i))) ∂μ) = 0;
                      letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩;
                      letI : NormedAddCommGroup Ya := inferInstance;
                      letI : NormedAddCommGroup Wa := inferInstance;
                      let Coeff := Fin 4 → Lp C₀ 4 μ;
                      letI : NormedAddCommGroup Coeff := inferInstance;
                      letI : NormedSpace ℝ Coeff := inferInstance;
                      let coeffSum := fun c : Coeff => ∑ i : Fin 4, ‖c i‖;
                      ∃ Gate : Submodule ℝ Coeff,
                        letI : NormedAddCommGroup Gate := inferInstance;
                        letI : NormedSpace ℝ Gate := inferInstance;
                        (Gate : Set Coeff) = {c | NoFlux c} ∧ IsClosed (Gate : Set Coeff) ∧
                        ∃ Cbr > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ P : Gate → Wa →L[ℝ] Ya,
                          (∀ c d : Gate, P (c + d) = P c + P d) ∧
                          (∀ (r : ℝ) (c : Gate), P (r • c) = r • P c) ∧
                          (∀ (c : Gate) (a : Wa), MemLp (R c.val a) ep μ ∧ Integrable (R c.val a) μ ∧
                            (∫ x : E4, R c.val a x ∂μ) = 0 ∧
                            (fun x : E4 => (P c a).val.1 x) =ᵐ[μ] R c.val a ∧
                            (P c a).val.2 = 0) ∧
                          (∀ (c : Gate) (x : Wa), ‖(P c x).val‖ ≤ Cbr * coeffSum c.val * ‖x.val.val‖) ∧
                          let Small : Set Gate := {c | coeffSum c.val < ε};
                          let K := 2 * (3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ);
                          IsOpen Small ∧
                          ∃ (N : Gate → Wa →L[ℝ] Wa) (Sol : Gate → Ya →L[ℝ] Wa),
                            (∀ c ∈ Small,
                              (∀ x : Wa, N c (x + J (P c x)) = x ∧ N c x + J (P c (N c x)) = x) ∧
                              (∀ x : Wa, ‖(N c x).val.val‖ ≤ 2 * ‖x.val.val‖) ∧ Sol c = (N c).comp J ∧
                              (∀ y : Ya, ‖(Sol c y).val.val‖ ≤ K * ‖y.val‖) ∧
                              ∀ y : Ya,
                                let a := Sol c y;
                                a = J (y - P c a) ∧
                                lapV a.val + (P c a).val.1 = y.val.1 ∧
                                (∀ a' : Wa, a' = J (y - P c a') → a' = a) ∧
                                let JH := fun (v : I → H) (k : Fin 5) (x : E4) =>
                                  sumCoord (fun j => ((v j).val k : F) x);
                                let TH := fun (v : I → H) (θ : S) =>
                                  sumCoord (fun j => (trace (v j) : M) θ);
                                ∀ v : I → H,
                                  (∑ i : Fin 4, ∫ x : E4,
                                    inner ℝ (a.val.val.2.1 i x) (JH v i.succ x) ∂μ) =
                                    -(∫ θ : S, inner ℝ (y.val.2.val.1 θ) (TH v θ) ∂σ) -
                                    (∫ x : E4, inner ℝ (y.val.1 x - R c.val a x) (JH v 0 x) ∂μ)) ∧
                            (∀ a ∈ Small, ∀ c ∈ Small,
                              Sol a - Sol c = (Sol a).comp ((P c - P a).comp (Sol c)) ∧
                              ∀ y : Ya,
                              ‖(Sol a y - Sol c y).val.val‖ ≤ K ^ 2 * Cbr * coeffSum (c.val - a.val) * ‖y.val‖ ∧
                              ‖(Sol c y - Sol a y + Sol a (P (c - a) (Sol a y))).val.val‖ ≤
                                K ^ 3 * Cbr ^ 2 * (coeffSum (c.val - a.val)) ^ 2 * ‖y.val‖) ∧
                            (∀ a ∈ Small, ∀ y : Ya, ∃ dSol : Gate →L[ℝ] Wa,
                              (∀ h : Gate, dSol h = -(Sol a (P h (Sol a y)))) ∧
                              HasFDerivAt (fun c => Sol c y) dSol a) ∧
                            let TestJet := fun (v : I → H) (k : Fin 5) (x : E4) =>
                              sumCoord (fun j => ((v j).val k : F) x);
                            let TestTrace := fun (v : I → H) (θ : S) =>
                              sumCoord (fun j => (trace (v j) : M) θ);
                            let IsGreen := fun (z : Coeff × Data) =>
                              ∀ v : I → H,
                                (∑ i : Fin 4, ∫ x : E4, inner ℝ (z.1 i x) (TestJet v i.succ x) ∂μ) =
                                  (∫ θ : S, inner ℝ (z.2.2.val.1 θ) (TestTrace v θ) ∂σ) +
                                  (∫ x : E4, inner ℝ (z.2.1 x) (TestJet v 0 x) ∂μ);
                            ∃ Z : Submodule ℝ (Coeff × Data),
                              (Z : Set (Coeff × Data)) = {z | IsGreen z} ∧
                              IsClosed (Z : Set (Coeff × Data)) ∧ CompleteSpace Z ∧
                              ∃ Force : Z →L[ℝ] Ya,
                                (∀ z : Z, (Force z).val = z.val.2 ∧ ‖Force z‖ ≤ ‖z‖) ∧
                                (∀ a : Fin 4 → E4 → C₀, (∀ i, ContDiff ℝ ∞ (a i)) →
                                  let div := fun x : E4 => ∑ i : Fin 4, fderiv ℝ (a i) x (b i);
                                  let normal := fun θ : S =>
                                    ∑ i : Fin 4, inner ℝ (b i) (θ : E4) • a i (θ : E4);
                                  ∀ (a₄ : Coeff) (f : U) (h : Trace),
                                    (∀ i, (fun x => a₄ i x) =ᵐ[μ] a i) →
                                    (fun x => f x) =ᵐ[μ] (fun x => -div x) →
                                    (fun θ => h.val.1 θ) =ᵐ[σ] normal →
                                    ∃ z : Z, z.val = (a₄,(f,h)) ∧ (Force z).val = (f,h)) ∧
                                let Z0 := LinearMap.ker Force.toLinearMap;
                                ∃ (ToGate : Z0 →L[ℝ] Gate) (Correct : Gate → Z →L[ℝ] Wa),
                                  (∀ a : Z0, (ToGate a).val = a.val.val.1) ∧
                                  (∀ c : Gate, Correct c = (Sol c).comp Force) ∧
                                  (∀ c ∈ Small, ∀ z : Z,
                                    let u := Correct c z;
                                    ‖u.val.val‖ ≤ K * ‖z‖ ∧
                                    u = J (Force z - P c u) ∧
                                    (∀ u' : Wa, u' = J (Force z - P c u') → u' = u) ∧
                                    lapV u.val + (P c u).val.1 - z.val.2.1 = 0 ∧
                                    ∀ v : I → H,
                                      (∑ i : Fin 4, ∫ x : E4,
                                        inner ℝ (z.val.1 i x + u.val.val.2.1 i x)
                                          (TestJet v i.succ x) ∂μ) =
                                        ∫ x : E4, inner ℝ (R c.val u x) (TestJet v 0 x) ∂μ) ∧
                                  (∀ (c : ℝ → Z0) (a : ℝ → Z) (t : ℝ) (hc : Gate) (ha : Ya),
                                    ToGate (c t) ∈ Small →
                                    HasDerivAt (fun s => ToGate (c s)) hc t →
                                    HasDerivAt (fun s => Force (a s)) ha t →
                                    HasDerivAt (fun s => Correct (ToGate (c s)) (a s))
                                      (Sol (ToGate (c t))
                                        (ha - P hc (Correct (ToGate (c t)) (a t)))) t)) := by
  intro E4' B' S' μ' σ' F M A G V b' d Smooth Weak C dc lapC normalC normal lap
  have h0 :=
    OriginalCompactCoulombInverseAlongItsActualCoefficientFamily.the_same_actual_coulomb_neumann_inverse_is_stable_along_its_coefficients
  refine ⟨h0.1, ?_⟩
  run_tac forwardWitness `h0 1 #[] `H `hH1
  run_tac forwardWitness `hH1 0 #[] `avg `hH2
  run_tac forwardWitness `hH2 0 #[] `constant `hH3
  run_tac forwardWitness `hH3 0 #[] `trace `hH
  run_tac forwardConjuncts `hH 0 9
  intro test
  run_tac forwardWitness `hH 9 #[] `P `hP
  run_tac forwardConjuncts `hP 0 2
  run_tac forwardWitness `hP 2 #[] `inverse `hInv
  run_tac forwardConjuncts `hInv 0 2
  intro p hp₂ ep dS surf N W₂
  let hExponent : Fact (1 ≤ ep) := ⟨by
    have h : (1 : ℝ) ≤ p := by linarith
    simpa [ep] using ENNReal.ofReal_le_ofReal h⟩
  run_tac forwardWitness `hInv 2 #[`p, `hp₂] `Aₚ `hA
  run_tac forwardConjuncts `hA 0 2
  intro BN Jp
  run_tac forwardConjuncts `hA 2 1
  have hAₚ_pos : 0 < Aₚ := hA.1
  intro C₀' I basis coord sumCoord VNorm VB
  run_tac forwardWitness `hA 3 #[] `lift `hLift
  run_tac forwardConjuncts `hLift 0 2
  intro B₀ B₁ gap U Jets WeakV
  run_tac forwardWitness `hLift 2 #[] `Trace `hT
  run_tac forwardWitness `hT 0 #[] `W `hW
  run_tac forwardConjuncts `hW 0 7
  intro Data
  run_tac forwardWitness `hW 7 #[] `defect `hD
  run_tac forwardWitness `hD 0 #[] `avgV `hAvg
  run_tac forwardWitness `hAvg 0 #[] `lapV `hLap
  run_tac forwardConjuncts `hLap 0 3
  intro Ya Wa
  run_tac forwardConjuncts `hLap 3 4
  run_tac forwardWitness `hLap 7 #[] `J `hJ
  run_tac forwardConjuncts `hJ 0 2
  intro hp₄ bracket R NoFlux Coeff coeffSum
  let hFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  run_tac forwardWitness `hJ 2 #[`hp₄] `Gate `hGate
  run_tac forwardConjuncts `hGate 0 2
  run_tac forwardWitness `hGate 2 #[] `Cbr `hCbr
  run_tac forwardConjuncts `hCbr 0 1
  run_tac forwardWitness `hCbr 1 #[] `ε `hEps
  run_tac forwardConjuncts `hEps 0 1
  run_tac forwardWitness `hEps 1 #[] `Pbr `hPbr
  run_tac forwardConjuncts `hPbr 0 4
  intro Small K
  run_tac forwardConjuncts `hPbr 4 1
  run_tac forwardWitness `hPbr 5 #[] `Nop `hNop
  run_tac forwardWitness `hNop 0 #[] `Sol `hSol
  run_tac forwardConjuncts `hSol 0 3
  let model : Type := C₀
  let idx : Type := Fin (Module.finrank ℝ C₀)
  let ETraceSnd : Type := B₁
  let EJetSnd : Type := Fin 4 → Fin 4 → U
  let instIdxFintype : Fintype idx := inferInstanceAs (Fintype (Fin (Module.finrank ℝ C₀)))
  let modelGroup : NormedAddCommGroup model := inferInstanceAs (NormedAddCommGroup C₀)
  let modelInner : InnerProductSpace ℝ model := inferInstanceAs (InnerProductSpace ℝ C₀)
  let modelComplete : CompleteSpace model := inferInstanceAs (CompleteSpace C₀)
  let instTrSndGroup : NormedAddCommGroup ETraceSnd := inferInstanceAs (NormedAddCommGroup B₁)
  let instTrSndSpace : NormedSpace ℝ ETraceSnd := inferInstanceAs (NormedSpace ℝ B₁)
  let instJetSndGroup : NormedAddCommGroup EJetSnd := inferInstanceAs (NormedAddCommGroup (Fin 4 → Fin 4 → U))
  let instJetSndSpace : NormedSpace ℝ EJetSnd := inferInstanceAs (NormedSpace ℝ (Fin 4 → Fin 4 → U))
  have hbr_adj := originalModelCommutator_inner_adj
  have hConst1 := (hH.2.2.2.2.2.1 1).2
  have hep : ep = ENNReal.ofReal p := rfl
  have hK_nn : 0 ≤ K :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      hAₚ_pos.le)
  run_tac Lean.Elab.Tactic.withMainContext do
    let ctx ← Lean.getLCtx
    let getVar (name : String) : Lean.Elab.Tactic.TacticM Lean.Expr := do
      let some arg := ctx.findFromUserName? (Lean.Name.mkSimple name) |
        throwError s!"unknown forcing input {name}"
      return Lean.Expr.fvar arg.fvarId
    let mut value := Lean.mkConst ``one_form_forcing_from_opaque []
    for name in #["model", "idx", "ETraceSnd", "EJetSnd",
        "instIdxFintype", "modelGroup", "modelInner", "modelComplete",
        "instTrSndGroup", "instTrSndSpace",
        "instJetSndGroup", "instJetSndSpace",
        "basis", "bracket", "hbr_adj",
        "H", "constant", "trace"] do
      value := Lean.Expr.app value (← getVar name)
    value := Lean.Expr.app value (← inheritedConjunct `hH 1)
    value := Lean.Expr.app value (← getVar "hConst1")
    value := Lean.Expr.app value (← inheritedConjunct `hH 8)
    for name in #["p", "hp₂", "ep", "hep", "hExponent", "Trace"] do
      value := Lean.Expr.app value (← getVar name)
    value := Lean.Expr.app value (← inheritedConjunct `hW 4)
    value := Lean.Expr.app value (← getVar "W")
    value := Lean.Expr.app value (← getVar "defect")
    value := Lean.Expr.app value (← inheritedConjunct `hLap 0)
    for name in #["lapV", "Wa", "J", "hFour", "Gate"] do
      value := Lean.Expr.app value (← getVar name)
    value := Lean.Expr.app value (← inheritedConjunct `hGate 0)
    value := Lean.Expr.app value (← getVar "Pbr")
    value := Lean.Expr.app value (← inheritedConjunct `hPbr 2)
    for name in #["Small", "K", "hK_nn", "Nop", "Sol"] do
      value := Lean.Expr.app value (← getVar name)
    value := Lean.Expr.app value (← inheritedConjunct `hSol 0)
    value := Lean.Expr.app value (← inheritedTerm `hSol 3 #[])
    (← Lean.Elab.Tactic.getMainGoal).assign value
    Lean.Elab.Tactic.replaceMainGoal []


end KnotHolonomy.ProofExecution20261113.OriginalCompactCoulombOneFormForcingAndItsSameCorrection
