import KnotHolonomy.ProofExecution20261113.OriginalCodimensionTwoSobolevExtension
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2Mollifier
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateL2MollifierRepresentation
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateMollifierWeakDerivative
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeightedWeakDiracKernelSmoothRepresentative
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000

namespace KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain

private theorem eLpNorm_two_add_le {G : Type*} [NormedAddCommGroup G] {μ : Measure E4}
    {f g : E4 → G} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => f x + g x) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := by
  have hfg : AEStronglyMeasurable (fun x => f x + g x) μ := hf.add hg
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hfg,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    ENNReal.toReal_ofNat]
  calc
    (∫⁻ x, ‖f x + g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        ≤ (∫⁻ x, ((fun y => ‖f y‖ₑ) + (fun y => ‖g y‖ₑ)) x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
          refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          change ‖f x + g x‖ₑ ≤ ‖f x‖ₑ + ‖g x‖ₑ
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_add_le (f x) (g x))
    _ ≤ (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) +
          (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_Lp_add_le hf.enorm hg.enorm (by norm_num : (1 : ℝ) ≤ 2)

private theorem eLpNorm_two_finset_sum_le {ι : Type*} {G : Type*} [NormedAddCommGroup G]
    {μ : Measure E4} (s : Finset ι) {f : ι → E4 → G}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun x => ∑ i ∈ s, f i x) 2 μ ≤ ∑ i ∈ s, eLpNorm (f i) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : (fun _ : E4 => (0 : G)) = 0 := rfl
      rw [h0, eLpNorm_zero]
  | @insert a t hat ih =>
      have ha : AEStronglyMeasurable (f a) μ := hf a (Finset.mem_insert_self a t)
      have ht : ∀ i ∈ t, AEStronglyMeasurable (f i) μ :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsum_meas : AEStronglyMeasurable (fun x => ∑ i ∈ t, f i x) μ :=
        Finset.aestronglyMeasurable_fun_sum t ht
      have heq : (fun x => ∑ i ∈ insert a t, f i x) =
          fun x => f a x + ∑ i ∈ t, f i x := by
        funext x
        exact Finset.sum_insert hat
      rw [heq, Finset.sum_insert hat]
      exact (eLpNorm_two_add_le ha hsum_meas).trans (add_le_add le_rfl (ih ht))

private theorem eLpNorm_withDensity_restrict_le
    {U L : Set E4} {ρ : E4 → ℝ} {Mρ : ℝ}
    (hU : IsOpen U) (hρ_meas : Measurable ρ)
    (hρ_le : ∀ x ∈ L, ρ x ≤ Mρ)
    {G : Type*} [NormedAddCommGroup G] {g : E4 → G}
    (hg_meas_v : AEStronglyMeasurable g (volume : Measure E4))
    (hg_supp : ∀ x ∉ L, g x = 0) :
    eLpNorm g 2 (((volume : Measure E4).withDensity fun x : E4 => ENNReal.ofReal (ρ x)).restrict U) ≤
      (ENNReal.ofReal Mρ) ^ (1 / 2 : ℝ) * eLpNorm g 2 (volume : Measure E4) := by
  let μ := ((volume : Measure E4).withDensity fun x : E4 => ENNReal.ofReal (ρ x)).restrict U
  have hg_meas_μ : AEStronglyMeasurable g μ :=
    (hg_meas_v.mono_ac (withDensity_absolutelyContinuous _ _)).restrict
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_meas_μ,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_meas_v,
    ENNReal.toReal_ofNat]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  change (∫⁻ x in U, ‖g x‖ₑ ^ (2 : ℝ) ∂((volume : Measure E4).withDensity fun x : E4 =>
    ENNReal.ofReal (ρ x))) ≤ _
  have hρ_enn : Measurable (fun x : E4 => ENNReal.ofReal (ρ x)) := ENNReal.measurable_ofReal.comp hρ_meas
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable (volume : Measure E4)
    hρ_enn (fun x => ‖g x‖ₑ ^ (2 : ℝ))
    hU.measurableSet (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    (∫⁻ x in U, ((fun x : E4 => ENNReal.ofReal (ρ x)) * fun x => ‖g x‖ₑ ^ (2 : ℝ)) x ∂volume)
        ≤ ∫⁻ x in U, ENNReal.ofReal Mρ * ‖g x‖ₑ ^ (2 : ℝ) ∂volume := by
          refine setLIntegral_mono' hU.measurableSet fun x _ => ?_
          change ENNReal.ofReal (ρ x) * ‖g x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal Mρ * ‖g x‖ₑ ^ (2 : ℝ)
          by_cases hxL : x ∈ L
          · exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hρ_le x hxL)) zero_le
          · simp [hg_supp x hxL]
    _ ≤ ∫⁻ x : E4, ENNReal.ofReal Mρ * ‖g x‖ₑ ^ (2 : ℝ) ∂volume :=
          setLIntegral_le_lintegral U _
    _ = ENNReal.ofReal Mρ * ∫⁻ x : E4, ‖g x‖ₑ ^ (2 : ℝ) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem memLp_withDensity_restrict_of_memLp
    {U L : Set E4} {ρ : E4 → ℝ} {Mρ : ℝ}
    (hU : IsOpen U) (hρ_meas : Measurable ρ)
    (hρ_le : ∀ x ∈ L, ρ x ≤ Mρ)
    {G : Type*} [NormedAddCommGroup G] {g : E4 → G}
    (hg : MemLp g 2 (volume : Measure E4))
    (hg_supp : ∀ x ∉ L, g x = 0) :
    MemLp g 2 (((volume : Measure E4).withDensity fun x : E4 => ENNReal.ofReal (ρ x)).restrict U) := by
  have hle := eLpNorm_withDensity_restrict_le hU hρ_meas hρ_le hg.aestronglyMeasurable hg_supp
  exact lt_of_le_of_lt hle
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      hg.eLpNorm_lt_top)

private theorem integrable_inner_of_memLp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure E4} {f g : E4 → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x : E4 => inner ℂ (f x) (g x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  change inner ℂ ((hf.toLp f) x) ((hg.toLp g) x) = _
  rw [hx, hy]

private theorem norm_integral_inner_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure E4} {f g : E4 → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x : E4, inner ℂ (f x) (g x) ∂μ‖ ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hEq : (∫ x : E4, inner ℂ (f x) (g x) ∂μ) = inner ℂ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    change inner ℂ (f x) (g x) = inner ℂ ((hf.toLp f) x) ((hg.toLp g) x)
    rw [hx, hy]
  rw [hEq]
  calc
    ‖inner ℂ (hf.toLp f) (hg.toLp g)‖ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := norm_inner_le_norm _ _
    _ = (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by rw [Lp.norm_toLp, Lp.norm_toLp]

private theorem integrable_withDensity_restrict_iff {U : Set E4} {ρ : E4 → ℝ}
    (hU : IsOpen U) (hρ_meas : Measurable ρ) (hρ_pos : ∀ x ∈ U, 0 < ρ x)
    {f : E4 → ℂ} (hf_out : ∀ x ∉ U, f x = 0) :
    Integrable f (((volume : Measure E4).withDensity fun x : E4 => ENNReal.ofReal (ρ x)).restrict U) ↔
      Integrable (fun x : E4 => ρ x • f x) (volume : Measure E4) := by
  have hρ_enn : Measurable (fun x : E4 => ENNReal.ofReal (ρ x)) :=
    ENNReal.measurable_ofReal.comp hρ_meas
  rw [restrict_withDensity hU.measurableSet,
    integrable_withDensity_iff_integrable_smul' hρ_enn
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : E4 => (ENNReal.ofReal (ρ x)).toReal • f x) =ᵐ[(volume : Measure E4).restrict U]
      (fun x : E4 => ρ x • f x) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hxU
    rw [ENNReal.toReal_ofReal (hρ_pos x hxU).le]
  rw [integrable_congr hcongr]
  have hind : U.indicator (fun x : E4 => ρ x • f x) = fun x : E4 => ρ x • f x := by
    funext x
    by_cases hxU : x ∈ U
    · exact Set.indicator_of_mem hxU _
    · rw [Set.indicator_of_notMem hxU, hf_out x hxU, smul_zero]
  change IntegrableOn (fun x : E4 => ρ x • f x) U (volume : Measure E4) ↔ _
  rw [← integrable_indicator_iff hU.measurableSet, hind]

private theorem integral_withDensity_restrict_eq {U : Set E4} {ρ : E4 → ℝ}
    (hU : IsOpen U) (hρ_meas : Measurable ρ) (hρ_pos : ∀ x ∈ U, 0 < ρ x)
    {f : E4 → ℂ} (hf_out : ∀ x ∉ U, f x = 0) :
    (∫ x : E4, f x ∂(((volume : Measure E4).withDensity fun x : E4 =>
        ENNReal.ofReal (ρ x)).restrict U)) =
      ∫ x : E4, ρ x • f x ∂(volume : Measure E4) := by
  have hρ_enn : Measurable (fun x : E4 => ENNReal.ofReal (ρ x)) :=
    ENNReal.measurable_ofReal.comp hρ_meas
  rw [restrict_withDensity hU.measurableSet,
    integral_withDensity_eq_integral_toReal_smul₀ hρ_enn.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  have hcongr : (fun x : E4 => (ENNReal.ofReal (ρ x)).toReal • f x) =ᵐ[(volume : Measure E4).restrict U]
      (fun x : E4 => ρ x • f x) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hxU
    rw [ENNReal.toReal_ofReal (hρ_pos x hxU).le]
  rw [integral_congr_ae hcongr]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hf_out x hx]

private theorem integral_fderiv_basis_eq_zero {F : E4 → ℂ}
    (hF : ContDiff ℝ ∞ F) (hFC : HasCompactSupport F) (i : Fin 4) :
    (∫ x : E4, fderiv ℝ F x (basis i) ∂(volume : Measure E4)) = 0 := by
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < t k := fun k => by positivity
  have ht_le : ∀ k, t k ≤ 1 := fun k => div_le_one_of_le₀ (by linarith) (by positivity)
  have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let G : ℕ → E4 → ℂ := fun k x => (t k)⁻¹ • (F (x + t k • basis i) - F x)
  have hF_int : Integrable F (volume : Measure E4) := hF.continuous.integrable_of_hasCompactSupport hFC
  have hG_int_zero : ∀ k, (∫ x : E4, G k x ∂(volume : Measure E4)) = 0 := by
    intro k
    have hshift : Integrable (fun x : E4 => F (x + t k • basis i)) (volume : Measure E4) :=
      hF_int.comp_add_right (t k • basis i)
    dsimp only [G]
    rw [integral_smul, integral_sub hshift hF_int, integral_add_right_eq_self F (t k • basis i),
      sub_self, smul_zero]
  have hG_meas : ∀ k, AEStronglyMeasurable (G k) (volume : Measure E4) := fun k => by
    have h0 : Continuous (fun x : E4 => x + t k • basis i) := continuous_id.add continuous_const
    have h1 : Continuous (fun x : E4 => F (x + t k • basis i)) := hF.continuous.comp h0
    have h2 : Continuous (fun x : E4 => F (x + t k • basis i) - F x) := h1.sub hF.continuous
    exact (h2.const_smul (t k)⁻¹).aestronglyMeasurable
  have hG_lim : ∀ x : E4, Tendsto (fun k => G k x) atTop (𝓝 (fderiv ℝ F x (basis i))) := by
    intro x
    let γ : ℝ → E4 := fun s => x + s • basis i
    have hγ : HasDerivAt γ (basis i) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s • basis i) ((1 : ℝ) • basis i) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (basis i)
      simpa only [one_smul] using h1.const_add x
    have hγ0 : γ 0 = x := by simp [γ]
    have hFd : HasFDerivAt F (fderiv ℝ F x) (γ 0) := by
      rw [hγ0]
      exact (hF.differentiable (by simp) x).hasFDerivAt
    have hFγ : HasDerivAt (fun s : ℝ => F (γ s)) (fderiv ℝ F x (basis i)) 0 :=
      hFd.comp_hasDerivAt 0 hγ
    have hslope := hFγ.tendsto_slope_zero
    have ht_nhdsNE : Tendsto t atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
        (Eventually.of_forall fun k => (ht_pos k).ne')
    have hcomp : Tendsto (fun k => (t k)⁻¹ • (F (γ (0 + t k)) - F (γ 0))) atTop
        (𝓝 (fderiv ℝ F x (basis i))) := hslope.comp ht_nhdsNE
    refine hcomp.congr fun k => ?_
    dsimp only [G, γ]
    simp only [zero_add, zero_smul, add_zero]
  have hdF_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hdFC : HasCompactSupport (fderiv ℝ F) :=
    hFC.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_subset ℝ)
  obtain ⟨M₀, hM₀⟩ := hdFC.exists_bound_of_continuous hdF_cont
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM_le : ∀ y : E4, ‖fderiv ℝ F y‖ ≤ M := fun y => (hM₀ y).trans (le_max_left M₀ 0)
  let S : Set E4 := tsupport F + Metric.closedBall (0 : E4) ‖basis i‖
  have hS_comp : IsCompact S := IsCompact.add hFC (isCompact_closedBall (0 : E4) ‖basis i‖)
  let bound : E4 → ℝ := S.indicator (fun _ => M * ‖basis i‖)
  have hbound_int : Integrable bound (volume : Measure E4) :=
    (integrable_indicator_iff hS_comp.isClosed.measurableSet).mpr
      (integrableOn_const (hs := hS_comp.measure_lt_top.ne))
  have hG_bound : ∀ k, ∀ᵐ x ∂(volume : Measure E4), ‖G k x‖ ≤ bound x := by
    intro k
    refine Eventually.of_forall fun x => ?_
    by_cases hxS : x ∈ S
    · dsimp only [G, bound]
      rw [Set.indicator_of_mem hxS, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ht_pos k))]
      have hmvt : ‖F (x + t k • basis i) - F x‖ ≤ M * ‖(x + t k • basis i) - x‖ :=
        convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun y _ => (hF.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
          (fun y _ => hM_le y) (Set.mem_univ x) (Set.mem_univ (x + t k • basis i))
      have hdiff_norm : ‖(x + t k • basis i) - x‖ = t k * ‖basis i‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos k)]
      rw [hdiff_norm] at hmvt
      have hmul := mul_le_mul_of_nonneg_left hmvt (inv_pos.mpr (ht_pos k)).le
      have hsimp : (t k)⁻¹ * (M * (t k * ‖basis i‖)) = M * ‖basis i‖ := by
        have hne : t k ≠ 0 := (ht_pos k).ne'
        field_simp [hne]
      rwa [hsimp] at hmul
    · have hx_not : x ∉ tsupport F := fun hxF =>
        hxS ⟨x, hxF, 0, Metric.mem_closedBall_self (norm_nonneg _), add_zero x⟩
      have hxt_not : x + t k • basis i ∉ tsupport F := by
        intro hxtF
        refine hxS ⟨x + t k • basis i, hxtF, -(t k • basis i), ?_, by abel⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (ht_pos k)]
        calc
          t k * ‖basis i‖ ≤ 1 * ‖basis i‖ := mul_le_mul_of_nonneg_right (ht_le k) (norm_nonneg _)
          _ = ‖basis i‖ := one_mul _
      have hF1 : F x = 0 := image_eq_zero_of_notMem_tsupport hx_not
      have hF2 : F (x + t k • basis i) = 0 := image_eq_zero_of_notMem_tsupport hxt_not
      dsimp only [G, bound]
      rw [hF1, hF2, sub_self, smul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg hM_nn (norm_nonneg _)) x
  have hlim := tendsto_integral_of_dominated_convergence bound hG_meas hbound_int hG_bound
    (Eventually.of_forall hG_lim)
  have hzero_lim : Tendsto (fun k => ∫ x : E4, G k x ∂(volume : Measure E4)) atTop (𝓝 0) := by
    simp_rw [hG_int_zero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hzero_lim

private theorem integral_inner_fderiv_ibp {C : Type*} [NormedAddCommGroup C]
    [InnerProductSpace ℂ C] [NormedSpace ℝ C] [IsScalarTower ℝ ℂ C]
    {Φ ψ : E4 → C} (hΦ : ContDiff ℝ ∞ Φ) (hΦC : HasCompactSupport Φ)
    (hψ : ContDiff ℝ ∞ ψ) (i : Fin 4) :
    (∫ x : E4, inner ℂ (Φ x) (fderiv ℝ ψ x (basis i)) ∂(volume : Measure E4)) =
      -(∫ x : E4, inner ℂ (fderiv ℝ Φ x (basis i)) (ψ x) ∂(volume : Measure E4)) := by
  let F : E4 → ℂ := fun x => inner ℂ (Φ x) (ψ x)
  have hF : ContDiff ℝ ∞ F := contDiff_inner.comp (hΦ.prodMk hψ)
  have hF_supp : tsupport F ⊆ tsupport Φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport Φ)
    by_contra hnot
    exact hx (by dsimp only [F]; rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_left])
  have hFC : HasCompactSupport F := hΦC.of_isClosed_subset (isClosed_tsupport _) hF_supp
  have hdF_eq : ∀ x : E4, fderiv ℝ F x (basis i) =
      inner ℂ (Φ x) (fderiv ℝ ψ x (basis i)) + inner ℂ (fderiv ℝ Φ x (basis i)) (ψ x) := by
    intro x
    have h1 := ((hΦ.differentiable (by simp) x).hasFDerivAt).inner (𝕜 := ℂ)
      ((hψ.differentiable (by simp) x).hasFDerivAt)
    rw [h1.fderiv]
    rfl
  have hInt1 : Integrable (fun x : E4 => inner ℂ (Φ x) (fderiv ℝ ψ x (basis i)))
      (volume : Measure E4) := by
    have hcont : Continuous (fun x : E4 => inner ℂ (Φ x) (fderiv ℝ ψ x (basis i))) :=
      Continuous.inner hΦ.continuous ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hsupp : tsupport (fun x : E4 => inner ℂ (Φ x) (fderiv ℝ ψ x (basis i))) ⊆ tsupport Φ := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport Φ)
      by_contra hnot
      exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_left])
    exact hcont.integrable_of_hasCompactSupport
      (hΦC.of_isClosed_subset (isClosed_tsupport _) hsupp)
  have hInt2 : Integrable (fun x : E4 => inner ℂ (fderiv ℝ Φ x (basis i)) (ψ x))
      (volume : Measure E4) := by
    have hcont : Continuous (fun x : E4 => inner ℂ (fderiv ℝ Φ x (basis i)) (ψ x)) :=
      Continuous.inner ((hΦ.continuous_fderiv (by simp)).clm_apply continuous_const) hψ.continuous
    have hsupp : tsupport (fun x : E4 => inner ℂ (fderiv ℝ Φ x (basis i)) (ψ x)) ⊆ tsupport Φ := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport Φ)
      by_contra hnot
      exact hx (by dsimp only; rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply, inner_zero_left])
    exact hcont.integrable_of_hasCompactSupport
      (hΦC.of_isClosed_subset (isClosed_tsupport _) hsupp)
  have hzero := integral_fderiv_basis_eq_zero hF hFC i
  simp_rw [hdF_eq] at hzero
  rw [integral_add hInt1 hInt2] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

set_option backward.isDefEq.respectTransparency false in
theorem compact_maximal_first_weak_graph_has_deleted_axis_smooth_core :
    let T := EuclideanSpace ℝ (Fin 2);
    let P := WithLp 2 (T × ℂ);
    ∀ (split : E4 ≃ₗᵢ[ℝ] P),
      let normal := fun x : E4 => (WithLp.ofLp (split x)).2;
      let Z := {x : E4 | normal x = 0};
      let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let m : Measure E4 := volume;
      ∀ (U : Set E4) (ρ : E4 → ℝ), IsOpen U → Measurable ρ → ContinuousOn ρ U →
        (∀ x ∈ U, 0 < ρ x) →
        let μ := (m.withDensity fun x => ENNReal.ofReal (ρ x)).restrict U;
        ∀ (K : Set E4), IsCompact K → K ⊆ U →
        ∀ (u : E4 → C) (g : Fin 4 → E4 → C),
          Function.support u ⊆ K → (∀ i, Function.support (g i) ⊆ K) →
          MemLp u 2 m → (∀ i, MemLp (g i) 2 m) →
          (∀ (i : Fin 4) (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ U \ Z →
            Integrable (fun x => inner ℂ (φ x) (g i x)) m ∧
            Integrable (fun x => inner ℂ (fderiv ℝ φ x (basis i)) (u x)) m ∧
            (∫ x, inner ℂ (φ x) (g i x) ∂m) =
              -(∫ x, inner ℂ (fderiv ℝ φ x (basis i)) (u x) ∂m)) →
        ∀ (A : Fin 4 → E4 → C →L[ℝ] C) (B : E4 → C →L[ℝ] C),
          (∀ i, ContinuousOn (A i) U) → ContinuousOn B U →
          let pu := fun x => (∑ i : Fin 4, A i x (g i x)) + B x (u x);
          let P := fun (φ : E4 → C) x =>
            (∑ i : Fin 4, A i x (fderiv ℝ φ x (basis i))) + B x (φ x);
          ∃ (L : Set E4) (ψ : ℕ → E4 → C), IsCompact L ∧ K ⊆ L ∧ L ⊆ U ∧
            μ Z = 0 ∧ MemLp u 2 μ ∧ (∀ i, MemLp (g i) 2 μ) ∧ MemLp pu 2 μ ∧
            (∀ n, ContDiff ℝ ∞ (ψ n) ∧ HasCompactSupport (ψ n) ∧
              tsupport (ψ n) ⊆ L ∧ tsupport (ψ n) ⊆ U \ Z ∧
              MemLp (ψ n) 2 μ ∧ (∀ i : Fin 4,
                MemLp (fun x => fderiv ℝ (ψ n) x (basis i)) 2 μ) ∧ MemLp (P (ψ n)) 2 μ) ∧
            Tendsto (fun n => eLpNorm (fun x => ψ n x - u x) 2 μ) atTop (𝓝 0) ∧
            (∀ i : Fin 4, Tendsto (fun n =>
              eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - g i x) 2 μ) atTop (𝓝 0)) ∧
            Tendsto (fun n => eLpNorm (fun x => P (ψ n) x - pu x) 2 μ) atTop (𝓝 0) := by
  intro T P_prod split normal Z C m U ρ hU hρ_meas hρ_cont hρ_pos μ K hK hKU u g
    huSupp hgSupp hu_m hg_m hWeakDel A B hA_cont hB_cont pu Pop
  -- Step 1: Build compact neighborhood L = K + closedBall 0 δ ⊆ U and smooth cutoff χ equal to 1 near K
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨r₂, hr₂_pos, hr₂_comp⟩ := hK.exists_isCompact_cthickening
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  let δ : ℝ := r / 4
  have hδ_pos : 0 < δ := by positivity
  let L : Set E4 := K + Metric.closedBall (0 : E4) δ
  have hL_comp : IsCompact L := hK.add (isCompact_closedBall (0 : E4) δ)
  have hKL : K ⊆ L := fun x hx => ⟨x, hx, 0, Metric.mem_closedBall_self hδ_pos.le, add_zero x⟩
  have hLU : L ⊆ U := by
    rintro x ⟨y, hyK, z, hzB, rfl⟩
    refine hr₁_sub ?_
    rw [Metric.mem_thickening_iff]
    refine ⟨y, hyK, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left]
    have hz' : ‖z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hzB
    have hr_le : r ≤ r₁ := min_le_left r₁ r₂
    dsimp only [δ] at hz'
    linarith
  -- Bounds for ρ, A i, B on compact L ⊆ U
  obtain ⟨Mρ₀, hMρ₀⟩ := hL_comp.exists_bound_of_continuousOn (hρ_cont.mono hLU)
  let Mρ : ℝ := max Mρ₀ 0
  have hρ_le : ∀ x ∈ L, ρ x ≤ Mρ := fun x hx =>
    ((le_abs_self (ρ x)).trans (by simpa [Real.norm_eq_abs] using hMρ₀ x hx)).trans
      (le_max_left Mρ₀ 0)
  have hMA_exists : ∀ i : Fin 4, ∃ MAi : ℝ, ∀ x ∈ L, ‖A i x‖ ≤ MAi := by
    intro i
    obtain ⟨M₀, hM₀⟩ := IsCompact.exists_bound_of_continuousOn
      (E := C →L[ℝ] C) (f := A i) hL_comp ((hA_cont i).mono hLU)
    exact ⟨max M₀ 0, fun x hx => (hM₀ x hx).trans (le_max_left M₀ 0)⟩
  choose MA hMA_le using hMA_exists
  obtain ⟨MB₀, hMB₀⟩ := IsCompact.exists_bound_of_continuousOn
    (E := C →L[ℝ] C) (f := B) hL_comp (hB_cont.mono hLU)
  let MB : ℝ := max MB₀ 0
  have hMB_le : ∀ x ∈ L, ‖B x‖ ≤ MB := fun x hx => (hMB₀ x hx).trans (le_max_left MB₀ 0)
  -- Step 2: μ Z = 0, MemLp u 2 μ, MemLp (g i) 2 μ, MemLp pu 2 μ
  have hμZ : μ Z = 0 := by
    have h0 := (OriginalCodimensionTwoSobolevExtension.all_finite_native_weak_jets_extend_across_codimension_two.{0, 0}
      split U ρ hU hρ_meas hρ_cont hρ_pos ℂ (fun _ => C) (fun _ _ => 0) (fun _ _ => 0) 0
      (fun _ _ => 0)
      (fun _ hj => absurd hj (Nat.not_lt_zero _))
      (fun _ _ => MemLp.zero)
      (fun _ hj => absurd hj (Nat.not_lt_zero _))).1
    exact h0
  have hu_suppL : ∀ x ∉ L, u x = 0 := fun x hx =>
    Function.notMem_support.mp fun h => hx (hKL (huSupp h))
  have hg_suppL : ∀ i, ∀ x ∉ L, g i x = 0 := fun i x hx =>
    Function.notMem_support.mp fun h => hx (hKL (hgSupp i h))
  have hu_μ : MemLp u 2 μ := memLp_withDensity_restrict_of_memLp hU hρ_meas hρ_le hu_m hu_suppL
  have hg_μ : ∀ i, MemLp (g i) 2 μ := fun i =>
    memLp_withDensity_restrict_of_memLp hU hρ_meas hρ_le (hg_m i) (hg_suppL i)
  have hOp_memLp : ∀ (v : E4 → C) (dv : Fin 4 → E4 → C),
      (∀ x ∉ L, v x = 0) → (∀ i, ∀ x ∉ L, dv i x = 0) →
      MemLp v 2 μ → (∀ i, MemLp (dv i) 2 μ) →
      MemLp (fun x => (∑ i : Fin 4, A i x (dv i x)) + B x (v x)) 2 μ := by
    intro v dv hv_out hdv_out hv_Lp hdv_Lp
    have hA_Lp : ∀ i : Fin 4, MemLp (fun x => A i x (dv i x)) 2 μ := by
      intro i
      have hAi_meas : AEStronglyMeasurable (A i) μ :=
        (hA_cont i).aestronglyMeasurable hU.measurableSet
      have hmeas : AEStronglyMeasurable (fun x => A i x (dv i x)) μ :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := C) (F := C)).continuous.comp_aestronglyMeasurable
          (hAi_meas.prodMk (hdv_Lp i).aestronglyMeasurable)
      refine (hdv_Lp i).of_le_mul (c := MA i) hmeas (Eventually.of_forall fun x => ?_)
      by_cases hxL : x ∈ L
      · exact ((A i x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hMA_le i x hxL) (norm_nonneg _))
      · simp [hdv_out i x hxL]
    have hB_meas : AEStronglyMeasurable B μ := hB_cont.aestronglyMeasurable hU.measurableSet
    have hBv_meas : AEStronglyMeasurable (fun x => B x (v x)) μ :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := C) (F := C)).continuous.comp_aestronglyMeasurable
        (hB_meas.prodMk hv_Lp.aestronglyMeasurable)
    have hB_Lp : MemLp (fun x => B x (v x)) 2 μ := by
      refine hv_Lp.of_le_mul (c := MB) hBv_meas (Eventually.of_forall fun x => ?_)
      by_cases hxL : x ∈ L
      · exact ((B x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hMB_le x hxL) (norm_nonneg _))
      · simp [hv_out x hxL]
    have hsum_Lp : MemLp (fun x => ∑ i : Fin 4, A i x (dv i x)) 2 μ :=
      memLp_finsetSum Finset.univ fun i _ => hA_Lp i
    exact hsum_Lp.add hB_Lp
  have hpu_μ : MemLp pu 2 μ := hOp_memLp u g hu_suppL hg_suppL hu_μ hg_μ
  -- Step 3: Extend weak derivative from U \ Z to U (via AGY08) and then to all of E4 (via cutoff χ)
  have hWeakU : ∀ (i : Fin 4) (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x => inner ℂ (φ x) (g i x)) m ∧
      Integrable (fun x => inner ℂ (fderiv ℝ φ x (basis i)) (u x)) m ∧
      (∫ x, inner ℂ (φ x) (g i x) ∂m) =
        -(∫ x, inner ℂ (fderiv ℝ φ x (basis i)) (u x) ∂m) := by
    intro i
    let μ1 : Measure E4 := (m.withDensity fun _ : E4 => ENNReal.ofReal (1 : ℝ)).restrict U
    have hμ1_eq : μ1 = m.restrict U := by
      dsimp only [μ1]
      have h1 : (fun _ : E4 => ENNReal.ofReal (1 : ℝ)) = 1 := by
        funext _; exact ENNReal.ofReal_one
      rw [h1, withDensity_one]
    let V : ℕ → Type := fun _ => C
    let A0 : (j : ℕ) → E4 → (E4 →L[ℝ] V (j + 1)) →L[ℝ] V j :=
      fun _ _ => ContinuousLinearMap.apply ℝ C (basis i)
    let B0 : (j : ℕ) → E4 → V (j + 1) →L[ℝ] V j := fun _ _ => 0
    let w0 : (j : ℕ) → E4 → V j := fun j => if j = 0 then u else g i
    have hExt := (OriginalCodimensionTwoSobolevExtension.all_finite_native_weak_jets_extend_across_codimension_two.{0, 0}
      split U (fun _ => (1 : ℝ)) hU measurable_const continuousOn_const
      (fun _ _ => zero_lt_one) ℂ V A0 B0 1 w0
      (fun _ _ => ⟨continuousOn_const, continuousOn_const⟩)
      (fun j _ => by
        change MemLp (w0 j) 2 μ1
        rw [hμ1_eq]
        by_cases hj0 : j = 0
        · subst hj0; simpa only [w0, ↓reduceIte] using hu_m.restrict U
        · simpa only [w0, hj0, ↓reduceIte] using (hg_m i).restrict U)
      (fun j hj => by
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        intro φ hφ hφC hφS
        obtain ⟨h1, h2, h3⟩ := hWeakDel i φ hφ hφC hφS
        have hφU : tsupport φ ⊆ U := hφS.trans Set.sdiff_subset
        have h1_out : ∀ x ∉ U, inner ℂ (φ x) (g i x) = 0 := fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφU h), inner_zero_left]
        have h2_out : ∀ x ∉ U, inner ℂ (fderiv ℝ φ x (basis i)) (u x) = 0 := fun x hx => by
          rw [fderiv_of_notMem_tsupport ℝ fun h => hx (hφU h),
            zero_apply, inner_zero_left]
        have hadj : (fun x : E4 => inner ℂ (B0 0 x (φ x) - A0 0 x (fderiv ℝ φ x)) (w0 0 x)) =
            fun x : E4 => -(inner ℂ (fderiv ℝ φ x (basis i)) (u x)) := by
          funext x
          dsimp only [A0, B0, w0]
          simp only [zero_apply, zero_sub, inner_neg_left, ↓reduceIte]
          rfl
        have h1_w : (fun x : E4 => inner ℂ (φ x) (w0 (0 + 1) x)) =
            fun x : E4 => inner ℂ (φ x) (g i x) := by
          funext x; dsimp only [w0]; simp only [Nat.succ_ne_zero, ↓reduceIte]
        change Integrable (fun x => inner ℂ (φ x) (w0 (0 + 1) x)) μ1 ∧
          Integrable (fun x => inner ℂ (B0 0 x (φ x) - A0 0 x (fderiv ℝ φ x)) (w0 0 x)) μ1 ∧
          (∫ x, inner ℂ (φ x) (w0 (0 + 1) x) ∂μ1) =
            ∫ x, inner ℂ (B0 0 x (φ x) - A0 0 x (fderiv ℝ φ x)) (w0 0 x) ∂μ1
        rw [h1_w, hadj, hμ1_eq]
        refine ⟨h1.restrict, h2.neg.restrict, ?_⟩
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1_out,
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [h2_out x hx]),
          integral_neg]
        exact h3)).2.1 0 zero_lt_one
    intro φ hφ hφC hφU
    obtain ⟨h1, h2, h3⟩ := hExt φ hφ hφC hφU
    have h1_out : ∀ x ∉ U, inner ℂ (φ x) (g i x) = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφU h), inner_zero_left]
    have h2_out : ∀ x ∉ U, inner ℂ (fderiv ℝ φ x (basis i)) (u x) = 0 := fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ fun h => hx (hφU h),
        zero_apply, inner_zero_left]
    have hadj : (fun x : E4 => inner ℂ (B0 0 x (φ x) - A0 0 x (fderiv ℝ φ x)) (w0 0 x)) =
        fun x : E4 => -(inner ℂ (fderiv ℝ φ x (basis i)) (u x)) := by
      funext x
      dsimp only [A0, B0, w0]
      simp only [zero_apply, zero_sub, inner_neg_left, ↓reduceIte]
      rfl
    have h1_w : (fun x : E4 => inner ℂ (φ x) (w0 (0 + 1) x)) =
        fun x : E4 => inner ℂ (φ x) (g i x) := by
      funext x; dsimp only [w0]; simp only [Nat.succ_ne_zero, ↓reduceIte]
    change Integrable (fun x => inner ℂ (φ x) (w0 (0 + 1) x)) μ1 at h1
    change Integrable (fun x => inner ℂ (B0 0 x (φ x) - A0 0 x (fderiv ℝ φ x)) (w0 0 x)) μ1 at h2
    change (∫ x, inner ℂ (φ x) (w0 (0 + 1) x) ∂μ1) =
      ∫ x, inner ℂ (B0 0 x (φ x) - A0 0 x (fderiv ℝ φ x)) (w0 0 x) ∂μ1 at h3
    rw [h1_w, hμ1_eq] at h1 h3
    rw [hadj] at h3
    rw [hadj, hμ1_eq] at h2
    have h1_full : Integrable (fun x => inner ℂ (φ x) (g i x)) m := by
      have hind : U.indicator (fun x => inner ℂ (φ x) (g i x)) = fun x => inner ℂ (φ x) (g i x) := by
        funext x
        by_cases hxU : x ∈ U
        · exact Set.indicator_of_mem hxU _
        · rw [Set.indicator_of_notMem hxU, h1_out x hxU]
      rw [← hind, integrable_indicator_iff hU.measurableSet]
      exact h1
    have h2_neg_full : Integrable (fun x => -(inner ℂ (fderiv ℝ φ x (basis i)) (u x))) m := by
      have hind : U.indicator (fun x => -(inner ℂ (fderiv ℝ φ x (basis i)) (u x))) =
          fun x => -(inner ℂ (fderiv ℝ φ x (basis i)) (u x)) := by
        funext x
        by_cases hxU : x ∈ U
        · exact Set.indicator_of_mem hxU _
        · rw [Set.indicator_of_notMem hxU, h2_out x hxU, neg_zero]
      rw [← hind, integrable_indicator_iff hU.measurableSet]
      exact h2
    have h2_full : Integrable (fun x => inner ℂ (fderiv ℝ φ x (basis i)) (u x)) m :=
      h2_neg_full.neg.congr (Eventually.of_forall fun x => by simp only [Pi.neg_apply, neg_neg])
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1_out,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [h2_out x hx]),
      integral_neg] at h3
    exact ⟨h1_full, h2_full, h3⟩
  -- Build smooth cutoff χ = 1 on cthickening δ K with tsupport χ ⊆ U
  have hct_sub_th : Metric.cthickening δ K ⊆ Metric.thickening (2 * δ) K :=
    Metric.cthickening_subset_thickening (δ₁ := (⟨δ, hδ_pos.le⟩ : NNReal))
      (show δ < 2 * δ by linarith) K
  have hct2_comp : IsCompact (Metric.cthickening (2 * δ) K) :=
    hr₂_comp.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (by
        have hr_le : r ≤ r₂ := min_le_right r₁ r₂
        dsimp only [δ]; linarith) K)
  have hct2_sub_U : Metric.cthickening (2 * δ) K ⊆ U :=
    (Metric.cthickening_subset_thickening (δ₁ := (⟨2 * δ, by positivity⟩ : NNReal))
      (show 2 * δ < r₁ by
        have hr_le : r ≤ r₁ := min_le_left r₁ r₂
        dsimp only [δ]; linarith) K).trans hr₁_sub
  obtain ⟨χ, hχ_mdiff, _, hχ_supp, hχ_one⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (modelWithCornersSelf ℝ E4)
      Metric.isOpen_thickening Metric.isClosed_cthickening hct_sub_th
  have hχ_smooth : ContDiff ℝ ∞ χ := hχ_mdiff.contDiff
  have hχ_tsupp : tsupport χ ⊆ Metric.cthickening (2 * δ) K := by
    refine closure_minimal ?_ Metric.isClosed_cthickening
    rw [hχ_supp]
    exact Metric.thickening_subset_cthickening _ _
  have hχ_comp : HasCompactSupport χ :=
    hct2_comp.of_isClosed_subset (isClosed_tsupport _) hχ_tsupp
  have hχ_U : tsupport χ ⊆ U := hχ_tsupp.trans hct2_sub_U
  have hχ_near_K : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ : E4 => (1 : ℝ) := by
    intro x hxK
    have hx_th : x ∈ Metric.thickening δ K := Metric.self_subset_thickening hδ_pos K hxK
    filter_upwards [Metric.isOpen_thickening.mem_nhds hx_th] with y hy
    exact (hχ_one y).mp (Metric.thickening_subset_cthickening δ K hy)
  -- Upgrade to B267 weak derivative equation on all of E4 (with conjugated inner order)
  have hWeakAll_B267 : ∀ (i : Fin 4) (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun x : E4 => inner ℂ (g i x) (φ x)) m ∧
      Integrable (fun x : E4 => inner ℂ (u x) (fderiv ℝ φ x (basis i))) m ∧
      (∫ x : E4, inner ℂ (g i x) (φ x) ∂m) =
        -(∫ x : E4, inner ℂ (u x) (fderiv ℝ φ x (basis i)) ∂m) := by
    intro i φ hφ _hφC
    let φ' : E4 → C := fun x => χ x • φ x
    have hφ'_sm : ContDiff ℝ ∞ φ' := hχ_smooth.smul hφ
    have hφ'_tsupp : tsupport φ' ⊆ tsupport χ := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport χ)
      by_contra hnot
      exact hx (by dsimp only [φ']; rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul])
    have hφ'_comp : HasCompactSupport φ' :=
      hχ_comp.of_isClosed_subset (isClosed_tsupport _) hφ'_tsupp
    obtain ⟨h1, h2, h3⟩ := hWeakU i φ' hφ'_sm hφ'_comp (hφ'_tsupp.trans hχ_U)
    have hEq1 : (fun x => inner ℂ (φ' x) (g i x)) = fun x => inner ℂ (φ x) (g i x) := by
      funext x
      by_cases hxK : x ∈ K
      · have hχ1 : χ x = 1 := (hχ_near_K x hxK).self_of_nhds
        simp [φ', hχ1]
      · have hg0 : g i x = 0 := Function.notMem_support.mp fun h => hxK (hgSupp i h)
        simp [hg0]
    have hEq2 : (fun x => inner ℂ (fderiv ℝ φ' x (basis i)) (u x)) =
        fun x => inner ℂ (fderiv ℝ φ x (basis i)) (u x) := by
      funext x
      by_cases hxK : x ∈ K
      · have hev : φ' =ᶠ[𝓝 x] φ := by
          filter_upwards [hχ_near_K x hxK] with y hy
          simp [φ', hy]
        rw [hev.fderiv_eq (𝕜 := ℝ)]
      · have hu0 : u x = 0 := Function.notMem_support.mp fun h => hxK (huSupp h)
        simp [hu0]
    rw [hEq1] at h1 h3
    rw [hEq2] at h2 h3
    have h1_conj : Integrable (fun x : E4 => inner ℂ (g i x) (φ x)) m := by
      have hfn : (fun x : E4 => inner ℂ (g i x) (φ x)) =
          fun x => (@RCLike.conjLIE ℂ _) (inner ℂ (φ x) (g i x)) := by
        funext x; exact (inner_conj_symm _ _).symm
      rw [hfn]
      exact h1.norm.mono'
        ((@RCLike.conjLIE ℂ _).continuous.comp_aestronglyMeasurable h1.aestronglyMeasurable)
        (Eventually.of_forall fun x => le_of_eq (LinearIsometryEquiv.norm_map _ _))
    have h2_conj : Integrable (fun x : E4 => inner ℂ (u x) (fderiv ℝ φ x (basis i))) m := by
      have hfn : (fun x : E4 => inner ℂ (u x) (fderiv ℝ φ x (basis i))) =
          fun x => (@RCLike.conjLIE ℂ _) (inner ℂ (fderiv ℝ φ x (basis i)) (u x)) := by
        funext x; exact (inner_conj_symm _ _).symm
      rw [hfn]
      exact h2.norm.mono'
        ((@RCLike.conjLIE ℂ _).continuous.comp_aestronglyMeasurable h2.aestronglyMeasurable)
        (Eventually.of_forall fun x => le_of_eq (LinearIsometryEquiv.norm_map _ _))
    refine ⟨h1_conj, h2_conj, ?_⟩
    have hc1 : (∫ x : E4, inner ℂ (g i x) (φ x) ∂m) =
        starRingEnd ℂ (∫ x : E4, inner ℂ (φ x) (g i x) ∂m) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => (inner_conj_symm _ _).symm)
    have hc2 : (∫ x : E4, inner ℂ (u x) (fderiv ℝ φ x (basis i)) ∂m) =
        starRingEnd ℂ (∫ x : E4, inner ℂ (fderiv ℝ φ x (basis i)) (u x) ∂m) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => (inner_conj_symm _ _).symm)
    rw [hc1, hc2, h3, map_neg]
  -- Step 4: Mollify u and g simultaneously via B265, B266, B267
  obtain ⟨k, T_op, hk_sm, hk_tsupp, hk_comp, _, _, hT_ae, hT_cont, _, _, hT_lim⟩ :=
    S4FourCoordinateL2Mollifier.exists_actual_four_coordinate_l2_mollification
  let ε : ℕ → ℝ := fun n => δ / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_le : ∀ n, ε n ≤ δ := fun n => by
    dsimp only [ε]
    exact div_le_self hδ_pos.le (by linarith)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      h1.comp (tendsto_add_atTop_nat 1)
    have h3 : Tendsto (fun n : ℕ => δ * (1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using h2.const_mul δ
    refine h3.congr fun n => ?_
    dsimp only [ε]
    push_cast
    ring
  let moll : ℕ → (E4 → C) → E4 → C := fun n v x =>
    ∫ z : E4, k z • v (x - ε n • z) ∂m
  have hmoll_u := fun n =>
    S4FourCoordinateL2MollifierRepresentation.four_coordinate_mollification_has_smooth_compact_representative
      k T_op hk_sm hk_tsupp.subset hT_ae hT_cont K u hu_m (ε n) hK huSupp (hε_pos n)
  have hmoll_deriv : ∀ n (i : Fin 4) (x : E4), fderiv ℝ (moll n u) x (basis i) = moll n (g i) x :=
    fun n i x =>
      S4FourCoordinateMollifierWeakDerivative.four_coordinate_mollification_commutes_with_weak_derivative
        k hk_sm hk_comp u (g i) i hu_m (hg_m i) (hWeakAll_B267 i) (ε n) (hε_pos n) x
  have hmoll_u_tsuppL : ∀ n, tsupport (moll n u) ⊆ L := fun n =>
    (hmoll_u n).2.2.1.trans (Set.add_subset_add_left (Metric.closedBall_subset_closedBall (hε_le n)))
  have hmoll_to_eLpNorm_μ : ∀ (v : E4 → C) (hv : MemLp v 2 m) (hvSupp : Function.support v ⊆ K),
      Tendsto (fun n => eLpNorm (fun x => moll n v x - v x) 2 μ) atTop (𝓝 0) := by
    intro v hv hvSupp
    have hrep := fun n =>
      S4FourCoordinateL2MollifierRepresentation.four_coordinate_mollification_has_smooth_compact_representative
        k T_op hk_sm hk_tsupp.subset hT_ae hT_cont K v hv (ε n) hK hvSupp (hε_pos n)
    have hLp_lim : Tendsto (fun n => ‖(hrep n).2.2.2.choose.toLp (moll n v) - hv.toLp v‖)
        atTop (𝓝 0) := by
      have hconv : Tendsto (fun n => ∫ z : E4, k z • T_op (ε n • z) (hv.toLp v) ∂m)
          atTop (𝓝 (hv.toLp v)) := (hT_lim (hv.toLp v)).comp hε_lim
      rw [tendsto_iff_norm_sub_tendsto_zero] at hconv
      refine hconv.congr fun n => ?_
      exact congrArg (fun x => ‖x - hv.toLp v‖) ((hrep n).2.2.2.choose_spec).symm
    have hm_lim : Tendsto (fun n => eLpNorm (fun x => moll n v x - v x) 2 m) atTop (𝓝 0) := by
      have hof : Tendsto (fun n => ENNReal.ofReal ‖(hrep n).2.2.2.choose.toLp (moll n v) - hv.toLp v‖)
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun n => ENNReal.ofReal ‖(hrep n).2.2.2.choose.toLp (moll n v) - hv.toLp v‖)
            atTop (𝓝 (ENNReal.ofReal 0)) :=
          (ENNReal.continuous_ofReal.tendsto 0).comp hLp_lim
        rwa [ENNReal.ofReal_zero] at h0
      refine hof.congr fun n => ?_
      have hsub_Lp : MemLp (fun x => moll n v x - v x) 2 m := (hrep n).2.2.2.choose.sub hv
      have hnorm_eq : ‖(hrep n).2.2.2.choose.toLp (moll n v) - hv.toLp v‖ =
          (eLpNorm (fun x => moll n v x - v x) 2 m).toReal := by
        rw [← MemLp.toLp_sub (hrep n).2.2.2.choose hv, Lp.norm_toLp]
        rfl
      rw [hnorm_eq, ENNReal.ofReal_toReal hsub_Lp.eLpNorm_lt_top.ne]
    have hle : ∀ n, eLpNorm (fun x => moll n v x - v x) 2 μ ≤
        (ENNReal.ofReal Mρ) ^ (1 / 2 : ℝ) * eLpNorm (fun x => moll n v x - v x) 2 m := by
      intro n
      have hsub_Lp : MemLp (fun x => moll n v x - v x) 2 m := (hrep n).2.2.2.choose.sub hv
      refine eLpNorm_withDensity_restrict_le hU hρ_meas hρ_le hsub_Lp.aestronglyMeasurable ?_
      intro x hxL
      have htsL : tsupport (moll n v) ⊆ L :=
        (hrep n).2.2.1.trans (Set.add_subset_add_left (Metric.closedBall_subset_closedBall (hε_le n)))
      have h1 : moll n v x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxL (htsL h)
      have h2 : v x = 0 := Function.notMem_support.mp fun h => hxL (hKL (hvSupp h))
      simp [h1, h2]
    have hlim_rhs : Tendsto (fun n =>
        (ENNReal.ofReal Mρ) ^ (1 / 2 : ℝ) * eLpNorm (fun x => moll n v x - v x) 2 m)
        atTop (𝓝 0) := by
      have hne : (ENNReal.ofReal Mρ) ^ (1 / 2 : ℝ) ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hm_lim (Or.inr hne)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun _ => zero_le) hle
  have hmoll_u_lim : Tendsto (fun n => eLpNorm (fun x => moll n u x - u x) 2 μ) atTop (𝓝 0) :=
    hmoll_to_eLpNorm_μ u hu_m huSupp
  have hmoll_g_lim : ∀ i : Fin 4,
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (moll n u) x (basis i) - g i x) 2 μ)
        atTop (𝓝 0) := by
    intro i
    simpa only [hmoll_deriv] using hmoll_to_eLpNorm_μ (g i) (hg_m i) (hgSupp i)
  -- Step 5: Diagonal extraction using AGY08 Theorem 2 to avoid the axis Z
  have hex_ψ : ∀ n : ℕ, ∃ φ : E4 → C,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ L ∧ tsupport φ ⊆ U \ Z ∧
      MemLp φ 2 μ ∧ MemLp (fderiv ℝ φ) 2 μ ∧
      eLpNorm (fun x => φ x - moll n u x) 2 μ < ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧
      eLpNorm (fun x => fderiv ℝ φ x - fderiv ℝ (moll n u) x) 2 μ <
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    obtain ⟨φseq, hφ_props, _, _, hval_lim, hgrad_lim⟩ :=
      OriginalCodimensionTwoSobolevExtension.compact_full_axis_tests_are_limits_of_deleted_axis_tests.{0}
        split U ρ hU hρ_meas hρ_cont hρ_pos C (moll n u)
        (hmoll_u n).1 (hmoll_u n).2.1 ((hmoll_u_tsuppL n).trans hLU)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hev1 : ∀ᶠ k in atTop,
        eLpNorm (fun x => φseq k x - moll n u x) 2 μ < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      hval_lim.eventually (gt_mem_nhds hpos)
    have hev2 : ∀ᶠ k in atTop,
        eLpNorm (fun x => fderiv ℝ (φseq k) x - fderiv ℝ (moll n u) x) 2 μ <
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      hgrad_lim.eventually (gt_mem_nhds hpos)
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    exact ⟨φseq k, (hφ_props k).1, (hφ_props k).2.1,
      (hφ_props k).2.2.1.trans (hmoll_u_tsuppL n),
      (hφ_props k).2.2.2.1, (hφ_props k).2.2.2.2.1, (hφ_props k).2.2.2.2.2, hk1, hk2⟩
  choose ψ hψ_sm hψ_comp hψ_L hψ_UZ hψ_Lp hdψ_Lp hψ_val_err hψ_grad_err using hex_ψ
  have hψ_dir_Lp : ∀ n (i : Fin 4), MemLp (fun x => fderiv ℝ (ψ n) x (basis i)) 2 μ := by
    intro n i
    have hmeas : AEStronglyMeasurable (fun x => fderiv ℝ (ψ n) x (basis i)) μ :=
      (((hψ_sm n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    refine (hdψ_Lp n).of_le_mul (c := ‖basis i‖) hmeas (Eventually.of_forall fun x => ?_)
    rw [mul_comm]
    exact (fderiv ℝ (ψ n) x).le_opNorm (basis i)
  have hψ_Pop_Lp : ∀ n, MemLp (Pop (ψ n)) 2 μ := by
    intro n
    exact hOp_memLp (ψ n) (fun i x => fderiv ℝ (ψ n) x (basis i))
      (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hψ_L n h))
      (fun i x hx => by
        rw [fderiv_of_notMem_tsupport ℝ fun h => hx (hψ_L n h), zero_apply])
      (hψ_Lp n) (hψ_dir_Lp n)
  have herr_lim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at h0
  have hψ_val_lim : Tendsto (fun n => eLpNorm (fun x => ψ n x - u x) 2 μ) atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm (fun x => ψ n x - u x) 2 μ ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) + eLpNorm (fun x => moll n u x - u x) 2 μ := by
      intro n
      have hsplit : ∀ x, ψ n x - u x = (ψ n x - moll n u x) + (moll n u x - u x) := fun x => by abel
      simp_rw [hsplit]
      have hm1 : AEStronglyMeasurable (fun x => ψ n x - moll n u x) μ :=
        ((hψ_sm n).continuous.sub (hmoll_u n).1.continuous).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun x => moll n u x - u x) μ :=
        (hmoll_u n).1.continuous.aestronglyMeasurable.sub hu_μ.aestronglyMeasurable
      exact (eLpNorm_two_add_le hm1 hm2).trans (add_le_add (hψ_val_err n).le le_rfl)
    have hsum : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) + eLpNorm (fun x => moll n u x - u x) 2 μ) atTop (𝓝 0) := by
      simpa only [add_zero] using herr_lim.add hmoll_u_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) hle
  have hψ_dir_lim : ∀ i : Fin 4,
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - g i x) 2 μ) atTop (𝓝 0) := by
    intro i
    have hle : ∀ n, eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - g i x) 2 μ ≤
        ENNReal.ofReal ‖basis i‖ * ENNReal.ofReal (1 / ((n : ℝ) + 1)) +
          eLpNorm (fun x => fderiv ℝ (moll n u) x (basis i) - g i x) 2 μ := by
      intro n
      have hsplit : ∀ x, fderiv ℝ (ψ n) x (basis i) - g i x =
          (fderiv ℝ (ψ n) x (basis i) - fderiv ℝ (moll n u) x (basis i)) +
            (fderiv ℝ (moll n u) x (basis i) - g i x) := fun x => by abel
      simp_rw [hsplit]
      have hm1 : AEStronglyMeasurable
          (fun x => fderiv ℝ (ψ n) x (basis i) - fderiv ℝ (moll n u) x (basis i)) μ :=
        ((((hψ_sm n).continuous_fderiv (by simp)).clm_apply continuous_const).sub
          (((hmoll_u n).1.continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable
          (fun x => fderiv ℝ (moll n u) x (basis i) - g i x) μ :=
        (((hmoll_u n).1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub
          (hg_μ i).aestronglyMeasurable
      have h1 : eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - fderiv ℝ (moll n u) x (basis i)) 2 μ ≤
          ENNReal.ofReal ‖basis i‖ *
            eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ (moll n u) x) 2 μ := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm1 (Eventually.of_forall fun x => ?_) 2
        rw [← sub_apply, mul_comm]
        exact (fderiv ℝ (ψ n) x - fderiv ℝ (moll n u) x).le_opNorm (basis i)
      have h1' : eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - fderiv ℝ (moll n u) x (basis i)) 2 μ ≤
          ENNReal.ofReal ‖basis i‖ * ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        h1.trans (mul_le_mul_of_nonneg_left (hψ_grad_err n).le zero_le)
      exact (eLpNorm_two_add_le hm1 hm2).trans (add_le_add h1' le_rfl)
    have hterm1 : Tendsto (fun n : ℕ =>
        ENNReal.ofReal ‖basis i‖ * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul herr_lim (Or.inr ENNReal.ofReal_ne_top)
    have hsum : Tendsto (fun n : ℕ =>
        ENNReal.ofReal ‖basis i‖ * ENNReal.ofReal (1 / ((n : ℝ) + 1)) +
          eLpNorm (fun x => fderiv ℝ (moll n u) x (basis i) - g i x) 2 μ) atTop (𝓝 0) := by
      simpa only [add_zero] using hterm1.add (hmoll_g_lim i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) hle
  have hψ_Pop_lim : Tendsto (fun n => eLpNorm (fun x => Pop (ψ n) x - pu x) 2 μ) atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm (fun x => Pop (ψ n) x - pu x) 2 μ ≤
        (∑ i : Fin 4, ENNReal.ofReal (MA i) *
          eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - g i x) 2 μ) +
        ENNReal.ofReal MB * eLpNorm (fun x => ψ n x - u x) 2 μ := by
      intro n
      have hsplit : ∀ x, Pop (ψ n) x - pu x =
          (∑ i : Fin 4, A i x (fderiv ℝ (ψ n) x (basis i) - g i x)) + B x (ψ n x - u x) := by
        intro x
        dsimp only [Pop, pu]
        simp_rw [map_sub, Finset.sum_sub_distrib]
        abel
      simp_rw [hsplit]
      have hA_meas : ∀ i : Fin 4,
          AEStronglyMeasurable (fun x => A i x (fderiv ℝ (ψ n) x (basis i) - g i x)) μ := fun i =>
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := C) (F := C)).continuous.comp_aestronglyMeasurable
          (((hA_cont i).aestronglyMeasurable hU.measurableSet).prodMk
            ((hψ_dir_Lp n i).aestronglyMeasurable.sub (hg_μ i).aestronglyMeasurable))
      have hsum_meas : AEStronglyMeasurable
          (fun x => ∑ i : Fin 4, A i x (fderiv ℝ (ψ n) x (basis i) - g i x)) μ :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => hA_meas i
      have hB_meas : AEStronglyMeasurable (fun x => B x (ψ n x - u x)) μ :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := C) (F := C)).continuous.comp_aestronglyMeasurable
          ((hB_cont.aestronglyMeasurable hU.measurableSet).prodMk
            ((hψ_Lp n).aestronglyMeasurable.sub hu_μ.aestronglyMeasurable))
      have hA_le : ∀ i : Fin 4,
          eLpNorm (fun x => A i x (fderiv ℝ (ψ n) x (basis i) - g i x)) 2 μ ≤
            ENNReal.ofReal (MA i) * eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - g i x) 2 μ := by
        intro i
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hA_meas i) (Eventually.of_forall fun x => ?_) 2
        by_cases hxL : x ∈ L
        · exact ((A i x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hMA_le i x hxL) (norm_nonneg _))
        · have hd0 : fderiv ℝ (ψ n) x (basis i) = 0 := by
            rw [fderiv_of_notMem_tsupport ℝ fun h => hxL (hψ_L n h), zero_apply]
          simp [hd0, hg_suppL i x hxL]
      have hB_le : eLpNorm (fun x => B x (ψ n x - u x)) 2 μ ≤
          ENNReal.ofReal MB * eLpNorm (fun x => ψ n x - u x) 2 μ := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hB_meas (Eventually.of_forall fun x => ?_) 2
        by_cases hxL : x ∈ L
        · exact ((B x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hMB_le x hxL) (norm_nonneg _))
        · have hψ0 : ψ n x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxL (hψ_L n h)
          simp [hψ0, hu_suppL x hxL]
      have h1 := eLpNorm_two_add_le hsum_meas hB_meas
      have h2 := eLpNorm_two_finset_sum_le Finset.univ (fun i _ => hA_meas i)
      exact h1.trans (add_le_add (h2.trans (Finset.sum_le_sum fun i _ => hA_le i)) hB_le)
    have hsum_lim : Tendsto (fun n =>
        ∑ i : Fin 4, ENNReal.ofReal (MA i) *
          eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - g i x) 2 μ) atTop (𝓝 0) := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
          Tendsto (fun n => ENNReal.ofReal (MA i) *
            eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - g i x) 2 μ) atTop (𝓝 0) := fun i _ => by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul (hψ_dir_lim i) (Or.inr ENNReal.ofReal_ne_top)
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ hterm
    have hB_lim : Tendsto (fun n =>
        ENNReal.ofReal MB * eLpNorm (fun x => ψ n x - u x) 2 μ) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hψ_val_lim (Or.inr ENNReal.ofReal_ne_top)
    have hrhs_lim : Tendsto (fun n =>
        (∑ i : Fin 4, ENNReal.ofReal (MA i) *
          eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - g i x) 2 μ) +
        ENNReal.ofReal MB * eLpNorm (fun x => ψ n x - u x) 2 μ) atTop (𝓝 0) := by
      simpa only [add_zero] using hsum_lim.add hB_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
      (fun _ => zero_le) hle
  exact ⟨L, ψ, hL_comp, hKL, hLU, hμZ, hu_μ, hg_μ, hpu_μ,
    fun n => ⟨hψ_sm n, hψ_comp n, hψ_L n, hψ_UZ n, hψ_Lp n, hψ_dir_Lp n, hψ_Pop_Lp n⟩,
    hψ_val_lim, hψ_dir_lim, hψ_Pop_lim⟩

set_option backward.isDefEq.respectTransparency false in
theorem deleted_axis_first_graph_closure_has_unique_full_weighted_weak_derivatives :
    let T := EuclideanSpace ℝ (Fin 2);
    let P := WithLp 2 (T × ℂ);
    ∀ (split : E4 ≃ₗᵢ[ℝ] P),
      let normal := fun x : E4 => (WithLp.ofLp (split x)).2;
      let Z := {x : E4 | normal x = 0};
      let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let m : Measure E4 := volume;
      ∀ (U : Set E4) (ρ : E4 → ℝ), IsOpen U → ContDiff ℝ ∞ ρ →
        (∀ x ∈ U, 0 < ρ x) →
        let μ := (m.withDensity fun x => ENNReal.ofReal (ρ x)).restrict U;
        ∀ (u : E4 → C) (g : Fin 4 → E4 → C) (ψ : ℕ → E4 → C),
          MemLp u 2 μ → (∀ i, MemLp (g i) 2 μ) →
          (∀ n, ContDiff ℝ ∞ (ψ n) ∧ HasCompactSupport (ψ n) ∧
            tsupport (ψ n) ⊆ U \ Z ∧ MemLp (ψ n) 2 μ ∧
            (∀ i : Fin 4, MemLp (fun x => fderiv ℝ (ψ n) x (basis i)) 2 μ)) →
          Tendsto (fun n => eLpNorm (fun x => ψ n x - u x) 2 μ) atTop (𝓝 0) →
          (∀ i : Fin 4, Tendsto (fun n =>
            eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - g i x) 2 μ) atTop (𝓝 0)) →
          let weak := fun (v : Fin 4 → E4 → C) =>
            ∀ (i : Fin 4) (φ : E4 → C), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ U →
            let adj := fun x => fderiv ℝ φ x (basis i) +
              (fderiv ℝ ρ x (basis i) / ρ x) • φ x;
            Integrable (fun x => inner ℂ (φ x) (v i x)) μ ∧
            Integrable (fun x => inner ℂ (adj x) (u x)) μ ∧
            (∫ x, inner ℂ (φ x) (v i x) ∂μ) =
              -(∫ x, inner ℂ (adj x) (u x) ∂μ);
          weak g ∧
            ∀ h : Fin 4 → E4 → C, (∀ i, MemLp (h i) 2 μ) → weak h →
              ∀ i : Fin 4, h i =ᵐ[μ] g i := by
  intro T P_prod split normal Z C m U ρ hU hρ hρ_pos μ u g ψ hu_μ hg_μ hψ_props
    hψ_val_lim hψ_dir_lim weak
  have hρ_meas : Measurable ρ := hρ.continuous.measurable
  -- Part 1: weak g
  have hweak_g : weak g := by
    intro i φ hφ hφC hφU adj
    let K : Set E4 := tsupport φ
    obtain ⟨Mρ₀, hMρ₀⟩ := hφC.exists_bound_of_continuousOn (hρ.continuous.continuousOn)
    let Mρ : ℝ := max Mρ₀ 0
    have hρ_le : ∀ x ∈ K, ρ x ≤ Mρ := fun x hx =>
      ((le_abs_self (ρ x)).trans (by simpa [Real.norm_eq_abs] using hMρ₀ x hx)).trans
        (le_max_left Mρ₀ 0)
    have hφ_Lp : MemLp φ 2 μ :=
      memLp_withDensity_restrict_of_memLp hU hρ_meas hρ_le
        (hφ.continuous.memLp_of_hasCompactSupport hφC)
        (fun x hx => image_eq_zero_of_notMem_tsupport hx)
    have hadj_contOn : ContinuousOn adj U := by
      have h1 : ContinuousOn (fun x => fderiv ℝ φ x (basis i)) U :=
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      have h2 : ContinuousOn (fun x => fderiv ℝ ρ x (basis i) / ρ x) U :=
        ((hρ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.div
          hρ.continuous.continuousOn (fun x hx => (hρ_pos x hx).ne')
      exact h1.add (h2.smul hφ.continuous.continuousOn)
    have hadj_out : ∀ x ∉ K, adj x = 0 := fun x hx => by
      dsimp only [adj]
      rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply,
        image_eq_zero_of_notMem_tsupport hx, smul_zero, add_zero]
    have hadj_Lp : MemLp adj 2 μ := by
      obtain ⟨M₀, hM₀⟩ := hφC.exists_bound_of_continuousOn (hadj_contOn.mono hφU)
      let M : ℝ := max M₀ 0
      have hM_le : ∀ x ∈ K, ‖adj x‖ ≤ M := fun x hx => (hM₀ x hx).trans (le_max_left M₀ 0)
      have hadj_meas_v : AEStronglyMeasurable adj m := by
        have hind : U.indicator adj = adj := by
          funext x
          by_cases hxU : x ∈ U
          · exact Set.indicator_of_mem hxU _
          · rw [Set.indicator_of_notMem hxU, hadj_out x fun h => hxU (hφU h)]
        rw [← hind, aestronglyMeasurable_indicator_iff hU.measurableSet]
        exact hadj_contOn.aestronglyMeasurable hU.measurableSet
      have hadj_m : MemLp adj 2 m := by
        have hdom : MemLp (K.indicator (fun _ : E4 => M)) 2 m :=
          memLp_indicator_const 2 hφC.isClosed.measurableSet M (Or.inr hφC.measure_lt_top.ne)
        refine hdom.mono' hadj_meas_v (Eventually.of_forall fun x => ?_)
        by_cases hxK : x ∈ K
        · rw [Set.indicator_of_mem hxK]
          exact hM_le x hxK
        · rw [Set.indicator_of_notMem hxK, hadj_out x hxK, norm_zero]
      exact memLp_withDensity_restrict_of_memLp hU hρ_meas hρ_le hadj_m hadj_out
    have hint_left : Integrable (fun x => inner ℂ (φ x) (g i x)) μ :=
      integrable_inner_of_memLp hφ_Lp (hg_μ i)
    have hint_right : Integrable (fun x => inner ℂ (adj x) (u x)) μ :=
      integrable_inner_of_memLp hadj_Lp hu_μ
    refine ⟨hint_left, hint_right, ?_⟩
    -- IBP for each smooth ψ n
    let Φ : E4 → C := fun x => ρ x • φ x
    have hΦ_sm : ContDiff ℝ ∞ Φ := hρ.smul hφ
    have hΦ_supp : tsupport Φ ⊆ K := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
      by_contra hnot
      exact hx (by dsimp only [Φ]; rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero])
    have hΦC : HasCompactSupport Φ := hφC.of_isClosed_subset (isClosed_tsupport _) hΦ_supp
    have hΦ_deriv : ∀ x ∈ U, fderiv ℝ Φ x (basis i) = ρ x • adj x := by
      intro x hxU
      have hsm : HasFDerivAt Φ
          (ρ x • fderiv ℝ φ x + (fderiv ℝ ρ x).smulRight (φ x)) x :=
        (hρ.differentiable (by simp) x).hasFDerivAt.smul
          (hφ.differentiable (by simp) x).hasFDerivAt
      rw [hsm.fderiv]
      dsimp only [adj]
      rw [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, smul_add, smul_smul,
        mul_div_cancel₀ _ (hρ_pos x hxU).ne']
    have hibp_n : ∀ n,
        (∫ x, inner ℂ (φ x) (fderiv ℝ (ψ n) x (basis i)) ∂μ) =
          -(∫ x, inner ℂ (adj x) (ψ n x) ∂μ) := by
      intro n
      have h1_out : ∀ x ∉ U, inner ℂ (φ x) (fderiv ℝ (ψ n) x (basis i)) = 0 := fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφU h), inner_zero_left]
      have h2_out : ∀ x ∉ U, inner ℂ (adj x) (ψ n x) = 0 := fun x hx => by
        rw [hadj_out x fun h => hx (hφU h), inner_zero_left]
      rw [integral_withDensity_restrict_eq hU hρ_meas hρ_pos h1_out,
        integral_withDensity_restrict_eq hU hρ_meas hρ_pos h2_out]
      have hlhs : (fun x => ρ x • inner ℂ (φ x) (fderiv ℝ (ψ n) x (basis i))) =
          fun x => inner ℂ (Φ x) (fderiv ℝ (ψ n) x (basis i)) := by
        funext x
        dsimp only [Φ]
        rw [inner_smul_left_eq_smul]
      have hrhs : (fun x => ρ x • inner ℂ (adj x) (ψ n x)) =
          fun x => inner ℂ (fderiv ℝ Φ x (basis i)) (ψ n x) := by
        funext x
        by_cases hxU : x ∈ U
        · rw [hΦ_deriv x hxU, inner_smul_left_eq_smul]
        · have hxK : x ∉ K := fun h => hxU (hφU h)
          rw [hadj_out x hxK, inner_zero_left, smul_zero,
            fderiv_of_notMem_tsupport ℝ fun h => hxK (hΦ_supp h),
            zero_apply, inner_zero_left]
      rw [hlhs, hrhs]
      exact integral_inner_fderiv_ibp hΦ_sm hΦC (hψ_props n).1 i
    -- Pass to limit n → ∞
    have hlim_left :
        Tendsto (fun n : ℕ => ∫ x, inner ℂ (φ x) (fderiv ℝ (ψ n) x (basis i)) ∂μ) atTop
          (𝓝 (∫ x, inner ℂ (φ x) (g i x) ∂μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ n, ‖(∫ x, inner ℂ (φ x) (fderiv ℝ (ψ n) x (basis i)) ∂μ) -
          (∫ x, inner ℂ (φ x) (g i x) ∂μ)‖ ≤
          (eLpNorm φ 2 μ).toReal *
            (eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - g i x) 2 μ).toReal := by
        intro n
        have hψ_int := integrable_inner_of_memLp hφ_Lp ((hψ_props n).2.2.2.2 i)
        rw [← integral_sub hψ_int hint_left]
        have hsub : (fun x => inner ℂ (φ x) (fderiv ℝ (ψ n) x (basis i)) - inner ℂ (φ x) (g i x)) =
            fun x => inner ℂ (φ x) (fderiv ℝ (ψ n) x (basis i) - g i x) := by
          funext x; exact (inner_sub_right _ _ _).symm
        rw [hsub]
        exact norm_integral_inner_le hφ_Lp (((hψ_props n).2.2.2.2 i).sub (hg_μ i))
      have htoReal : Tendsto
          (fun n : ℕ => (eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - g i x) 2 μ).toReal)
          atTop (𝓝 0) := by
        have h0 : Tendsto
            (fun n : ℕ => (eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - g i x) 2 μ).toReal)
            atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
          (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp (hψ_dir_lim i)
        rwa [ENNReal.toReal_zero] at h0
      have hprod : Tendsto (fun n : ℕ => (eLpNorm φ 2 μ).toReal *
          (eLpNorm (fun x => fderiv ℝ (ψ n) x (basis i) - g i x) 2 μ).toReal) atTop (𝓝 0) := by
        simpa only [mul_zero] using htoReal.const_mul (eLpNorm φ 2 μ).toReal
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
        (fun _ => norm_nonneg _) hbound
    have hlim_right :
        Tendsto (fun n : ℕ => -(∫ x, inner ℂ (adj x) (ψ n x) ∂μ)) atTop
          (𝓝 (-(∫ x, inner ℂ (adj x) (u x) ∂μ))) := by
      refine Tendsto.neg ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ n, ‖(∫ x, inner ℂ (adj x) (ψ n x) ∂μ) -
          (∫ x, inner ℂ (adj x) (u x) ∂μ)‖ ≤
          (eLpNorm adj 2 μ).toReal * (eLpNorm (fun x => ψ n x - u x) 2 μ).toReal := by
        intro n
        have hψ_int := integrable_inner_of_memLp hadj_Lp (hψ_props n).2.2.2.1
        rw [← integral_sub hψ_int hint_right]
        have hsub : (fun x => inner ℂ (adj x) (ψ n x) - inner ℂ (adj x) (u x)) =
            fun x => inner ℂ (adj x) (ψ n x - u x) := by
          funext x; exact (inner_sub_right _ _ _).symm
        rw [hsub]
        exact norm_integral_inner_le hadj_Lp ((hψ_props n).2.2.2.1.sub hu_μ)
      have htoReal : Tendsto (fun n : ℕ => (eLpNorm (fun x => ψ n x - u x) 2 μ).toReal)
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ => (eLpNorm (fun x => ψ n x - u x) 2 μ).toReal)
            atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
          (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hψ_val_lim
        rwa [ENNReal.toReal_zero] at h0
      have hprod : Tendsto (fun n : ℕ => (eLpNorm adj 2 μ).toReal *
          (eLpNorm (fun x => ψ n x - u x) 2 μ).toReal) atTop (𝓝 0) := by
        simpa only [mul_zero] using htoReal.const_mul (eLpNorm adj 2 μ).toReal
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
        (fun _ => norm_nonneg _) hbound
    simp_rw [hibp_n] at hlim_left
    exact tendsto_nhds_unique hlim_left hlim_right
  -- Part 2: Uniqueness via IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
  refine ⟨hweak_g, ?_⟩
  have : IsLocallyFiniteMeasure μ := by
    refine ⟨fun x => ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩⟩
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hρ.continuous.continuousOn
    let M : ℝ := max M₀ 0
    have hle_M : ∀ y ∈ Metric.closedBall x 1, ρ y ≤ M := fun y hy =>
      ((le_abs_self (ρ y)).trans (by simpa [Real.norm_eq_abs] using hM₀ y hy)).trans
        (le_max_left M₀ 0)
    have hwd_le : (m.withDensity fun y => ENNReal.ofReal (ρ y)) (Metric.closedBall x 1) ≤
        ENNReal.ofReal M * m (Metric.closedBall x 1) := by
      rw [withDensity_apply _ Metric.isClosed_closedBall.measurableSet]
      calc
        (∫⁻ y in Metric.closedBall x 1, ENNReal.ofReal (ρ y) ∂m)
            ≤ ∫⁻ _ in Metric.closedBall x 1, ENNReal.ofReal M ∂m :=
              setLIntegral_mono' Metric.isClosed_closedBall.measurableSet
                fun y hy => ENNReal.ofReal_le_ofReal (hle_M y hy)
        _ = ENNReal.ofReal M * m (Metric.closedBall x 1) := setLIntegral_const _ _
    exact lt_of_le_of_lt ((Measure.restrict_apply_le (s := U) _).trans hwd_le)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall x 1).measure_lt_top)
  intro h hh_μ hweak_h i
  let d : E4 → C := fun x => h i x - g i x
  have hd_Lp : MemLp d 2 μ := (hh_μ i).sub (hg_μ i)
  have hd_loc : LocallyIntegrableOn d U μ := (hd_Lp.locallyIntegrable (by norm_num)).locallyIntegrableOn U
  have hzero_on_U : ∀ᵐ x ∂μ, x ∈ U → d x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hd_loc fun f hf hfC hfU => ?_
    have hf_int : Integrable (fun x : E4 => f x • d x) μ :=
      (hd_Lp.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
        hf.continuous hfC
    have hinner_zero : ∀ e : C, inner ℂ e (∫ x : E4, f x • d x ∂μ) = 0 := by
      intro e
      let φ : E4 → C := fun x => f x • e
      have hφ_sm : ContDiff ℝ ∞ φ := hf.smul contDiff_const
      have hφ_supp : tsupport φ ⊆ tsupport f := by
        refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
        by_contra hnot
        exact hx (by dsimp only [φ]; rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul])
      have hφC : HasCompactSupport φ := hfC.of_isClosed_subset (isClosed_tsupport _) hφ_supp
      obtain ⟨hh1, _, hh3⟩ := hweak_h i φ hφ_sm hφC (hφ_supp.trans hfU)
      obtain ⟨hg1, _, hg3⟩ := hweak_g i φ hφ_sm hφC (hφ_supp.trans hfU)
      have hdiff0 : (∫ x : E4, inner ℂ (φ x) (d x) ∂μ) = 0 := by
        have hsub : (fun x => inner ℂ (φ x) (d x)) =
            fun x => inner ℂ (φ x) (h i x) - inner ℂ (φ x) (g i x) := by
          funext x; exact inner_sub_right _ _ _
        rw [hsub, integral_sub hh1 hg1, hh3, hg3, sub_self]
      have hcomm : inner ℂ e (∫ x : E4, f x • d x ∂μ) =
          ∫ x : E4, inner ℂ e (f x • d x) ∂μ :=
        ((innerSL ℂ e).integral_comp_comm hf_int).symm
      rw [hcomm]
      have heq_in : (fun x : E4 => inner ℂ e (f x • d x)) = fun x : E4 => inner ℂ (φ x) (d x) := by
        funext x
        dsimp only [φ]
        rw [inner_smul_right_eq_smul, inner_smul_left_eq_smul]
      rw [heq_in]
      exact hdiff0
    exact inner_self_eq_zero.mp (hinner_zero (∫ x : E4, f x • d x ∂μ))
  filter_upwards [ae_restrict_mem hU.measurableSet, hzero_on_U] with x hxU hx0
  exact sub_eq_zero.mp (hx0 hxU)

set_option backward.isDefEq.respectTransparency false in
theorem deleted_axis_weighted_asd_kernel_has_same_full_axis_smooth_representative :
    let T := EuclideanSpace ℝ (Fin 2);
    let P := WithLp 2 (T × ℂ);
    ∀ (split : E4 ≃ₗᵢ[ℝ] P),
      let normal := fun x : E4 => (WithLp.ofLp (split x)).2;
      let Z := {x : E4 | normal x = 0};
      let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let M := C →L[ℂ] C;
      let μ : Measure E4 := volume;
      let Act := fun (A : Fin 4 → E4 → M) (B : E4 → M) (ψ : E4 → C) (x : E4) =>
        (∑ i : Fin 4, A i x (fderiv ℝ ψ x (basis i))) + B x (ψ x);
      ∀ (U : Set E4) (c : E4), IsOpen U → c ∈ U →
      ∀ (A Q : Fin 4 → E4 → M) (B N : E4 → M),
        (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) U ∧ ContDiffOn ℝ ∞ (Q i) U) →
        ContDiffOn ℝ ∞ B U → ContDiffOn ℝ ∞ N U →
      ∀ w : E4 → ℝ, ContDiff ℝ ∞ w → (∀ x : E4, 0 < w x) →
        (∀ ψ η : E4 → C, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
          (∫ x : E4, w x • inner ℂ (η x) (Act A B ψ x) ∂μ) =
            ∫ x : E4, w x • inner ℂ (Act Q N η x) (ψ x) ∂μ) →
      ∀ (ellipticConstant : ℝ), 0 < ellipticConstant →
        (∀ (ξ : E4) (z : C),
          ellipticConstant * (∑ i : Fin 4, (ξ i) ^ 2) * ‖z‖ ^ 2 ≤ ‖∑ i : Fin 4, ξ i • A i c z‖ ^ 2) →
      ∀ u : E4 → C,
        (∀ S : Set E4, IsCompact S → S ⊆ U → MemLp u 2 (μ.restrict S)) →
        (∀ η : E4 → C, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U \ Z →
          Integrable (fun x : E4 => w x • inner ℂ (Act Q N η x) (u x)) μ ∧
          (∫ x : E4, w x • inner ℂ (Act Q N η x) (u x) ∂μ) = 0) →
      ((μ.withDensity fun x => ENNReal.ofReal (w x)).restrict U) Z = 0 ∧
      (∀ η : E4 → C, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
        Integrable (fun x : E4 => w x • inner ℂ (Act Q N η x) (u x)) μ ∧
        (∫ x : E4, w x • inner ℂ (Act Q N η x) (u x) ∂μ) = 0) ∧
      ∃ (r : ℝ) (v : E4 → C), 0 < r ∧ Metric.closedBall c r ⊆ U ∧
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U ∧
        v =ᵐ[μ.restrict (Metric.ball c r)] u ∧
        v =ᵐ[(μ.restrict (Metric.ball c r)).withDensity (fun x : E4 => ENNReal.ofReal (w x))] u := by
  intro T P_prod split normal Z C M μ Act U c hU hc A Q B N hAQ hB hN w hw hw_pos hGreen
    ellipticConstant hell_pos hell_bound u hu_loc hWeakDel
  let μw : Measure E4 := (μ.withDensity fun x => ENNReal.ofReal (w x)).restrict U
  have hw_meas : Measurable w := hw.continuous.measurable
  -- Part 1: μw Z = 0
  have hμwZ : μw Z = 0 :=
    (OriginalCodimensionTwoSobolevExtension.all_finite_native_weak_jets_extend_across_codimension_two.{0, 0}
      split U w hU hw_meas hw.continuous.continuousOn (fun x _ => hw_pos x) ℂ
      (fun _ => C) (fun _ _ => 0) (fun _ _ => 0) 0 (fun _ _ => 0)
      (fun _ hj => absurd hj (Nat.not_lt_zero _))
      (fun _ _ => MemLp.zero)
      (fun _ hj => absurd hj (Nat.not_lt_zero _))).1
  -- Part 2: Extend weak equation from U \ Z to all of U
  have hWeakU : ∀ η : E4 → C, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
      Integrable (fun x : E4 => w x • inner ℂ (Act Q N η x) (u x)) μ ∧
      (∫ x : E4, w x • inner ℂ (Act Q N η x) (u x) ∂μ) = 0 := by
    intro η hη hηC hηU
    let K : Set E4 := tsupport η
    have hK : IsCompact K := hηC
    obtain ⟨Mw₀, hMw₀⟩ := hK.exists_bound_of_continuousOn hw.continuous.continuousOn
    let Mw : ℝ := max Mw₀ 0
    have hw_le : ∀ x ∈ K, w x ≤ Mw := fun x hx =>
      ((le_abs_self (w x)).trans (by simpa [Real.norm_eq_abs] using hMw₀ x hx)).trans
        (le_max_left Mw₀ 0)
    have hMQ_exists : ∀ i : Fin 4, ∃ MQi : ℝ, 0 ≤ MQi ∧ ∀ x ∈ K, ‖Q i x‖ ≤ MQi := by
      intro i
      obtain ⟨M₀, hM₀⟩ := IsCompact.exists_bound_of_continuousOn
        (E := M) (f := Q i) hK (((hAQ i).2.continuousOn).mono hηU)
      exact ⟨max M₀ 0, le_max_right M₀ 0, fun x hx => (hM₀ x hx).trans (le_max_left M₀ 0)⟩
    choose MQ hMQ_nn hMQ_le using hMQ_exists
    obtain ⟨MN₀, hMN₀⟩ := IsCompact.exists_bound_of_continuousOn
      (E := M) (f := N) hK (hN.continuousOn.mono hηU)
    let MN : ℝ := max MN₀ 0
    have hMN_le : ∀ x ∈ K, ‖N x‖ ≤ MN := fun x hx => (hMN₀ x hx).trans (le_max_left MN₀ 0)
    -- uK = K.indicator u is in L^2(μw)
    let uK : E4 → C := K.indicator u
    have huK_m : MemLp uK 2 μ := (memLp_indicator_iff_restrict hK.isClosed.measurableSet).mpr (hu_loc K hK hηU)
    have huK_w : MemLp uK 2 μw :=
      memLp_withDensity_restrict_of_memLp hU hw_meas hw_le huK_m
        (fun x hx => Set.indicator_of_notMem hx u)
    -- Approximating sequence ψ n → η supported in K ∩ (U \ Z)
    obtain ⟨ψ, hψ_props, hη_Lp, hdη_Lp, hval_lim, hgrad_lim⟩ :=
      OriginalCodimensionTwoSobolevExtension.compact_full_axis_tests_are_limits_of_deleted_axis_tests.{0}
        split U w hU hw_meas hw.continuous.continuousOn (fun x _ => hw_pos x) C η hη hηC hηU
    have hAct_memLp : ∀ φ : E4 → C, ContDiff ℝ ∞ φ → tsupport φ ⊆ K →
        MemLp φ 2 μw → MemLp (fderiv ℝ φ) 2 μw → MemLp (Act Q N φ) 2 μw := by
      intro φ hφ hφK hφLp hdφLp
      have hQ_Lp : ∀ i : Fin 4, MemLp (fun x => Q i x (fderiv ℝ φ x (basis i))) 2 μw := by
        intro i
        have hmeas : AEStronglyMeasurable (fun x => Q i x (fderiv ℝ φ x (basis i))) μw :=
          (((hAQ i).2.continuousOn.clm_apply
            ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)).aestronglyMeasurable
            hU.measurableSet
        refine hdφLp.of_le_mul (c := MQ i * ‖basis i‖) hmeas (Eventually.of_forall fun x => ?_)
        by_cases hxK : x ∈ K
        · calc
            ‖Q i x (fderiv ℝ φ x (basis i))‖
                ≤ ‖Q i x‖ * ‖fderiv ℝ φ x (basis i)‖ := (Q i x).le_opNorm _
            _ ≤ MQ i * (‖fderiv ℝ φ x‖ * ‖basis i‖) :=
                mul_le_mul (hMQ_le i x hxK) ((fderiv ℝ φ x).le_opNorm (basis i))
                  (norm_nonneg _) (hMQ_nn i)
            _ = (MQ i * ‖basis i‖) * ‖fderiv ℝ φ x‖ := by ring
        · rw [fderiv_of_notMem_tsupport ℝ fun h => hxK (hφK h),
            zero_apply, map_zero, norm_zero]
          exact mul_nonneg (mul_nonneg (hMQ_nn i) (norm_nonneg _)) (norm_nonneg _)
      have hN_meas : AEStronglyMeasurable (fun x => N x (φ x)) μw :=
        (hN.continuousOn.clm_apply hφ.continuous.continuousOn).aestronglyMeasurable hU.measurableSet
      have hN_Lp : MemLp (fun x => N x (φ x)) 2 μw := by
        refine hφLp.of_le_mul (c := MN) hN_meas (Eventually.of_forall fun x => ?_)
        by_cases hxK : x ∈ K
        · exact ((N x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hMN_le x hxK) (norm_nonneg _))
        · simp [image_eq_zero_of_notMem_tsupport fun h => hxK (hφK h)]
      exact (memLp_finsetSum Finset.univ fun i _ => hQ_Lp i).add hN_Lp
    have hAct_η_Lp : MemLp (Act Q N η) 2 μw := hAct_memLp η hη subset_rfl hη_Lp hdη_Lp
    have hAct_ψ_Lp : ∀ n, MemLp (Act Q N (ψ n)) 2 μw := fun n =>
      hAct_memLp (ψ n) (hψ_props n).1 (hψ_props n).2.2.1 (hψ_props n).2.2.2.2.1 (hψ_props n).2.2.2.2.2
    have hAct_out : ∀ φ : E4 → C, tsupport φ ⊆ K → ∀ x ∉ K, Act Q N φ x = 0 := by
      intro φ hφK x hxK
      dsimp only [Act]
      have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxK (hφK h)
      have h2 : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ fun h => hxK (hφK h)
      simp [h1, h2]
    have hInner_uK_eq : ∀ φ : E4 → C, tsupport φ ⊆ K →
        (fun x => w x • inner ℂ (Act Q N φ x) (uK x)) =
          fun x => w x • inner ℂ (Act Q N φ x) (u x) := by
      intro φ hφK
      funext x
      by_cases hxK : x ∈ K
      · simp [uK, Set.indicator_of_mem hxK]
      · simp [hAct_out φ hφK x hxK]
    have hint_η_w : Integrable (fun x => inner ℂ (Act Q N η x) (uK x)) μw :=
      integrable_inner_of_memLp hAct_η_Lp huK_w
    have hint_η_m : Integrable (fun x => w x • inner ℂ (Act Q N η x) (u x)) μ := by
      rw [← hInner_uK_eq η subset_rfl]
      exact (integrable_withDensity_restrict_iff hU hw_meas (fun x _ => hw_pos x)
        (fun x hx => by simp [hAct_out η subset_rfl x fun h => hx (hηU h)])).mp hint_η_w
    refine ⟨hint_η_m, ?_⟩
    have hAct_diff_lim :
        Tendsto (fun n => eLpNorm (fun x => Act Q N (ψ n) x - Act Q N η x) 2 μw) atTop (𝓝 0) := by
      have hle : ∀ n, eLpNorm (fun x => Act Q N (ψ n) x - Act Q N η x) 2 μw ≤
          (∑ i : Fin 4, ENNReal.ofReal (MQ i * ‖basis i‖) *
            eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ η x) 2 μw) +
          ENNReal.ofReal MN * eLpNorm (fun x => ψ n x - η x) 2 μw := by
        intro n
        have hsplit : ∀ x, Act Q N (ψ n) x - Act Q N η x =
            (∑ i : Fin 4, Q i x ((fderiv ℝ (ψ n) x - fderiv ℝ η x) (basis i))) +
              N x (ψ n x - η x) := by
          intro x
          dsimp only [Act]
          simp_rw [sub_apply, map_sub, Finset.sum_sub_distrib]
          abel
        simp_rw [hsplit]
        have hQ_meas : ∀ i : Fin 4,
            AEStronglyMeasurable (fun x => Q i x ((fderiv ℝ (ψ n) x - fderiv ℝ η x) (basis i))) μw :=
          fun i => (((hAQ i).2.continuousOn).clm_apply
            ((((hψ_props n).1.continuous_fderiv (by simp)).sub
              (hη.continuous_fderiv (by simp))).clm_apply continuous_const).continuousOn).aestronglyMeasurable
            hU.measurableSet
        have hsum_meas : AEStronglyMeasurable
            (fun x => ∑ i : Fin 4, Q i x ((fderiv ℝ (ψ n) x - fderiv ℝ η x) (basis i))) μw :=
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => hQ_meas i
        have hN_meas : AEStronglyMeasurable (fun x => N x (ψ n x - η x)) μw :=
          (hN.continuousOn.clm_apply
            ((hψ_props n).1.continuous.sub hη.continuous).continuousOn).aestronglyMeasurable
            hU.measurableSet
        have hQ_le : ∀ i : Fin 4,
            eLpNorm (fun x => Q i x ((fderiv ℝ (ψ n) x - fderiv ℝ η x) (basis i))) 2 μw ≤
              ENNReal.ofReal (MQ i * ‖basis i‖) *
                eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ η x) 2 μw := by
          intro i
          refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hQ_meas i) (Eventually.of_forall fun x => ?_) 2
          by_cases hxK : x ∈ K
          · calc
              ‖Q i x ((fderiv ℝ (ψ n) x - fderiv ℝ η x) (basis i))‖
                  ≤ ‖Q i x‖ * ‖(fderiv ℝ (ψ n) x - fderiv ℝ η x) (basis i)‖ := (Q i x).le_opNorm _
              _ ≤ MQ i * (‖fderiv ℝ (ψ n) x - fderiv ℝ η x‖ * ‖basis i‖) :=
                  mul_le_mul (hMQ_le i x hxK)
                    ((fderiv ℝ (ψ n) x - fderiv ℝ η x).le_opNorm (basis i))
                    (norm_nonneg _) (hMQ_nn i)
              _ = (MQ i * ‖basis i‖) * ‖fderiv ℝ (ψ n) x - fderiv ℝ η x‖ := by ring
          · have h1 : fderiv ℝ (ψ n) x = 0 :=
              fderiv_of_notMem_tsupport ℝ fun h => hxK ((hψ_props n).2.2.1 h)
            have h2 : fderiv ℝ η x = 0 := fderiv_of_notMem_tsupport ℝ hxK
            simp [h1, h2]
        have hN_le : eLpNorm (fun x => N x (ψ n x - η x)) 2 μw ≤
            ENNReal.ofReal MN * eLpNorm (fun x => ψ n x - η x) 2 μw := by
          refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hN_meas (Eventually.of_forall fun x => ?_) 2
          by_cases hxK : x ∈ K
          · exact ((N x).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hMN_le x hxK) (norm_nonneg _))
          · have h1 : ψ n x = 0 :=
              image_eq_zero_of_notMem_tsupport fun h => hxK ((hψ_props n).2.2.1 h)
            have h2 : η x = 0 := image_eq_zero_of_notMem_tsupport hxK
            simp [h1, h2]
        have h1 := eLpNorm_two_add_le hsum_meas hN_meas
        have h2 := eLpNorm_two_finset_sum_le Finset.univ (fun i _ => hQ_meas i)
        exact h1.trans (add_le_add (h2.trans (Finset.sum_le_sum fun i _ => hQ_le i)) hN_le)
      have hsum_lim : Tendsto (fun n =>
          ∑ i : Fin 4, ENNReal.ofReal (MQ i * ‖basis i‖) *
            eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ η x) 2 μw) atTop (𝓝 0) := by
        have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
            Tendsto (fun n => ENNReal.ofReal (MQ i * ‖basis i‖) *
              eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ η x) 2 μw) atTop (𝓝 0) := fun i _ => by
          simpa only [mul_zero] using
            ENNReal.Tendsto.const_mul hgrad_lim (Or.inr ENNReal.ofReal_ne_top)
        simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ hterm
      have hN_lim : Tendsto (fun n =>
          ENNReal.ofReal MN * eLpNorm (fun x => ψ n x - η x) 2 μw) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hval_lim (Or.inr ENNReal.ofReal_ne_top)
      have hrhs_lim : Tendsto (fun n =>
          (∑ i : Fin 4, ENNReal.ofReal (MQ i * ‖basis i‖) *
            eLpNorm (fun x => fderiv ℝ (ψ n) x - fderiv ℝ η x) 2 μw) +
          ENNReal.ofReal MN * eLpNorm (fun x => ψ n x - η x) 2 μw) atTop (𝓝 0) := by
        simpa only [add_zero] using hsum_lim.add hN_lim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
        (fun _ => zero_le) hle
    have hlim_int :
        Tendsto (fun n => ∫ x, inner ℂ (Act Q N (ψ n) x) (uK x) ∂μw) atTop
          (𝓝 (∫ x, inner ℂ (Act Q N η x) (uK x) ∂μw)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ n, ‖(∫ x, inner ℂ (Act Q N (ψ n) x) (uK x) ∂μw) -
          (∫ x, inner ℂ (Act Q N η x) (uK x) ∂μw)‖ ≤
          (eLpNorm (fun x => Act Q N (ψ n) x - Act Q N η x) 2 μw).toReal *
            (eLpNorm uK 2 μw).toReal := by
        intro n
        have hψ_int := integrable_inner_of_memLp (hAct_ψ_Lp n) huK_w
        rw [← integral_sub hψ_int hint_η_w]
        have hsub : (fun x => inner ℂ (Act Q N (ψ n) x) (uK x) - inner ℂ (Act Q N η x) (uK x)) =
            fun x => inner ℂ (Act Q N (ψ n) x - Act Q N η x) (uK x) := by
          funext x; exact (inner_sub_left _ _ _).symm
        rw [hsub]
        exact norm_integral_inner_le ((hAct_ψ_Lp n).sub hAct_η_Lp) huK_w
      have htoReal : Tendsto
          (fun n => (eLpNorm (fun x => Act Q N (ψ n) x - Act Q N η x) 2 μw).toReal) atTop (𝓝 0) := by
        have h0 : Tendsto
            (fun n => (eLpNorm (fun x => Act Q N (ψ n) x - Act Q N η x) 2 μw).toReal)
            atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
          (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hAct_diff_lim
        rwa [ENNReal.toReal_zero] at h0
      have hprod : Tendsto (fun n =>
          (eLpNorm (fun x => Act Q N (ψ n) x - Act Q N η x) 2 μw).toReal *
            (eLpNorm uK 2 μw).toReal) atTop (𝓝 0) := by
        simpa only [zero_mul] using htoReal.mul_const (eLpNorm uK 2 μw).toReal
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
        (fun _ => norm_nonneg _) hbound
    have hzero_n : ∀ n, (∫ x, inner ℂ (Act Q N (ψ n) x) (uK x) ∂μw) = 0 := by
      intro n
      rw [integral_withDensity_restrict_eq hU hw_meas (fun x _ => hw_pos x)
        (fun x hx => by simp [hAct_out (ψ n) (hψ_props n).2.2.1 x fun h => hx (hηU h)]),
        hInner_uK_eq (ψ n) (hψ_props n).2.2.1]
      exact (hWeakDel (ψ n) (hψ_props n).1 (hψ_props n).2.1 (hψ_props n).2.2.2.1).2
    have hlim_zero : Tendsto (fun n => ∫ x, inner ℂ (Act Q N (ψ n) x) (uK x) ∂μw) atTop (𝓝 0) := by
      simp_rw [hzero_n]
      exact tendsto_const_nhds
    have hη_w_zero : (∫ x, inner ℂ (Act Q N η x) (uK x) ∂μw) = 0 :=
      tendsto_nhds_unique hlim_int hlim_zero
    rw [← hInner_uK_eq η subset_rfl,
      ← integral_withDensity_restrict_eq hU hw_meas (fun x _ => hw_pos x)
        (fun x hx => by simp [hAct_out η subset_rfl x fun h => hx (hηU h)])]
    exact hη_w_zero
  -- Part 3: Smooth local representative via B429
  refine ⟨hμwZ, hWeakU, ?_⟩
  exact FourCoordinateWeightedWeakDiracKernelSmoothRepresentative.original_weighted_weak_dirac_kernel_smooth_representative
    U c hU hc A Q B N hAQ hB hN w hw hw_pos hGreen ellipticConstant hell_pos hell_bound u hu_loc hWeakU

end KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain
