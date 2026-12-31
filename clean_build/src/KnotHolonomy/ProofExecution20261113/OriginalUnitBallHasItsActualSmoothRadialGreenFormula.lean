import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualValueTrace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualSmoothRadialGreenFormula

universe u

open private sphere_norm from KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualValueTrace

private abbrev X := S4StereographicMetric.E4
private abbrev S := ↥(Metric.sphere (0 : X) 1)
private abbrev σ : Measure S := (volume : Measure X).toSphere
private abbrev B := Metric.ball (0 : X) 1
private abbrev J : Set ℝ := Icc 0 1

private def ε (n : ℕ) : ℝ := ((n : ℝ) + 4)⁻¹
private def r₀ (n : ℕ) : ℝ := 1 - ε n - ε n
private def r₁ (n : ℕ) : ℝ := 1 - ε n
private def radius (n : ℕ) (t : ℝ) : ℝ := r₁ n - ε n * t
private def cutoff (n : ℕ) (x : X) : ℝ :=
  Real.smoothTransition ((r₁ n - ‖x‖) / ε n)

private theorem epsilon_bounds (n : ℕ) : 0 < ε n ∧ ε n ≤ 1 / 4 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have h : 0 < (n : ℝ) + 4 := by linarith
  exact ⟨inv_pos.mpr h, by
    change ((n : ℝ) + 4)⁻¹ ≤ 1 / 4
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem epsilon_tendsto : Tendsto ε atTop (nhds 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
  apply h.congr
  intro n
  change (1 : ℝ) / (((n + 3 : ℕ) : ℝ) + 1) = ((n : ℝ) + 4)⁻¹
  norm_num [Nat.cast_add, add_assoc, one_div]

private theorem annulus_radii (n : ℕ) : 0 < r₀ n ∧ r₀ n ≤ r₁ n ∧ r₁ n < 1 := by
  obtain ⟨hp, hh⟩ := epsilon_bounds n
  unfold r₀ r₁
  constructor
  · linarith
  constructor <;> linarith

private theorem radius_mem (n : ℕ) {t : ℝ} (ht : t ∈ J) : radius n t ∈ Icc (r₀ n) (r₁ n) := by
  have he := (epsilon_bounds n).1.le
  change 0 ≤ t ∧ t ≤ 1 at ht
  constructor
  · have h := mul_le_mul_of_nonneg_left ht.2 he
    dsimp [radius, r₀, r₁]
    linarith
  · exact sub_le_self _ (mul_nonneg he ht.1)

private theorem cutoff_zero (n : ℕ) {x : X} (hx : r₁ n ≤ ‖x‖) : cutoff n x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (epsilon_bounds n).1.le)

private theorem cutoff_one (n : ℕ) {x : X} (hx : ‖x‖ ≤ r₀ n) : cutoff n x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (epsilon_bounds n).1).2
  dsimp [r₀] at hx
  dsimp [r₁]
  linarith

private theorem cutoff_contDiff (n : ℕ) : ContDiff ℝ ∞ (cutoff n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    have hn : {y : X | ‖y‖ < r₀ n} ∈ nhds (0 : X) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds
        (by simpa only [mem_ofPred_eq, norm_zero] using (annulus_radii n).1)
    filter_upwards [hn] with y hy
    exact cutoff_one n (le_of_lt hy)
  · exact Real.smoothTransition.contDiffAt.comp x
      ((contDiffAt_const.sub (contDiffAt_norm ℝ hx)).div_const _)

private theorem cutoff_support (n : ℕ) : HasCompactSupport (cutoff n) ∧ tsupport (cutoff n) ⊆ B := by
  have h₁ : tsupport (cutoff n) ⊆ Metric.closedBall (0 : X) (r₁ n) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hx (cutoff_zero n h.le)
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h₁,
    h₁.trans (closedBall_subset_ball (annulus_radii n).2.2)⟩

private theorem cutoff_fderiv_off_annulus (n : ℕ) {x : X}
    (hx : ‖x‖ ∉ Icc (r₀ n) (r₁ n)) : fderiv ℝ (cutoff n) x = 0 := by
  rw [mem_Icc, not_and_or] at hx
  rcases hx with hlo | hhi
  · have h : cutoff n =ᶠ[nhds x] (fun _ => 1) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (lt_of_not_ge hlo)]
        with y hy
      exact cutoff_one n (le_of_lt hy)
    rw [h.fderiv_eq]
    exact fderiv_const_apply _
  · have h : cutoff n =ᶠ[nhds x] (fun _ => 0) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hhi)]
        with y hy
      exact cutoff_zero n (le_of_lt hy)
    rw [h.fderiv_eq]
    exact fderiv_const_apply _

private theorem euclidean_norm_derivative {x : X} (hx : x ≠ 0) :
    HasFDerivAt (norm : X → ℝ) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hp := norm_pos_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hp.ne')
  convert h using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg y)).symm
  · ext y
    simp only [Real.sqrt_sq (norm_nonneg x), smul_apply, smul_eq_mul,
      two_smul, add_apply]
    field_simp [hp.ne']
    ring

private theorem minus_cutoff_fderiv_polar (n : ℕ) (ξ : S) (i : Fin 4) {r : ℝ}
    (hr : 0 < r) : -fderiv ℝ (cutoff n) (r • (ξ : X)) (S4StereographicMetric.basis i) =
      (deriv Real.smoothTransition ((r₁ n - r) / ε n) / ε n) * (ξ : X) i := by
  let z : X := r • (ξ : X)
  have hzNorm : ‖z‖ = r := by
    dsimp [z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, sphere_norm, mul_one]
  have hz : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hzNorm
    exact hr.ne' hzNorm.symm
  have hnorm := euclidean_norm_derivative hz
  have ha' := (((hasFDerivAt_const (𝕜 := ℝ) (r₁ n) z).sub hnorm).const_smul ((ε n)⁻¹))
  have ha : HasFDerivAt (fun x : X => (r₁ n - ‖x‖) / ε n)
      ((ε n)⁻¹ • (0 - ‖z‖⁻¹ • innerSL ℝ z)) z := by
    convert ha' using 1
    funext x
    change (r₁ n - ‖x‖) / ε n = (ε n)⁻¹ * (r₁ n - ‖x‖)
    rw [div_eq_mul_inv, mul_comm]
  have hD : DifferentiableAt ℝ Real.smoothTransition ((r₁ n - ‖z‖) / ε n) :=
    (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by norm_num)
  have h := hD.hasDerivAt.comp_hasFDerivAt z ha
  have hF := h.fderiv
  change fderiv ℝ (cutoff n) z = _ at hF
  have hInner : inner ℝ z (S4StereographicMetric.basis i) = r * (ξ : X) i := by
    dsimp [z, S4StereographicMetric.basis]
    rw [real_inner_smul_left, EuclideanSpace.inner_single_right]
    simp
  change -fderiv ℝ (cutoff n) z (S4StereographicMetric.basis i) = _
  have hCancel : r⁻¹ * (r * (ξ : X) i) = (ξ : X) i := by
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  rw [hF]
  simp only [smul_apply, neg_apply, zero_sub, smul_eq_mul, innerSL_apply_apply,
    hInner, hzNorm, hCancel]
  ring

private theorem integrate_actual_polar_annulus
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (A : X → V) (hA : Integrable A volume) (a c : ℝ) (ha : 0 < a)
    (hOff : ∀ x : X, ‖x‖ ∉ Icc a c → A x = 0) :
    (∫ x : X, A x) = ∫ ξ : S, (∫ r in Icc a c, r ^ 3 • A (r • (ξ : X))) ∂σ := by
  let e := homeomorphUnitSphereProd X
  let R := ↥(Ioi (0 : ℝ))
  let μR := Measure.volumeIoiPow 3
  let K (z : S × R) := A (e.symm z : X)
  have hComp : K ∘ e = A ∘ (Subtype.val : ↥(({0} : Set X)ᶜ) → X) := by
    funext y
    change A (e.symm (e y) : X) = _
    rw [e.symm_apply_apply]
    rfl
  have hPreserve : MeasurePreserving e ((volume : Measure X).comap Subtype.val) (σ.prod μR) := by
    have hDim : Module.finrank ℝ X = 4 := by simp [X, S4StereographicMetric.E4]
    have h := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure X)
    rw [hDim] at h
    exact h
  have hSub : Integrable (K ∘ e) ((volume : Measure X).comap Subtype.val) := by
    rw [hComp]
    apply (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : X)).compl).mp
    simpa only [IntegrableOn, restrict_compl_singleton] using hA
  have hK : Integrable K (σ.prod μR) := (hPreserve.integrable_comp_emb e.measurableEmbedding).mp hSub
  have hInner (ξ : S) :
      (∫ r, K (ξ,r) ∂μR) = ∫ r in Icc a c, r ^ 3 • A (r • (ξ : X)) := by
    let U (r : ℝ) := r ^ 3 • A (r • (ξ : X))
    simp only [μR, Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul]
    · calc
        _ = ∫ r : R, U r.val ∂((volume : Measure ℝ).comap Subtype.val) := by
          apply integral_congr_ae
          filter_upwards with r
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg r.property.le 3)]
          rfl
        _ = ∫ r in Ioi (0 : ℝ), U r := integral_subtype_comap measurableSet_Ioi _
        _ = ∫ r in Icc a c, U r := by
          have hrestrict : ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).restrict (Icc a c) =
              (volume : Measure ℝ).restrict (Icc a c) := by
            have hSubset : Icc a c ⊆ Ioi (0 : ℝ) := fun _ hr => ha.trans_le (mem_Icc.mp hr).1
            rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hSubset]
          have hEq := setIntegral_eq_integral_of_ae_compl_eq_zero
            (μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))) (s := Icc a c) (f := U)
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hp hr
              have hp' : 0 < r := hp
              have hn : ‖r • (ξ : X)‖ = r := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp', sphere_norm, mul_one]
              have hr' : ‖r • (ξ : X)‖ ∉ Icc a c := by rwa [hn]
              change r ^ 3 • A (r • (ξ : X)) = 0
              rw [hOff _ hr', smul_zero])
          rw [hrestrict] at hEq
          exact hEq.symm
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  calc
    _ = ∫ y : ↥(({0} : Set X)ᶜ), (K ∘ e) y ∂((volume : Measure X).comap Subtype.val) := by
      rw [hComp]
      change (∫ x : X, A x) = ∫ y : ↥(({0} : Set X)ᶜ), A (y : X)
        ∂((volume : Measure X).comap Subtype.val)
      rw [integral_subtype_comap (measurableSet_singleton (0 : X)).compl, restrict_compl_singleton]
    _ = ∫ z, K z ∂(σ.prod μR) := hPreserve.integral_comp e.measurableEmbedding K
    _ = ∫ ξ : S, (∫ r, K (ξ,r) ∂μR) ∂σ := integral_prod K hK
    _ = _ := integral_congr_ae (Eventually.of_forall hInner)

private theorem directed_cutoff_identity
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (F : X → V) (hF : ContDiff ℝ 1 F) (i : Fin 4) (n : ℕ) :
    (∫ x : X, cutoff n x • fderiv ℝ F x (S4StereographicMetric.basis i)) =
      ∫ ξ : S, (∫ t in J, (deriv Real.smoothTransition t * (radius n t) ^ 3 * (ξ : X) i) •
        F (radius n t • (ξ : X))) ∂σ := by
  let v := S4StereographicMetric.basis i
  let A (x : X) := (-fderiv ℝ (cutoff n) x v) • F x
  have hχ := cutoff_contDiff n
  have hχc := (cutoff_support n).1
  have hDχ : Continuous (fun x : X => fderiv ℝ (cutoff n) x v) :=
    (hχ.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have hDF : Continuous (fun x : X => fderiv ℝ F x v) :=
    (hF.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)
  have hDχc : HasCompactSupport (fun x : X => fderiv ℝ (cutoff n) x v) := hχc.fderiv_apply ℝ v
  have hχ'F : Integrable (fun x : X => fderiv ℝ (cutoff n) x v • F x) volume :=
    (hDχ.smul hF.continuous).integrable_of_hasCompactSupport hDχc.smul_right
  have hχF' : Integrable (fun x : X => cutoff n x • fderiv ℝ F x v) volume :=
    (hχ.continuous.smul hDF).integrable_of_hasCompactSupport hχc.smul_right
  have hχF : Integrable (fun x : X => cutoff n x • F x) volume :=
    (hχ.continuous.smul hF.continuous).integrable_of_hasCompactSupport hχc.smul_right
  have hEq :
      (∫ x : X, cutoff n x • fderiv ℝ F x v) = ∫ x : X, A x := by
    rw [integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hχ'F hχF' hχF
      (fun x _ => hχ.differentiable (by simp) x) (fun x _ => hF.differentiable (by norm_num) x)]
    simp only [A, neg_smul, integral_neg]
  have hA : Integrable A volume := by
    have hNeg := hχ'F.neg
    change Integrable (fun x : X => -(fderiv ℝ (cutoff n) x v • F x)) volume at hNeg
    simpa only [A, neg_smul] using hNeg
  have hOff (x : X) (hx : ‖x‖ ∉ Icc (r₀ n) (r₁ n)) : A x = 0 := by
    simp only [A, cutoff_fderiv_off_annulus n hx, zero_apply, neg_zero, zero_smul]
  rw [hEq, integrate_actual_polar_annulus A hA _ _ (annulus_radii n).1 hOff]
  apply integral_congr_ae
  filter_upwards with ξ
  let H (r : ℝ) := r ^ 3 • A (r • (ξ : X))
  let K (t : ℝ) := (deriv Real.smoothTransition t * (radius n t) ^ 3 * (ξ : X) i) •
    F (radius n t • (ξ : X))
  change (∫ r in Icc (r₀ n) (r₁ n), H r) = ∫ t in J, K t
  have hSub := intervalIntegral.smul_integral_comp_add_mul
    (f := H) (a := (0 : ℝ)) (b := 1) (-ε n) (r₁ n)
  have hRadiusFun : (fun t : ℝ => r₁ n + (-ε n) * t) = radius n := by
    funext t
    simp only [radius, neg_mul, sub_eq_add_neg]
  have hArg (t : ℝ) : H (r₁ n + (-ε n) * t) = H (radius n t) :=
    congrArg H (congrFun hRadiusFun t)
  have hUpper : r₁ n + (-ε n) * 0 = r₁ n := by ring
  have hLower : r₁ n + (-ε n) * 1 = r₀ n := by unfold r₀ r₁; ring
  simp only [hArg, hUpper, hLower, neg_smul] at hSub
  have hSub' : (∫ r in (r₀ n)..(r₁ n), H r) =
      (ε n) • ∫ t in (0 : ℝ)..1, H (radius n t) := by
    rw [intervalIntegral.integral_symm (f := H) (a := r₁ n) (b := r₀ n)]
    rw [← hSub, neg_neg]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (annulus_radii n).2.1,
    hSub', ← intervalIntegral.integral_smul]
  change (∫ t in (0 : ℝ)..1, ε n • H (radius n t)) = ∫ t in Icc (0 : ℝ) 1, K t
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have hr := radius_mem n (Ioc_subset_Icc_self ht)
  have hrPos : 0 < radius n t := (annulus_radii n).1.trans_le hr.1
  have hε := (epsilon_bounds n).1.ne'
  have hArg' : (r₁ n - radius n t) / ε n = t := by
    unfold radius
    field_simp [hε]
    ring
  dsimp [H, A, K, v]
  rw [minus_cutoff_fderiv_polar n ξ i hrPos, hArg', smul_smul, smul_smul]
  congr 1
  field_simp [hε]

private theorem left_green_tendsto
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (D : X → V) (hD : Continuous D) :
    Tendsto (fun n => ∫ x : X, cutoff n x • D x) atTop (nhds (∫ x in B, D x)) := by
  let μ := (volume : Measure X).restrict B
  have hInt : Integrable D μ :=
    (hD.continuousOn.integrableOn_compact (isCompact_closedBall (0 : X) 1)).mono_set ball_subset_closedBall
  have hSub (n : ℕ) : (∫ x : X, cutoff n x • D x) = ∫ x, cutoff n x • D x ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hx' : x ∉ tsupport (cutoff n) := fun h => hx ((cutoff_support n).2 h)
    have hz := image_eq_zero_of_notMem_tsupport hx'
    simp only [hz, zero_smul]
  have hLim :
      Tendsto (fun n => ∫ x, cutoff n x • D x ∂μ) atTop (nhds (∫ x, D x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖D x‖)
      (fun n => ((cutoff_contDiff n).continuous.smul hD).aestronglyMeasurable) hInt.norm
    · intro n
      filter_upwards with x
      change ‖cutoff n x • D x‖ ≤ ‖D x‖
      simp only [cutoff, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hNorm : ‖x‖ < 1 := by
        simpa only [B, Metric.mem_ball, dist_zero_right] using hx
      apply tendsto_nhds_of_eventually_eq
      have hBall : 0 < (1 - ‖x‖) / 2 := by linarith
      filter_upwards [epsilon_tendsto.eventually (Iio_mem_nhds hBall)] with n hn
      have hx' : ‖x‖ ≤ r₀ n := by
        change ε n < (1 - ‖x‖) / 2 at hn
        dsimp [r₀]
        linarith
      change cutoff n x • D x = D x
      rw [cutoff_one n hx', one_smul]
  exact hLim.congr (fun n => (hSub n).symm)

private theorem right_green_tendsto
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (F : X → V) (hF : Continuous F) (i : Fin 4) :
    Tendsto (fun n => ∫ ξ : S, (∫ t in J,
      (deriv Real.smoothTransition t * (radius n t) ^ 3 * (ξ : X) i) •
        F (radius n t • (ξ : X))) ∂σ) atTop (nhds (∫ ξ : S, (ξ : X) i • F (ξ : X) ∂σ)) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : X) 1)
  let μt := (volume : Measure ℝ).restrict J
  let : IsFiniteMeasure μt := ⟨by simp [μt, J, Real.volume_Icc]⟩
  let μ := σ.prod μt
  let W (p : ℝ × (S × ℝ)) : V :=
    let r := 1 - p.1 - p.1 * p.2.2
    (deriv Real.smoothTransition p.2.2 * r ^ 3 * (p.2.1 : X) i) • F (r • (p.2.1 : X))
  have hSmooth : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hDeriv : Continuous (deriv Real.smoothTransition) := hSmooth.continuous_deriv (by norm_num)
  have hW : Continuous W := by
    dsimp [W]
    fun_prop
  let K : Set (ℝ × (S × ℝ)) := Icc (0 : ℝ) (1 / 4) ×ˢ (univ : Set S) ×ˢ J
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := (hK.image hW.norm).bddAbove
  have hIn : ∀ᵐ q : S × ℝ ∂μ, q.2 ∈ J :=
    (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := μt)).ae (ae_restrict_mem measurableSet_Icc)
  have hBound (e : ℝ) (he : e ∈ Icc (0 : ℝ) (1 / 4)) :
      ∀ᵐ q : S × ℝ ∂μ, ‖W (e, q)‖ ≤ M := by
    filter_upwards [hIn] with q hq
    exact hM ⟨(e,q), ⟨he, mem_univ _, hq⟩, rfl⟩
  have hInt (e : ℝ) (he : e ∈ Icc (0 : ℝ) (1 / 4)) :
      Integrable (fun q : S × ℝ => W (e, q)) μ :=
    (integrable_const M).mono'
      (hW.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable (hBound e he)
  have he (n : ℕ) : ε n ∈ Icc (0 : ℝ) (1 / 4) :=
    ⟨(epsilon_bounds n).1.le, (epsilon_bounds n).2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) := by norm_num
  have hConv :
      Tendsto (fun n => ∫ q, W (ε n, q) ∂μ) atTop (nhds (∫ q, W (0, q) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : S × ℝ => M)
      (fun n => (hInt (ε n) (he n)).aestronglyMeasurable) (integrable_const M)
      (fun n => hBound (ε n) (he n))
    filter_upwards with q
    exact hW.continuousAt.tendsto.comp (epsilon_tendsto.prodMk_nhds tendsto_const_nhds)
  have hFTC : (∫ t in J, deriv Real.smoothTransition t) = 1 := by
    change (∫ t in Icc (0 : ℝ) 1, deriv Real.smoothTransition t) = 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hSmooth.differentiable (by norm_num) t)
      (hDeriv.intervalIntegrable 0 1)]
    rw [Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero]
  have hLim : (∫ q, W (0, q) ∂μ) = ∫ ξ : S, (ξ : X) i • F (ξ : X) ∂σ := by
    rw [integral_prod _ (hInt 0 h0)]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [W, sub_zero, zero_mul, one_pow, one_smul, mul_smul]
    rw [integral_smul_const, show (∫ t, deriv Real.smoothTransition t ∂μt) = 1 from hFTC,
      one_smul]
  rw [hLim] at hConv
  refine hConv.congr fun n => ?_
  exact integral_prod _ (hInt (ε n) (he n))

theorem the_same_original_unit_ball_has_its_actual_smooth_radial_green_formula :
∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    let E4 := S4StereographicMetric.E4
    let S := ↥(Metric.sphere (0 : E4) 1)
    let σ : Measure S := (volume : Measure E4).toSphere
    let B := Metric.ball (0 : E4) 1
    let b := S4StereographicMetric.basis
    let ε := fun n : ℕ => ((n : ℝ) + 4)⁻¹
    let radius := fun (n : ℕ) (t : ℝ) => 1 - ε n - ε n * t
    let χ := fun (n : ℕ) (x : E4) => Real.smoothTransition ((1 - ε n - ‖x‖) / ε n)
    (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧ tsupport (χ n) ⊆ B) ∧
    ∀ (F : E4 → V), ContDiff ℝ 1 F → ∀ i : Fin 4,
      (∀ n, (∫ x : E4, χ n x • fderiv ℝ F x (b i)) =
        ∫ ξ : S, (∫ t in Set.Icc (0 : ℝ) 1,
          (deriv Real.smoothTransition t * (radius n t) ^ 3 * (ξ : E4) i) •
            F (radius n t • (ξ : E4))) ∂σ) ∧
      (∫ x in B, fderiv ℝ F x (b i)) =
        ∫ ξ : S, (ξ : E4) i • F (ξ : E4) ∂σ := by
  intro V _ _ _
  change (∀ n, ContDiff ℝ ∞ (cutoff n) ∧ HasCompactSupport (cutoff n) ∧ tsupport (cutoff n) ⊆ B) ∧ _
  refine ⟨fun n => ⟨cutoff_contDiff n, (cutoff_support n).1, (cutoff_support n).2⟩, ?_⟩
  intro F hF i
  refine ⟨directed_cutoff_identity F hF i, ?_⟩
  let D (x : X) := fderiv ℝ F x (S4StereographicMetric.basis i)
  have hD : Continuous D :=
    (hF.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)
  exact tendsto_nhds_unique (left_green_tendsto D hD)
    ((right_green_tendsto F hF.continuous i).congr fun n => (directed_cutoff_identity F hF i n).symm)

#print axioms the_same_original_unit_ball_has_its_actual_smooth_radial_green_formula

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualSmoothRadialGreenFormula
