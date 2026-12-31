import KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombNeumannInverseOnItsActualCompleteSpaces
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section

open MeasureTheory Set Filter Function Metric
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualValueTrace

universe u

private abbrev X := S4StereographicMetric.E4
private abbrev S := ↥(sphere (0 : X) 1)
private abbrev σ : Measure S := (volume : Measure X).toSphere
private abbrev B := ball (0 : X) 1
private abbrev collar := Ioo (1 / 2 : ℝ) 1
private instance collarFinite : IsFiniteMeasure ((volume : Measure ℝ).restrict collar) :=
  ⟨by
    simp only [Measure.restrict_apply_univ, collar, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩

private abbrev positiveRadius := ↥(Ioi (0 : ℝ))
private abbrev annulus : Set X := {y | ‖y‖ ∈ collar}

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem sphere_norm (x : S) : ‖(x : X)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

private theorem continuous_collar_integrable {a : ℝ → ℝ} (ha : Continuous a) :
    IntegrableOn a collar :=
  ha.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem cubic_holder_collar (a : ℝ → ℝ) (ha : Continuous a)
    (hNonneg : ∀ t, 0 ≤ a t) :
    (∫ r in collar, a r) ^ 3 ≤ ∫ r in collar, a r ^ 3 := by
  let μ : Measure ℝ := volume.restrict collar
  have hCube : Integrable (fun r => a r ^ 3) μ := continuous_collar_integrable (ha.pow 3)
  have hA : MemLp a (ENNReal.ofReal (3 : ℝ)) μ := by
    apply (integrable_norm_rpow_iff ha.aestronglyMeasurable (by norm_num) (by simp)).mp
    rw [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3 : ℝ))]
    apply hCube.congr
    refine Eventually.of_forall fun r => ?_
    change a r ^ (3 : ℕ) = ‖a r‖ ^ (3 : ℝ)
    rw [Real.norm_of_nonneg (hNonneg r)]
    exact (Real.rpow_natCast (a r) 3).symm
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (3 / 2 : ℝ)) μ :=
    memLp_const 1
  have hExp : (3 / 2 : ℝ).HolderConjugate 3 :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num : 1 < (3 / 2 : ℝ))).mpr (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hExp
    (Eventually.of_forall fun _ : ℝ => (zero_le_one : (0 : ℝ) ≤ 1))
    (Eventually.of_forall hNonneg) hOne hA
  simp only [one_mul, Real.one_rpow] at h
  have hMass : (∫ _ : ℝ, (1 : ℝ) ∂μ) = 1 / 2 := by
    rw [integral_const, smul_eq_mul, mul_one]
    norm_num [Measure.real, μ, collar, Real.volume_Ioo]
  let J := ∫ r in collar, a r ^ 3
  have hJ : 0 ≤ J := integral_nonneg (fun r => pow_nonneg (hNonneg r) 3)
  have hH : (∫ r in collar, a r) ≤ J ^ (1 / 3 : ℝ) := by
    have hv : (∫ r in collar, a r) ≤ (1 / 2 : ℝ) ^ (1 / (3 / 2) : ℝ) * J ^ (1 / 3 : ℝ) := by
      rw [hMass] at h
      have hPow (r : ℝ) : a r ^ (3 : ℝ) = a r ^ (3 : ℕ) := Real.rpow_natCast (a r) 3
      simpa only [J, μ, hPow] using h
    exact hv.trans (mul_le_of_le_one_left (Real.rpow_nonneg hJ _)
      (Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)))
  have hPower := pow_le_pow_left₀ (integral_nonneg hNonneg : 0 ≤ ∫ r in collar, a r) hH 3
  rw [← Real.rpow_mul_natCast hJ] at hPower
  norm_num at hPower
  exact hPower

omit [NormedSpace ℝ V] [CompleteSpace V] in
private theorem cubic_triangle (a b : V) :
    ‖a + b‖ ^ 3 ≤ 4 * (‖a‖ ^ 3 + ‖b‖ ^ 3) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 3).trans ?_
  have h : 0 ≤ 3 * (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) ^ 2 := by positivity
  nlinarith only [h]

private theorem pointwise_sphere_trace (F : X → V) (hF : ContDiff ℝ 1 F) (x : S) :
    ‖F (x : X)‖ ^ 3 ≤
      8 * (∫ r in collar, ‖F (r • (x : X))‖ ^ 3) +
      4 * (∫ r in collar, ‖fderiv ℝ F (r • (x : X)) (x : X)‖ ^ 3) := by
  let ξ := (x : X)
  let g (r : ℝ) := fderiv ℝ F (r • ξ) ξ
  let a (r : ℝ) := ‖g r‖
  let J := ∫ r in collar, a r ^ 3
  have hg : Continuous g :=
    ((hF.continuous_fderiv (by norm_num)).comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const
  have ha : Continuous a := hg.norm
  have hAlong (r : ℝ) : HasDerivAt (fun t : ℝ => F (t • ξ)) (g r) r :=
    ((hF.differentiable (by norm_num) (r • ξ)).hasFDerivAt).comp_hasDerivAt r
      (by simpa using (hasDerivAt_id r).smul_const ξ)
  have hStep (r : ℝ) (hr : r ∈ collar) :
      ‖F ξ - F (r • ξ)‖ ^ 3 ≤ J := by
    have hEq : (∫ t in r..1, g t) = F ξ - F (r • ξ) := by
      simpa only [one_smul] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hAlong t)
          (hg.intervalIntegrable r 1))
    have hIntegral : (∫ t in r..1, a t) ≤ ∫ t in collar, a t := by
      rw [intervalIntegral.integral_of_le hr.2.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_mono_set (continuous_collar_integrable ha)
        (Eventually.of_forall fun t => norm_nonneg (g t))
        (Eventually.of_forall fun t ht => ⟨hr.1.trans ht.1, ht.2⟩)
    have hDist : ‖F ξ - F (r • ξ)‖ ≤ ∫ t in collar, a t := by
      rw [← hEq]
      exact (intervalIntegral.norm_integral_le_integral_norm hr.2.le).trans hIntegral
    exact (pow_le_pow_left₀ (norm_nonneg _) hDist 3).trans
      (cubic_holder_collar a ha (fun t => norm_nonneg (g t)))
  have hFiber (r : ℝ) (hr : r ∈ collar) :
      ‖F ξ‖ ^ 3 ≤ 4 * ‖F (r • ξ)‖ ^ 3 + 4 * J := by
    have hRecombine : F (r • ξ) + (F ξ - F (r • ξ)) = F ξ := by abel
    have h := cubic_triangle (F (r • ξ)) (F ξ - F (r • ξ))
    rw [hRecombine] at h
    calc
      _ ≤ 4 * (‖F (r • ξ)‖ ^ 3 + ‖F ξ - F (r • ξ)‖ ^ 3) := h
      _ ≤ _ := by linarith only [hStep r hr]
  have hG : IntegrableOn (fun r : ℝ => ‖F (r • ξ)‖ ^ 3) collar :=
    continuous_collar_integrable ((hF.continuous.comp
      (continuous_id.smul continuous_const)).norm.pow 3)
  have hAvg :=
    setIntegral_mono_on (integrableOn_const (by simp)) ((hG.const_mul 4).add
      (integrableOn_const (by simp))) measurableSet_Ioo hFiber
  change (∫ r in collar, ‖F ξ‖ ^ 3) ≤ (∫ r in collar, 4 * ‖F (r • ξ)‖ ^ 3 + 4 * J) at hAvg
  rw [integral_add (hG.const_mul 4) (integrableOn_const (by simp)), integral_const_mul,
    setIntegral_const, setIntegral_const] at hAvg
  have hMass : (volume : Measure ℝ).real collar = 1 / 2 := by
    norm_num [Measure.real, collar, Real.volume_Ioo]
  rw [hMass, smul_eq_mul, smul_eq_mul] at hAvg
  change ‖F ξ‖ ^ 3 ≤ 8 * (∫ r in collar, ‖F (r • ξ)‖ ^ 3) + 4 * J
  linarith only [hAvg]

private theorem annulus_subset_ball : annulus ⊆ B := by
  intro y hy
  exact mem_ball_zero_iff.mpr hy.2

private theorem weighted_collar_polar (f : X → ℝ) (hf : Continuous f) :
    Integrable (fun x : S => ∫ r in collar, r ^ 3 * f (r • (x : X))) σ ∧
    (∫ x : S, (∫ r in collar, r ^ 3 * f (r • (x : X))) ∂σ) =
      ∫ y in annulus, f y := by
  let e := homeomorphUnitSphereProd X
  let ρ := Measure.volumeIoiPow 3
  let K (z : S × positiveRadius) := annulus.indicator f (e.symm z : X)
  have hAnn : MeasurableSet annulus :=
    measurableSet_Ioo.preimage continuous_norm.measurable
  have hBall : IntegrableOn f B :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : X) 1)).mono_set ball_subset_closedBall
  have hIndic : Integrable (annulus.indicator f) (volume : Measure X) :=
    (integrable_indicator_iff hAnn).mpr (hBall.mono_set annulus_subset_ball)
  have hComp : K ∘ e = annulus.indicator f ∘
      (Subtype.val : ↥(({0} : Set X)ᶜ) → X) := by
    funext y
    change annulus.indicator f (e.symm (e y) : X) = _
    rw [e.symm_apply_apply]
    rfl
  have hPreserve :
      MeasurePreserving e ((volume : Measure X).comap Subtype.val) (σ.prod ρ) := by
    have hDim : Module.finrank ℝ X = 4 := by simp [X, S4StereographicMetric.E4]
    have h := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure X)
    rw [hDim] at h
    exact h
  have hSub : Integrable (K ∘ e) ((volume : Measure X).comap Subtype.val) := by
    rw [hComp]
    apply (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : X)).compl).mp
    simpa only [IntegrableOn, restrict_compl_singleton] using hIndic
  have hK : Integrable K (σ.prod ρ) := (hPreserve.integrable_comp_emb e.measurableEmbedding).mp hSub
  have hInner (x : S) : (∫ r, K (x,r) ∂ρ) = ∫ r in collar, r ^ 3 * f (r • (x : X)) := by
    have hEval (r : positiveRadius) :
        K (x,r) = collar.indicator (fun t : ℝ => f (t • (x : X))) r.val := by
      have hNorm : ‖(r : ℝ) • (x : X)‖ = r.val := by
        rw [norm_smul, sphere_norm, Real.norm_eq_abs, abs_of_pos r.property, mul_one]
      change annulus.indicator f ((r : ℝ) • (x : X)) = _
      by_cases hr : r.val ∈ collar
      · have hx : (r : ℝ) • (x : X) ∈ annulus := by
          change ‖(r : ℝ) • (x : X)‖ ∈ collar
          rwa [hNorm]
        rw [indicator_of_mem hx, indicator_of_mem hr]
      · have hx : (r : ℝ) • (x : X) ∉ annulus := by
          change ‖(r : ℝ) • (x : X)‖ ∉ collar
          rwa [hNorm]
        rw [indicator_of_notMem hx, indicator_of_notMem hr]
    simp only [ρ, Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul]
    · calc
        _ = ∫ r : positiveRadius,
            collar.indicator (fun t : ℝ => t ^ 3 * f (t • (x : X))) r.val
              ∂((volume : Measure ℝ).comap Subtype.val) := by
          apply integral_congr_ae
          refine Eventually.of_forall fun r => ?_
          change ((r : ℝ) ^ 3).toNNReal • K (x,r) = _
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg r.property.le 3), hEval]
          change (r : ℝ) ^ 3 * collar.indicator (fun t : ℝ => f (t • (x : X))) r.val =
            collar.indicator (fun t : ℝ => t ^ 3 * f (t • (x : X))) r.val
          by_cases hr : r.val ∈ collar
          · simp only [indicator_of_mem hr]
          · simp only [indicator_of_notMem hr, mul_zero]
        _ = ∫ r in Ioi (0 : ℝ), collar.indicator (fun t : ℝ => t ^ 3 * f (t • (x : X))) r :=
          integral_subtype_comap measurableSet_Ioi _
        _ = _ := by
          rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr]
          intro r hr
          exact (by norm_num : (0 : ℝ) < 1 / 2).trans hr.1
    · exact (measurable_subtype_coe.pow_const _).real_toNNReal
  refine ⟨hK.integral_prod_left.congr (Eventually.of_forall hInner), ?_⟩
  calc
    _ = ∫ x : S, (∫ r, K (x,r) ∂ρ) ∂σ :=
      integral_congr_ae (Eventually.of_forall fun x => (hInner x).symm)
    _ = ∫ z, K z ∂(σ.prod ρ) := (integral_prod K hK).symm
    _ = ∫ y : ↥(({0} : Set X)ᶜ), (K ∘ e) y ∂((volume : Measure X).comap Subtype.val) :=
      (hPreserve.integral_comp e.measurableEmbedding K).symm
    _ = ∫ y in annulus, f y := by
      rw [hComp]
      change (∫ y : ↥(({0} : Set X)ᶜ), annulus.indicator f (y : X)
        ∂((volume : Measure X).comap Subtype.val)) = _
      rw [integral_subtype_comap (measurableSet_singleton (0 : X)).compl,
        restrict_compl_singleton, integral_indicator hAnn]


theorem the_same_unit_ball_p3_sphere_has_its_actual_value_trace :
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    let E4 := S4StereographicMetric.E4
    let S := ↥(Metric.sphere (0 : E4) 1)
    let σ : Measure S := (volume : Measure E4).toSphere
    let B := Metric.ball (0 : E4) 1
    let collar := Set.Ioo (1 / 2 : ℝ) 1
    letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    ∀ (F : E4 → V), ContDiff ℝ 1 F →
      (∀ x : S,
        ‖F (x : E4)‖ ^ 3 ≤
          8 * (∫ r in collar, ‖F (r • (x : E4))‖ ^ 3) +
          4 * (∫ r in collar, ‖fderiv ℝ F (r • (x : E4)) (x : E4)‖ ^ 3)) ∧
      ∃! f : Lp V 3 σ,
        (fun x : S => f x) =ᵐ[σ] (fun x : S => F (x : E4)) ∧
        (∫ x : S, ‖f x‖ ^ 3 ∂σ) ≤
          64 * (∫ y in B, (‖F y‖ ^ 3 + ‖fderiv ℝ F y‖ ^ 3)) := by
  intro V _ _ _ E4 sphereCarrier σ₀ B₀ collar₀
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro F hF
  refine ⟨pointwise_sphere_trace F hF, ?_⟩
  let f (x : S) := F (x : X)
  have hf : Continuous f := hF.continuous.comp continuous_subtype_val
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : X) 1)
  have hfLp : MemLp f 3 σ := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hfInt : Integrable (fun x : S => ‖f x‖ ^ 3) σ :=
    (hf.norm.pow 3).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let g (y : X) := ‖F y‖ ^ 3 + ‖fderiv ℝ F y‖ ^ 3
  have hg : Continuous g :=
    (hF.continuous.norm.pow 3).add ((hF.continuous_fderiv (by norm_num)).norm.pow 3)
  have hg0 (y : X) : 0 ≤ g y := by positivity
  obtain ⟨hPolarInt, hPolar⟩ := weighted_collar_polar g hg
  have hLocal (x : S) :
      ‖f x‖ ^ 3 ≤ 64 * (∫ r in collar, r ^ 3 * g (r • (x : X))) := by
    let ξ := (x : X)
    let value (r : ℝ) := ‖F (r • ξ)‖ ^ 3
    let derivative (r : ℝ) := ‖fderiv ℝ F (r • ξ) ξ‖ ^ 3
    let base (r : ℝ) := g (r • ξ)
    let radial (r : ℝ) := r ^ 3 * base r
    have hR : Continuous (fun r : ℝ => r • ξ) := continuous_id.smul continuous_const
    have hv : IntegrableOn value collar :=
      continuous_collar_integrable ((hF.continuous.comp hR).norm.pow 3)
    have hd : IntegrableOn derivative collar := continuous_collar_integrable
      ((((hF.continuous_fderiv (by norm_num)).comp hR).clm_apply continuous_const).norm.pow 3)
    have hRad : IntegrableOn radial collar :=
      continuous_collar_integrable ((continuous_id.pow 3).mul (hg.comp hR))
    have hOrder (r : ℝ) (hr : r ∈ collar) : 8 * value r + 4 * derivative r ≤ 64 * radial r := by
      have hDeriv : ‖fderiv ℝ F (r • ξ) ξ‖ ≤ ‖fderiv ℝ F (r • ξ)‖ := by
        have hξ : ‖ξ‖ = 1 := sphere_norm x
        have h := (fderiv ℝ F (r • ξ)).le_opNorm ξ
        rw [hξ, mul_one] at h
        exact h
      have hCube := pow_le_pow_left₀ (norm_nonneg _) hDeriv 3
      have hEight : (1 / 8 : ℝ) ≤ r ^ 3 := by
        calc
          (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
          _ ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.1.le 3
      have hb : 0 ≤ base r := hg0 (r • ξ)
      have hWeighted := mul_le_mul_of_nonneg_right hEight hb
      have hp : 0 ≤ ‖fderiv ℝ F (r • ξ)‖ ^ 3 := by positivity
      dsimp [value, derivative, radial, base, g] at *
      linarith only [hCube, hWeighted, hp]
    have hCompare :=
      setIntegral_mono_on ((hv.const_mul 8).add (hd.const_mul 4))
        (hRad.const_mul 64) measurableSet_Ioo hOrder
    change (∫ r in collar, 8 * value r + 4 * derivative r) ≤
      ∫ r in collar, 64 * radial r at hCompare
    rw [integral_add (hv.const_mul 8) (hd.const_mul 4), integral_const_mul,
      integral_const_mul, integral_const_mul] at hCompare
    exact (pointwise_sphere_trace F hF x).trans hCompare
  have hIntegral :
      (∫ x : S, ‖f x‖ ^ 3 ∂σ) ≤ 64 * (∫ y in B, g y) := by
    have hBound := integral_mono hfInt (hPolarInt.const_mul 64) hLocal
    rw [integral_const_mul, hPolar] at hBound
    have hBall : IntegrableOn g B :=
      (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : X) 1)).mono_set ball_subset_closedBall
    exact hBound.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hBall (Eventually.of_forall hg0)
        (Eventually.of_forall annulus_subset_ball)) (by norm_num))
  let traceValue := hfLp.toLp f
  refine ⟨traceValue, ⟨hfLp.coeFn_toLp, ?_⟩, ?_⟩
  · have hEq : (fun x : S => ‖traceValue x‖ ^ 3) =ᵐ[σ] fun x : S => ‖f x‖ ^ 3 :=
      hfLp.coeFn_toLp.mono (fun x hx => congrArg (fun y : V => ‖y‖ ^ 3) hx)
    exact (integral_congr_ae hEq).le.trans hIntegral
  · intro other hOther
    apply Lp.ext
    exact hOther.1.trans hfLp.coeFn_toLp.symm

#print axioms the_same_unit_ball_p3_sphere_has_its_actual_value_trace

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3SphereHasItsActualValueTrace
