import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators InnerProductSpace Interval ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualOutwardFluxAndTraceBound

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B947:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B215_AND_PINNED_POLAR_MEASURE"

private abbrev X := S4StereographicMetric.E4
private abbrev B := Metric.ball (0 : X) 1
private abbrev K := Metric.closedBall (0 : X) 1
private abbrev S := ↥(Metric.sphere (0 : X) 1)
private abbrev P := Ioi (0 : ℝ)
private abbrev σ : Measure S := (volume : Measure X).toSphere
private abbrev τ : Measure P := Measure.volumeIoiPow 3
private abbrev basis := S4StereographicMetric.basis

private def divergence (W : X → X) (x : X) : ℝ :=
  ∑ i : Fin 4, inner ℝ (fderiv ℝ W x (basis i)) (basis i)

private def flux (W : X → X) (θ : S) : ℝ := inner ℝ (W (θ : X)) (θ : X)

private def jet (f : X → ℝ) (x : X) : ℝ :=
  f x ^ 2 + ∑ i : Fin 4, (fderiv ℝ f x (basis i)) ^ 2

private theorem unit_norm (θ : S) : ‖(θ : X)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp θ.property

private theorem ray_mem {r : ℝ} (hr : r ∈ Icc 0 1) (θ : S) : r • (θ : X) ∈ K := by
  simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1, unit_norm θ] using hr.2

private theorem normal_measure :
    0 < (σ univ).toReal ∧ σ univ < ⊤ ∧ σ univ = 4 * ((volume : Measure X).restrict B) univ := by
  have hvol : σ univ = 4 * (volume : Measure X) B := by
    simp [X, S4StereographicMetric.E4]
  have hs : σ univ ≠ 0 := fun hz =>
    (volume : Measure X).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp hz)
  refine ⟨ENNReal.toReal_pos hs (measure_ne_top σ _), measure_lt_top σ _, ?_⟩
  rwa [Measure.restrict_apply_univ]

private theorem continuous_integrable_ball {f : X → ℝ} (hf : ContinuousOn f K) :
    IntegrableOn f B (volume : Measure X) :=
  (hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall

private theorem sphere_mem_K (θ : S) : (θ : X) ∈ K := by
  simpa only [one_smul] using ray_mem (r := 1) (by norm_num) θ

private theorem restrict_sphere_continuous {Y : Type*} [TopologicalSpace Y]
    {f : X → Y} (hf : ContinuousOn f K) : Continuous (fun θ : S => f (θ : X)) :=
  continuousOn_univ.mp <|
    hf.comp continuous_subtype_val.continuousOn (fun θ _ => sphere_mem_K θ)

private def polarCut (f : X → ℝ) (z : S × P) : ℝ :=
  if (z.2 : ℝ) < 1 then f ((z.2 : ℝ) • (z.1 : X)) else 0

private theorem polar_pull (f : X → ℝ) :
    IntegrableOn f B (volume : Measure X) →
    Integrable (polarCut f) (σ.prod τ) ∧
      (∫ x in B, f x) = ∫ z, polarCut f z ∂(σ.prod τ) := by
  intro hf
  let D : Set X := ({(0 : X)} : Set X)ᶜ
  let e := homeomorphUnitSphereProd X
  have hD : MeasurableSet D := (measurableSet_singleton _).compl
  have hNull : (volume : Measure X).restrict D = volume := restrict_compl_singleton (0 : X)
  have hMP : MeasurePreserving e ((volume : Measure X).comap (Subtype.val : D → X)) (σ.prod τ) := by
    simpa [X, S4StereographicMetric.E4] using
      (volume : Measure X).measurePreserving_homeomorphUnitSphereProd
  have hEmb : MeasurableEmbedding e := e.measurableEmbedding
  have hCut : polarCut f ∘ e = (B.indicator f) ∘ (Subtype.val : D → X) := by
    funext x
    let z := e x
    have hx : (x : X) = (z.2 : ℝ) • (z.1 : X) := by
      rw [← show e.symm z = x from e.symm_apply_apply x]
      exact homeomorphUnitSphereProd_symm_apply_coe _ _
    change (if (z.2 : ℝ) < 1 then f ((z.2 : ℝ) • (z.1 : X)) else 0) = B.indicator f (x : X)
    rw [← hx]
    have hr : (z.2 : ℝ) = ‖(x : X)‖ := homeomorphUnitSphereProd_apply_snd_coe _ _
    by_cases h : (z.2 : ℝ) < 1
    · have hB : (x : X) ∈ B := by simpa [hr, dist_eq_norm] using h
      simp [h, Set.indicator_of_mem hB]
    · have hB : (x : X) ∉ B := by simpa [hr, dist_eq_norm] using h
      simp [h, Set.indicator_of_notMem hB]
  refine ⟨(hMP.integrable_comp_emb hEmb).mp ?_, ?_⟩
  · rw [hCut, ← integrableOn_iff_comap_subtypeVal hD, IntegrableOn, hNull]
    exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hf
  · calc
      (∫ x in B, f x) = ∫ x, B.indicator f x := (integral_indicator Metric.isOpen_ball.measurableSet).symm
      _ = ∫ x : D, (B.indicator f) (x : X) ∂(volume : Measure X).comap (Subtype.val : D → X) := by
        rw [integral_subtype_comap hD, hNull]
      _ = ∫ x : D, polarCut f (e x) ∂(volume : Measure X).comap (Subtype.val : D → X) :=
        integral_congr_ae (Eventually.of_forall (fun x => (congrFun hCut x).symm))
      _ = _ := hMP.integral_comp hEmb _

private theorem radial_interval (f : ℝ → ℝ) :
    (∫ r : P, (if (r : ℝ) < 1 then f r else 0) ∂τ) = ∫ r in 0..1, r ^ 3 * f r := by
  unfold τ Measure.volumeIoiPow
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_subtype_coe.pow_const 3).ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he (r : P) : (ENNReal.ofReal ((r : ℝ)^3)).toReal •
      (if (r : ℝ) < 1 then f r else 0) =
      (Iio (1 : ℝ)).indicator (fun t => t ^ 3 * f t) r := by
    rw [ENNReal.toReal_ofReal (pow_nonneg r.property.le _), smul_eq_mul]
    by_cases hr : (r : ℝ) < 1
    · simp [hr]
    · simp [hr]
  simp_rw [he]
  rw [integral_subtype_comap measurableSet_Ioi]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine Eventually.of_forall (fun r => ?_)
  by_cases h0 : 0 < r <;> by_cases h1 : r < 1 <;> simp [h0, h1, mem_Ioo]

private theorem polar_sphere_first {f : X → ℝ} (hf : IntegrableOn f B (volume : Measure X)) :
    Integrable (fun θ : S => ∫ r in 0..1, r ^ 3 * f (r • (θ : X))) σ ∧
    (∫ x in B, f x) = ∫ θ : S, (∫ r in 0..1, r ^ 3 * f (r • (θ : X))) ∂σ := by
  obtain ⟨hInt, hEq⟩ := polar_pull f hf
  have hRad (θ : S) :
      (∫ r : P, polarCut f (θ,r) ∂τ) = ∫ r in 0..1, r ^ 3 * f (r • (θ : X)) :=
    radial_interval (fun r : ℝ => f (r • (θ : X)))
  refine ⟨?_, hEq.trans ((integral_prod _ hInt).trans ?_)⟩
  · simpa only [hRad] using hInt.integral_prod_left
  · simp only [hRad]

private theorem polar_radius_first {f : X → ℝ} (hf : IntegrableOn f B (volume : Measure X)) :
    (∫ x in B, f x) = ∫ r in 0..1, r ^ 3 * (∫ θ : S, f (r • (θ : X)) ∂σ) := by
  obtain ⟨hInt, hEq⟩ := polar_pull f hf
  calc
    _ = ∫ r : P, (∫ θ : S, polarCut f (θ,r) ∂σ) ∂τ := hEq.trans (integral_prod_symm _ hInt)
    _ = ∫ r : P, (if (r : ℝ) < 1 then (∫ θ : S, f ((r : ℝ) • (θ : X)) ∂σ) else 0) ∂τ := by
      apply integral_congr_ae
      refine Eventually.of_forall (fun r => ?_)
      by_cases hr : (r : ℝ) < 1 <;> simp [polarCut, hr]
    _ = _ := radial_interval (fun r : ℝ => ∫ θ : S, f (r • (θ : X)) ∂σ)

private theorem diff_at_ball {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContDiffOn ℝ 1 f U)
    {x : X} (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero

private theorem derivative_continuous_on {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (fderiv ℝ f) U :=
  hf.continuousOn_fderiv_of_isOpen hU (by norm_num)

private theorem eval_continuous_on {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContDiffOn ℝ 1 f U) (v : X) :
    ContinuousOn (fun x => fderiv ℝ f x v) U :=
  (ContinuousLinearMap.apply ℝ Y v).continuous.comp_continuousOn (derivative_continuous_on hU hf)

private theorem directional_bound (L : X →L[ℝ] ℝ) (v : X) (hv : ‖v‖ = 1) :
    (L v) ^ 2 ≤ ∑ i : Fin 4, (L (basis i)) ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hExpand : L v = ∑ i : Fin 4, v i * L (basis i) := by
    calc
      L v = L (∑ i : Fin 4, b.repr v i • b i) := congrArg L (b.sum_repr v).symm
      _ = _ := by
        simp only [map_sum, map_smul, smul_eq_mul, b, EuclideanSpace.basisFun_repr,
          EuclideanSpace.basisFun_apply, basis, S4StereographicMetric.basis]
  have hN : (∑ i : Fin 4, (v i)^2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hv, one_pow]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 4 => v i)
    (fun i : Fin 4 => L (basis i))
  rwa [← hExpand, hN, one_mul] at hCS

private theorem jet_nonnegative (f : X → ℝ) (x : X) : 0 ≤ jet f x :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

private theorem jet_continuous {U : Set X} (hU : IsOpen U) {f : X → ℝ}
    (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (jet f) U :=
  (hf.continuousOn.pow 2).add
    (continuousOn_finsetSum _ (fun i _ => (eval_continuous_on hU hf (basis i)).pow 2))

private theorem ray_derivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} (v : X) (r : ℝ) (hf : DifferentiableAt ℝ f (r • v)) :
    HasDerivAt (fun r : ℝ => f (r • v)) (fderiv ℝ f (r • v) v) r := by
  have hr : HasDerivAt (fun t : ℝ => t • v) v r := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id r).smul_const v
  exact hf.hasFDerivAt.comp_hasDerivAt r hr

private theorem continuous_ray {U : Set X} (hKU : K ⊆ U) {f : X → ℝ} (hf : ContinuousOn f U)
    (θ : S) : ContinuousOn (fun r : ℝ => f (r • (θ : X))) (Icc 0 1) :=
  hf.comp (continuous_id.smul continuous_const).continuousOn (fun _ hr => hKU (ray_mem hr θ))

private theorem restrict_interval_integrable {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable g volume a b :=
  (hg.mono (show uIcc a b ⊆ Icc 0 1 from by
    rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable

private theorem trace_ray {U : Set X} (hU : IsOpen U) (hKU : K ⊆ U) {f : X → ℝ}
    (hf : ContDiffOn ℝ 1 f U) (θ : S) :
    f (θ : X)^2 ≤ 32 * (∫ r in 0..1, r ^ 3 * jet f (r • (θ : X))) := by
  let F : ℝ → ℝ := fun r => f (r • (θ : X)) ^ 2
  let J : ℝ → ℝ := fun r => jet f (r • (θ : X))
  let D : ℝ → ℝ := fun r => 2 * f (r • (θ : X)) * fderiv ℝ f (r • (θ : X)) (θ : X)
  have hF : ContinuousOn F (Icc 0 1) := (continuous_ray hKU hf.continuousOn θ).pow _
  have hJ : ContinuousOn J (Icc 0 1) := continuous_ray hKU (jet_continuous hU hf) θ
  have hD : ContinuousOn D (Icc 0 1) := (continuousOn_const.mul
    (continuous_ray hKU hf.continuousOn θ)).mul
      (continuous_ray hKU (eval_continuous_on hU hf (θ : X)) θ)
  have hFJ (r : ℝ) : F r ≤ J r := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hJpos (r : ℝ) : 0 ≤ J r := jet_nonnegative f _
  have hDJ (r : ℝ) : D r ≤ J r := by
    have hs := directional_bound (fderiv ℝ f (r • (θ : X))) (θ : X) (unit_norm θ)
    dsimp [D, J, jet]
    nlinarith [sq_nonneg (f (r • (θ : X)) - fderiv ℝ f (r • (θ : X)) (θ : X))]
  let a : ℝ := 1/2
  have ha : 0 ≤ a := by norm_num [a]
  have ha1 : a ≤ 1 := by norm_num [a]
  have hI (r : ℝ) (hr : r ∈ Icc a 1) : F 1 ≤ F r + ∫ t in a..1, J t := by
    have h0r := ha.trans hr.1
    have hFTC : (∫ t in r..1, D t) = F 1 - F r := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2
        (hF.mono (Icc_subset_Icc h0r le_rfl)) _ (restrict_interval_integrable hD h0r hr.2 le_rfl)
      intro s hs
      have hd := ray_derivative (θ : X) s
        (diff_at_ball hU hf (hKU (ray_mem ⟨h0r.trans hs.1.le, hs.2.le⟩ θ)))
      simpa [D, F] using hd.fun_pow 2
    have hMono := intervalIntegral.integral_mono_on hr.2
      (restrict_interval_integrable hD h0r hr.2 le_rfl)
      (restrict_interval_integrable hJ h0r hr.2 le_rfl) (fun s _ => hDJ s)
    have hSub : (∫ t in r..1, J t) ≤ ∫ t in a..1, J t := by
      rw [intervalIntegral.integral_of_le hr.2, intervalIntegral.integral_of_le ha1]
      exact setIntegral_mono_set (restrict_interval_integrable hJ ha ha1 le_rfl).1
        (Eventually.of_forall hJpos) (Eventually.of_forall (Ioc_subset_Ioc_left hr.1))
    linarith
  have hAvg := intervalIntegral.integral_mono_on ha1
    (intervalIntegrable_const (c := F 1))
    ((restrict_interval_integrable hF ha ha1 le_rfl).add intervalIntegrable_const) hI
  rw [intervalIntegral.integral_add (restrict_interval_integrable hF ha ha1 le_rfl)
    intervalIntegrable_const, intervalIntegral.integral_const, intervalIntegral.integral_const] at hAvg
  simp only [smul_eq_mul] at hAvg
  have hFint := intervalIntegral.integral_mono_on ha1
    (restrict_interval_integrable hF ha ha1 le_rfl)
    (restrict_interval_integrable hJ ha ha1 le_rfl) (fun r _ => hFJ r)
  have hA : F 1 ≤ 3 * (∫ r in a..1, J r) := by
    dsimp [a] at hAvg hFint ⊢
    linarith
  let Jw : ℝ → ℝ := fun r => r ^ 3 * J r
  have hJw : ContinuousOn Jw (Icc 0 1) := (continuous_id.pow 3).continuousOn.mul hJ
  have hWeight := intervalIntegral.integral_mono_on ha1
    (restrict_interval_integrable hJ ha ha1 le_rfl)
    ((restrict_interval_integrable hJw ha ha1 le_rfl).const_mul (8 : ℝ)) (fun r hr => by
      have hr2 : 1 / 8 ≤ r ^ 3 := by
        have ht := pow_le_pow_left₀ (show 0 ≤ (1:ℝ)/2 by norm_num) hr.1 3
        norm_num at ht
        exact ht
      calc J r = (1 : ℝ) * J r := (one_mul _).symm
           _ ≤ 8 * Jw r := by dsimp [Jw]; rw [← mul_assoc]
                              exact mul_le_mul_of_nonneg_right (by linarith) (hJpos r))
  rw [intervalIntegral.integral_const_mul] at hWeight
  have hJwpos (r : ℝ) (hr : r ∈ Icc 0 1) : 0 ≤ Jw r := mul_nonneg (pow_nonneg hr.1 _) (hJpos r)
  have hEnlarge : (∫ r in a..1, Jw r) ≤ ∫ r in 0..1, Jw r := by
    rw [intervalIntegral.integral_of_le ha1, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_mono_set (restrict_interval_integrable hJw le_rfl zero_le_one le_rfl).1 ?_
      (Eventually.of_forall (Ioc_subset_Ioc_left ha))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hJwpos r ⟨hr.1.le, hr.2⟩
  have hNonneg : (0 : ℝ) ≤ ∫ r in 0..1, Jw r :=
    intervalIntegral.integral_nonneg zero_le_one hJwpos
  have hFinal : F 1 ≤ 32 * (∫ r in 0..1, Jw r) := by linarith
  simpa [F, Jw, J] using hFinal

private theorem trace_bound {U : Set X} (hU : IsOpen U) (hKU : K ⊆ U)
    (f : X → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    IntegrableOn (jet f) B volume ∧ Integrable (fun θ : S => f (θ : X)^2) σ ∧
      (∫ θ : S, f (θ : X)^2 ∂σ) ≤ 32 * ∫ x in B, jet f x := by
  have hInt := continuous_integrable_ball ((jet_continuous hU hf).mono hKU)
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : X) 1)
  have hfInt : Integrable (fun θ : S => f (θ : X)^2) σ :=
    ((restrict_sphere_continuous (hf.continuousOn.mono hKU)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨hSInt, hPolar⟩ := polar_sphere_first hInt
  refine ⟨hInt, hfInt, ?_⟩
  calc
    (∫ θ : S, f (θ : X)^2 ∂σ) ≤
        ∫ θ : S, 32 * (∫ r in 0..1, r ^ 3 * jet f (r • (θ : X))) ∂σ :=
      integral_mono hfInt (hSInt.const_mul _) (trace_ray hU hKU hf)
    _ = _ := by rw [integral_const_mul, ← hPolar]

private def transition (a b s : ℝ) : ℝ := Real.smoothTransition ((b ^ 2 - s) / (b ^ 2 - a ^ 2))
private def radialCut (a b r : ℝ) : ℝ := transition a b (r ^ 2)
private def cutoff (a b : ℝ) (x : X) : ℝ := transition a b (‖x‖ ^ 2)
private def kernel (a b r : ℝ) : ℝ := -deriv (radialCut a b) r

private theorem transition_smooth (a b : ℝ) : ContDiff ℝ ∞ (transition a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

private theorem cutoff_smooth (a b : ℝ) : ContDiff ℝ ∞ (cutoff a b) :=
  (transition_smooth a b).comp (contDiff_id.norm_sq ℝ)

private theorem radial_smooth (a b : ℝ) : ContDiff ℝ ∞ (radialCut a b) :=
  (transition_smooth a b).comp (contDiff_id.pow 2)

private theorem sq_gap {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < b ^ 2 - a ^ 2 := by
  have h := pow_lt_pow_left₀ hab ha.le (by decide : 2 ≠ 0)
  linarith

private theorem transition_one {a b s : ℝ} (ha : 0 < a) (hab : a < b) (hs : s ≤ a ^ 2) :
    transition a b s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (sq_gap ha hab)).mpr
  linarith

private theorem transition_zero {a b s : ℝ} (ha : 0 < a) (hab : a < b) (hs : b ^ 2 ≤ s) :
    transition a b s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sq_gap ha hab).le)

private theorem cutoff_support {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    tsupport (cutoff a b) ⊆ Metric.closedBall (0 : X) b := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hxb
  have hb : b < ‖x‖ := lt_of_not_ge (fun h => hxb (by simpa [dist_eq_norm] using h))
  exact hx (transition_zero ha hab (pow_le_pow_left₀ (ha.trans hab).le hb.le _))

private theorem radial_deriv (a b r : ℝ) :
    deriv (radialCut a b) r = deriv (transition a b) (r^2) * (2*r) := by
  have ht : HasDerivAt (transition a b) (deriv (transition a b) (r^2)) (r^2) :=
    ((transition_smooth a b).differentiable (by simp) (r^2)).hasDerivAt
  have hr : HasDerivAt (fun r : ℝ => r^2) (2*r) r := by
    simpa using (hasDerivAt_pow 2 r)
  exact (ht.comp_of_eq r hr rfl).deriv

private theorem kernel_continuous (a b : ℝ) : Continuous (kernel a b) :=
  ((radial_smooth a b).continuous_deriv (by simp)).neg

private theorem kernel_nonnegative {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr : 0 ≤ r) :
    0 ≤ kernel a b r := by
  have hAnti : Antitone (transition a b) := by
    intro s t hst
    apply Real.smoothTransition.monotone
    apply div_le_div_of_nonneg_right _ (sq_gap ha hab).le
    linarith
  unfold kernel
  rw [radial_deriv]
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hAnti.deriv_nonpos) (by positivity))

private theorem kernel_zero_below {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr : 0 ≤ r) (hlt : r < a) :
    kernel a b r = 0 := by
  have ht : transition a b =ᶠ[𝓝 (r^2)] (fun _ => (1 : ℝ)) := by
    filter_upwards [Iio_mem_nhds (pow_lt_pow_left₀ hlt hr (by decide : 2 ≠ 0))] with s hs
    exact transition_one ha hab hs.le
  simp [kernel, radial_deriv, ht.deriv_eq]

private theorem kernel_mass {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (∫ r in 0..1, kernel a b r) = 1 := by
  have hc := radial_smooth a b
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (fun r _ => (hc.differentiable (by simp) r).hasDerivAt)
    ((hc.continuous_deriv (by simp)).intervalIntegrable 0 1)
  have h0 : radialCut a b 0 = 1 := by
    unfold radialCut
    apply transition_one ha hab
    simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg a
  have h1 : radialCut a b 1 = 0 := transition_zero ha hab (by
    simpa only [one_pow] using pow_le_pow_left₀ (ha.trans hab).le hb.le 2)
  unfold kernel
  rw [intervalIntegral.integral_neg, hFTC, h0, h1]
  norm_num

private theorem small_times (n : ℕ) : 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

private def width (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
private def inside (n : ℕ) : ℝ := 1 - width n
private def outside (n : ℕ) : ℝ := 1 - width n / 2

private theorem widths_decay : Tendsto width atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0)
  simpa [Function.comp_def, Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using h

private theorem radii_order (n : ℕ) : 0 < inside n ∧ inside n < outside n ∧ outside n < 1 := by
  obtain ⟨ha, hb⟩ := small_times n
  change 0 < width n at ha
  change width n < 1 at hb
  unfold inside outside
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem kernel_average {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1)) :
    Tendsto (fun n => ∫ r in 0..1, kernel (inside n) (outside n) r * F r) atTop (𝓝 (F 1)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hNear⟩ :=
    (Metric.continuousWithinAt_iff.mp (hF 1 (by norm_num))) (ε / 2) (half_pos hε)
  filter_upwards [widths_decay.eventually (Iio_mem_nhds hδ)] with n hn
  obtain ⟨ha, hab, hb⟩ := radii_order n
  let k := kernel (inside n) (outside n)
  have hkI : IntervalIntegrable k volume 0 1 :=
    (kernel_continuous (inside n) (outside n)).intervalIntegrable 0 1
  have hInt := restrict_interval_integrable ((kernel_continuous (inside n) (outside n)).continuousOn.mul hF)
    le_rfl zero_le_one le_rfl
  have hSandwich (r : ℝ) (hr : r ∈ Icc 0 1) :
      (F 1 - ε/2) * k r ≤ k r * F r ∧ k r * F r ≤ (F 1 + ε/2) * k r := by
    by_cases hlt : r < inside n
    · have hzero : k r = 0 := kernel_zero_below ha hab hr.1 hlt
      simp [hzero]
    · have hd : dist r 1 < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
        have hl : inside n ≤ r := le_of_not_gt hlt
        change 1 - width n ≤ r at hl
        linarith
      have hclose := hNear hr hd
      rw [Real.dist_eq, abs_lt] at hclose
      have h0 : 0 ≤ k r := kernel_nonnegative ha hab hr.1
      constructor
      · rw [mul_comm (k r) (F r)]
        exact mul_le_mul_of_nonneg_right (by linarith) h0
      · rw [mul_comm (k r) (F r)]
        exact mul_le_mul_of_nonneg_right (by linarith) h0
  have hLow := intervalIntegral.integral_mono_on zero_le_one (hkI.const_mul _) hInt
    (fun r hr => (hSandwich r hr).1)
  have hHigh := intervalIntegral.integral_mono_on zero_le_one hInt (hkI.const_mul _)
    (fun r hr => (hSandwich r hr).2)
  have hMass : (∫ r in 0..1, k r) = 1 := kernel_mass ha hab hb
  rw [intervalIntegral.integral_const_mul, hMass, mul_one] at hLow hHigh
  change F 1 - ε/2 ≤ (∫ r in 0..1, k r * F r) at hLow
  change (∫ r in 0..1, k r * F r) ≤ F 1 + ε/2 at hHigh
  change dist (∫ r in 0..1, k r * F r) (F 1) < ε
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private theorem div_continuous {U : Set X} (hU : IsOpen U) {W : X → X}
    (hW : ContDiffOn ℝ 1 W U) : ContinuousOn (divergence W) U := by
  unfold divergence
  exact continuousOn_finsetSum _ fun i _ =>
    (eval_continuous_on hU hW (basis i)).inner continuousOn_const

private def correction (χ : X → ℝ) (W : X → X) (x : X) : ℝ :=
  -(∑ i : Fin 4, fderiv ℝ χ x (basis i) * inner ℝ (W x) (basis i))

private theorem correction_continuous {U : Set X} (hU : IsOpen U) {χ : X → ℝ} {W : X → X}
    (hχ : ContDiff ℝ ∞ χ) (hW : ContDiffOn ℝ 1 W U) :
    ContinuousOn (correction χ W) U := by
  unfold correction
  apply (continuousOn_finsetSum _ (fun i _ => ?_)).neg
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  exact (eval_continuous_on hU hχ1.contDiffOn (basis i)).mul
    (hW.continuousOn.inner continuousOn_const)

private theorem div_product {χ : X → ℝ} {W : X → X} {x : X}
    (hχ : DifferentiableAt ℝ χ x) (hW : DifferentiableAt ℝ W x) :
    divergence (fun y => χ y • W y) x = χ x * divergence W x - correction χ W x := by
  have hD := (hχ.hasFDerivAt.smul hW.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => χ y • W y) x = _ at hD
  unfold divergence correction
  rw [hD, Finset.mul_sum, sub_neg_eq_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [inner_add_left, inner_smul_left, ContinuousLinearMap.smulRight_apply]

private theorem inner_basis_sum (u v : X) :
    ∑ i : Fin 4, inner ℝ u (basis i) * inner ℝ v (basis i) = inner ℝ u v := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  calc
    _ = ∑ i : Fin 4, inner ℝ u (inner ℝ (b i) v • b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_smul_right, show b i = basis i from EuclideanSpace.basisFun_apply (Fin 4) ℝ i, real_inner_comm (basis i) v, mul_comm]
    _ = inner ℝ u (∑ i : Fin 4, inner ℝ (b i) v • b i) := (inner_sum _ _ _).symm
    _ = _ := by rw [b.sum_repr']

private theorem correction_ray (W : X → X) (a b : ℝ) (θ : S) {r : ℝ} (hr : 0 ≤ r) :
    correction (cutoff a b) W (r • (θ : X)) =
      kernel a b r * inner ℝ (W (r • (θ : X))) (θ : X) := by
  let x : X := r • (θ : X)
  have hNorm : ‖x‖ = r := by
    simp [x, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, unit_norm θ]
  have hD : fderiv ℝ (cutoff a b) x =
      deriv (transition a b) (‖x‖^2) • (2 • innerSL ℝ x) :=
    (((transition_smooth a b).differentiable (by simp) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).fderiv
  have he (i : Fin 4) : fderiv ℝ (cutoff a b) x (basis i) =
      deriv (radialCut a b) r * inner ℝ (θ : X) (basis i) := by
    rw [hD, hNorm, radial_deriv]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, x, inner_smul_left, RCLike.conj_to_real]
    ring
  change correction (cutoff a b) W x = kernel a b r * inner ℝ (W x) (θ : X)
  unfold correction kernel
  have hSum :
      (∑ i : Fin 4, fderiv ℝ (cutoff a b) x (basis i) * inner ℝ (W x) (basis i)) =
        deriv (radialCut a b) r *
          (∑ i : Fin 4, inner ℝ (W x) (basis i) * inner ℝ (θ : X) (basis i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [he]
    ring
  rw [hSum, inner_basis_sum, neg_mul]

private def radialFlux (W : X → X) (r : ℝ) : ℝ :=
  r ^ 3 * ∫ θ : S, inner ℝ (W (r • (θ : X))) (θ : X) ∂σ

private theorem radial_flux_continuous {W : X → X} (hW : ContinuousOn W K) :
    ContinuousOn (radialFlux W) (Icc 0 1) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn hW
  have hSphere (r : ℝ) (hr : r ∈ Icc 0 1) :
      Continuous (fun θ : S => inner ℝ (W (r • (θ : X))) (θ : X)) := by
    apply Continuous.inner _ continuous_subtype_val
    exact continuousOn_univ.mp (hW.comp
      (continuous_subtype_val.const_smul r).continuousOn (fun θ _ => ray_mem hr θ))
  apply (continuous_id.pow 3).continuousOn.mul
  refine continuousOn_of_dominated
    (fun r hr => (hSphere r hr).aestronglyMeasurable)
    (fun r hr => Eventually.of_forall (fun (θ : S) => ?_))
    (integrable_const M) (Eventually.of_forall (fun (θ : S) => ?_))
  · calc
      ‖inner ℝ (W (r • (θ : X))) (θ : X)‖ ≤ ‖W (r • (θ : X))‖ * ‖(θ : X)‖ := norm_inner_le_norm _ _
      _ ≤ M := by simpa [unit_norm θ] using hM _ (ray_mem hr θ)
  · have hc := hW.comp (continuous_id.smul continuous_const).continuousOn
        (fun _ hr => ray_mem hr θ)
    exact hc.inner continuousOn_const

private theorem cutoff_balance {U : Set X} (hU : IsOpen U) (hKU : K ⊆ U) {W : X → X}
    (hW : ContDiffOn ℝ 1 W U) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (∫ x in B, cutoff a b x * divergence W x) =
      ∫ r in 0..1, kernel a b r * radialFlux W r := by
  let χ := cutoff a b
  let Y : X → X := fun x => χ x • W x
  have hχ : ContDiff ℝ ∞ χ := cutoff_smooth a b
  have hχB : tsupport χ ⊆ B := (cutoff_support ha hab).trans (Metric.closedBall_subset_ball hb)
  have hYB : tsupport Y ⊆ B := (tsupport_smul_subset_left χ W).trans hχB
  have hYC : HasCompactSupport Y :=
    (isCompact_closedBall (0 : X) 1).of_isClosed_subset (isClosed_tsupport _) (hYB.trans Metric.ball_subset_closedBall)
  have hY : ContDiff ℝ 1 Y := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (hχ.contDiffAt.of_le (by simp)).smul ((hW x hx).contDiffAt (hU.mem_nhds hx))
    · have hout : x ∈ (tsupport Y)ᶜ := fun hx' => hx (hKU (Metric.ball_subset_closedBall (hYB hx')))
      apply (contDiffAt_const (c := (0 : X))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds hout] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
  have hZ := S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport Y hY hYC
  have hOut (x : X) (hx : x ∉ B) : divergence Y x = 0 := by
    have hout : x ∉ tsupport Y := fun h => hx (hYB h)
    simp [divergence, fderiv_of_notMem_tsupport ℝ hout]
  have hRaw : (∫ x in B, divergence Y x) = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hOut).trans hZ
  have hCd := continuous_integrable_ball
    (hχ.continuous.continuousOn.mul ((div_continuous hU hW).mono hKU))
  have hCor := continuous_integrable_ball ((correction_continuous hU hχ hW).mono hKU)
  have hPoint : EqOn (divergence Y) (fun x => χ x * divergence W x - correction χ W x) B :=
    fun _ hx => div_product (hχ.differentiable (by simp) _)
      (diff_at_ball hU hW (hKU (Metric.ball_subset_closedBall hx)))
  have hEq : (∫ x in B, χ x * divergence W x) = ∫ x in B, correction χ W x := by
    have hSub :
        (∫ x in B, χ x * divergence W x - correction χ W x) =
          (∫ x in B, χ x * divergence W x) - ∫ x in B, correction χ W x := integral_sub hCd hCor
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hPoint, hSub] at hRaw
    linarith
  rw [hEq, polar_radius_first hCor]
  refine intervalIntegral.integral_congr ?_
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  have hInner : (∫ θ : S, correction χ W (r • (θ : X)) ∂σ) =
      kernel a b r * ∫ θ : S, inner ℝ (W (r • (θ : X))) (θ : X) ∂σ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (fun θ => correction_ray W a b θ hr.1))
  change r^3 * (∫ θ : S, correction χ W (r • (θ : X)) ∂σ) = kernel a b r * radialFlux W r
  rw [hInner, radialFlux]
  ring

private theorem cutoff_div_limit {W : X → X} (hInt : IntegrableOn (divergence W) B volume) :
    Tendsto (fun n => ∫ x in B, cutoff (inside n) (outside n) x * divergence W x) atTop
      (𝓝 (∫ x in B, divergence W x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖divergence W x‖)
  · intro n
    exact (cutoff_smooth _ _).continuous.measurable.aestronglyMeasurable.mul hInt.aestronglyMeasurable
  · exact hInt.norm
  · intro n
    refine Eventually.of_forall (fun x => ?_)
    have h0 : 0 ≤ cutoff (inside n) (outside n) x := Real.smoothTransition.nonneg _
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  have hxN : ‖x‖ < 1 := by simpa [dist_eq_norm] using hx
  have hEq : (fun n => cutoff (inside n) (outside n) x * divergence W x) =ᶠ[atTop] fun _ => divergence W x := by
    filter_upwards [widths_decay.eventually (Iio_mem_nhds (sub_pos.mpr hxN))] with n hn
    obtain ⟨ha, hab, _⟩ := radii_order n
    have hxIn : ‖x‖ ≤ inside n := by unfold inside; linarith
    have hX : cutoff (inside n) (outside n) x = 1 :=
      transition_one ha hab (pow_le_pow_left₀ (norm_nonneg _) hxIn 2)
    rw [hX, one_mul]
  exact tendsto_const_nhds.congr' hEq.symm

private theorem flux_eq {U : Set X} (hU : IsOpen U) (hKU : K ⊆ U)
    (W : X → X) (hW : ContDiffOn ℝ 1 W U) :
    IntegrableOn (divergence W) B volume ∧ Integrable (flux W) σ ∧
      (∫ x in B, divergence W x) = ∫ θ : S, flux W θ ∂σ := by
  have hDiv := continuous_integrable_ball ((div_continuous hU hW).mono hKU)
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : X) 1)
  have hFluxInt : Integrable (flux W) σ :=
    ((restrict_sphere_continuous (hW.continuousOn.mono hKU)).inner continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨hDiv, hFluxInt, ?_⟩
  have hEq (n : ℕ) := cutoff_balance hU hKU hW (radii_order n).1 (radii_order n).2.1 (radii_order n).2.2
  have hAv := kernel_average (radial_flux_continuous (hW.continuousOn.mono hKU))
  have hLim := hAv.congr' (Eventually.of_forall (fun n => (hEq n).symm))
  have hSame := tendsto_nhds_unique (cutoff_div_limit hDiv) hLim
  simpa [radialFlux, flux] using hSame

run_cmd recordBoundary "SAME_SPHERE_AND_RADIAL_TRACE"

theorem the_actual_unit_ball_flux_and_L2_trace_use_the_same_sphere_measure :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let K := Metric.closedBall (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let b := S4StereographicMetric.basis;
  let div := fun (W : E4 → E4) (x : E4) =>
    ∑ i : Fin 4, inner ℝ (fderiv ℝ W x (b i)) (b i);
  let flux := fun (W : E4 → E4) (θ : S) => inner ℝ (W (θ : E4)) (θ : E4);
  let jet := fun (f : E4 → ℝ) (x : E4) =>
    f x ^ 2 + ∑ i : Fin 4, (fderiv ℝ f x (b i)) ^ 2;
  0 < (σ Set.univ).toReal ∧ σ Set.univ < ⊤ ∧ σ Set.univ = 4 * μ Set.univ ∧
    ∀ U : Set E4, IsOpen U → K ⊆ U →
      (∀ W : E4 → E4, ContDiffOn ℝ 1 W U →
        Integrable (div W) μ ∧ Integrable (flux W) σ ∧
        (∫ x : E4, div W x ∂μ) = (∫ θ : S, flux W θ ∂σ)) ∧
      (∀ f : E4 → ℝ, ContDiffOn ℝ 1 f U →
        Integrable (jet f) μ ∧ Integrable (fun θ : S => f (θ : E4) ^ 2) σ ∧
        (∫ θ : S, f (θ : E4) ^ 2 ∂σ) ≤ 32 * ∫ x : E4, jet f x ∂μ) := by
  intro E4 B K S μ σ b div flux jet
  refine ⟨normal_measure.1, normal_measure.2.1, normal_measure.2.2, ?_⟩
  intro U hU hKU
  exact ⟨flux_eq hU hKU, trace_bound hU hKU⟩

run_cmd recordBoundary "SAME_OUTWARD_FLUX_AND_L2_TRACE"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallHasItsActualOutwardFluxAndTraceBound
