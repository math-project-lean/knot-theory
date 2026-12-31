import KnotHolonomy.ProofExecution20261113.OriginalScalarHodgeHasItsActualCompactRestriction
import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.ScalarChartReadsRetainTheirActualWeakLimitsAndCompactness
open OriginalScalarHodgeHasItsActualCompactRestriction
universe u

def ExpectedWholeB2325 : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (split : AxisSplit) (U K : Set E4) (ρ : E4 → ℝ),
  let V := (volume : Measure E4);
  let μ := chartMeasure U ρ;
  ∀ (Z : X →L[ℝ] Lp ℝ 2 V) (D : Fin 4 → X →L[ℝ] Lp ℝ 2 V)
    (J : X →L[ℝ] Lp ℝ 2 μ),
    IsOpen U → IsCompact K → K ⊆ U → Measurable ρ → ContinuousOn ρ U →
    (∀ z ∈ U, 0 < ρ z) →
    (∀ x : X, ∃ xₙ : ℕ → X, Tendsto xₙ atTop (𝓝 x) ∧
      ∀ n : ℕ, ∃ (f : E4 → ℝ) (g : Fin 4 → E4 → ℝ),
        Function.support f ⊆ K ∧ (∀ i, Function.support (g i) ⊆ K) ∧
        ∃ (hf : MemLp f 2 V) (hg : ∀ i, MemLp (g i) 2 V) (hw : MemLp f 2 μ),
          Z (xₙ n) = hf.toLp f ∧ (∀ i, D i (xₙ n) = (hg i).toLp (g i)) ∧
          J (xₙ n) = hw.toLp f ∧
          ∀ (i : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ U \ axisSet split →
            (∫ z, φ z * g i z ∂V) =
              -(∫ z, fderiv ℝ φ z (EuclideanSpace.single i 1) * f z ∂V)) →
    IsScalarChartRead X split U K ρ J ∧
    IsCompactOperator (J : X → Lp ℝ 2 μ)

open private eLpNorm_withDensity_restrict_le memLp_withDensity_restrict_of_memLp from
  KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

private theorem indicator_support (K : Set E4) (f : E4 → ℝ) :
    Function.support (K.indicator f) ⊆ K := by
  intro z hz
  by_contra hn
  exact hz (indicator_of_notMem hn f)

/-- A bounded chart cutoff acting on the actual a.e. equivalence classes. -/
private def cutoffTransport {ν : Measure E4} (K : Set E4)
    (hAC : ν ≪ (volume : Measure E4))
    (hMem : ∀ q : Lp ℝ 2 (volume : Measure E4), MemLp (K.indicator q) 2 ν)
    (C : ℝ) (hBound : ∀ q, ‖(hMem q).toLp (K.indicator q)‖ ≤ C * ‖q‖) :
    Lp ℝ 2 (volume : Measure E4) →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun q => (hMem q).toLp (K.indicator q)
      map_add' := by
        intro a b
        rw [← MemLp.toLp_add (hMem a) (hMem b)]
        apply MemLp.toLp_congr
        filter_upwards [(Lp.coeFn_add a b).filter_mono hAC.ae_le] with z hz
        change K.indicator (⇑(a + b)) z = K.indicator (⇑a) z + K.indicator (⇑b) z
        by_cases hzK : z ∈ K
        · simpa only [indicator_of_mem hzK, Pi.add_apply] using hz
        · simp only [indicator_of_notMem hzK, add_zero]
      map_smul' := by
        intro c a
        change (hMem (c • a)).toLp (K.indicator (⇑(c • a))) =
          c • (hMem a).toLp (K.indicator (⇑a))
        rw [← MemLp.toLp_const_smul c (hMem a)]
        apply MemLp.toLp_congr
        filter_upwards [(Lp.coeFn_smul c a).filter_mono hAC.ae_le] with z hz
        change K.indicator (⇑(c • a)) z = c • K.indicator (⇑a) z
        by_cases hzK : z ∈ K
        · simpa only [indicator_of_mem hzK, Pi.smul_apply] using hz
        · simp only [indicator_of_notMem hzK, smul_zero] } C hBound

private theorem cutoffTransport_toLp {ν : Measure E4} (K : Set E4)
    (hAC : ν ≪ (volume : Measure E4))
    (hMem : ∀ q : Lp ℝ 2 (volume : Measure E4), MemLp (K.indicator q) 2 ν)
    (C : ℝ) (hBound : ∀ q, ‖(hMem q).toLp (K.indicator q)‖ ≤ C * ‖q‖)
    {f : E4 → ℝ} (hf : MemLp f 2 (volume : Measure E4)) (hK : Function.support f ⊆ K)
    (hw : MemLp f 2 ν) :
    cutoffTransport K hAC hMem C hBound (hf.toLp f) = hw.toLp f := by
  change (hMem (hf.toLp f)).toLp (K.indicator (⇑(hf.toLp f))) = hw.toLp f
  apply MemLp.toLp_congr
  filter_upwards [hf.coeFn_toLp.filter_mono hAC.ae_le] with z hz
  by_cases hzK : z ∈ K
  · simpa only [indicator_of_mem hzK] using hz
  · rw [indicator_of_notMem hzK]
    exact (Function.notMem_support.mp (fun h => hzK (hK h))).symm

private theorem integral_mul_pair {f g : E4 → ℝ}
    (hf : MemLp f 2 (volume : Measure E4)) (hg : MemLp g 2 (volume : Measure E4)) :
    Integrable (fun z => f z * g z) (volume : Measure E4) ∧
      (∫ z, f z * g z ∂(volume : Measure E4)) = inner ℝ (hf.toLp f) (hg.toLp g) := by
  have hPair : (fun z : E4 => inner ℝ (hf.toLp f z) (hg.toLp g z)) =ᵐ[(volume : Measure E4)]
      fun z => f z * g z := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hfz hgz
    rw [hfz, hgz, Real.inner_apply]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr hPair, ?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae hPair.symm

private theorem continuousLinearMap_eq_of_seq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L R : X →L[ℝ] Y) {s : ℕ → X} {x : X} (hs : Tendsto s atTop (𝓝 x))
    (h : ∀ n, L (s n) = R (s n)) : L x = R x :=
  tendsto_nhds_unique ((L.continuous.tendsto x).comp hs)
    (((R.continuous.tendsto x).comp hs).congr fun n => (h n).symm)

/-- The original chart reads and off-axis weak equations pass to the same supported
strong limits, so the original scalar compact restriction theorem applies. -/
theorem scalar_chart_reads_retain_their_actual_weak_limits_and_compactness :
    ExpectedWholeB2325.{u} := by
  intro X _ _ split U K ρ V μ Z D J hU hK hKU hρ hcρ hpρ hApprox
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn (hcρ.mono hKU)).bddAbove
  have hUpper (z : E4) (hz : z ∈ K) : ρ z ≤ R := hR ⟨z, hz, rfl⟩
  have hVolumeAC : V ≪ V := Measure.AbsolutelyContinuous.rfl
  have hWeightAC : μ ≪ V := by
    change (V.withDensity fun z => ENNReal.ofReal (ρ z)).restrict U ≪ V
    exact Measure.absolutelyContinuous_restrict.trans (withDensity_absolutelyContinuous V _)
  have hMemV (q : Lp ℝ 2 V) : MemLp (K.indicator q) 2 V := (Lp.memLp q).indicator hKm
  have hBoundV (q : Lp ℝ 2 V) : ‖(hMemV q).toLp (K.indicator q)‖ ≤ 1 * ‖q‖ := by
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top q) (eLpNorm_indicator_le _ hKm)
  let TV : Lp ℝ 2 V →L[ℝ] Lp ℝ 2 V := cutoffTransport K hVolumeAC hMemV 1 hBoundV
  have hTV : ‖TV‖ ≤ 1 := TV.opNorm_le_bound zero_le_one hBoundV
  have hMemW (q : Lp ℝ 2 V) : MemLp (K.indicator q) 2 μ :=
    memLp_withDensity_restrict_of_memLp hU hρ hUpper (hMemV q)
      (fun z hz => indicator_of_notMem hz (⇑q))
  let C := ((ENNReal.ofReal R) ^ (1 / 2 : ℝ)).toReal
  have hBoundW (q : Lp ℝ 2 V) : ‖(hMemW q).toLp (K.indicator q)‖ ≤ C * ‖q‖ := by
    have hWeighted : eLpNorm (K.indicator q) 2 μ ≤
        (ENNReal.ofReal R) ^ (1 / 2 : ℝ) * eLpNorm (K.indicator q) 2 V :=
      eLpNorm_withDensity_restrict_le hU hρ hUpper
        (hMemV q).aestronglyMeasurable (fun z hz => indicator_of_notMem hz (⇑q))
    have hFinite : (ENNReal.ofReal R) ^ (1 / 2 : ℝ) *
        eLpNorm (K.indicator q) 2 V ≠ (⊤ : ℝ≥0∞) :=
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        (hMemV q).eLpNorm_lt_top).ne
    calc
      ‖(hMemW q).toLp (K.indicator q)‖ ≤ C * ‖TV q‖ := by
        change ‖(hMemW q).toLp (K.indicator q)‖ ≤ C * ‖(hMemV q).toLp (K.indicator q)‖
        simpa only [Lp.norm_toLp, ENNReal.toReal_mul, C] using ENNReal.toReal_mono hFinite hWeighted
      _ ≤ C * (‖TV‖ * ‖q‖) := mul_le_mul_of_nonneg_left (TV.le_opNorm q) ENNReal.toReal_nonneg
      _ ≤ C * ‖q‖ := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) hTV) ENNReal.toReal_nonneg
  let TW : Lp ℝ 2 V →L[ℝ] Lp ℝ 2 μ := cutoffTransport K hWeightAC hMemW C hBoundW
  let f (x : X) : E4 → ℝ := K.indicator (⇑(Z x))
  let g (x : X) (i : Fin 4) : E4 → ℝ := K.indicator (⇑(D i x))
  have hfV (x : X) : MemLp (f x) 2 V := hMemV (Z x)
  have hgV (x : X) (i : Fin 4) : MemLp (g x i) 2 V := hMemV (D i x)
  have hfW (x : X) : MemLp (f x) 2 μ := hMemW (Z x)
  have hgW (x : X) (i : Fin 4) : MemLp (g x i) 2 μ := hMemW (D i x)

  have hRows (x : X) : J x = (hfW x).toLp (f x) ∧
      ∀ (i : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ U \ axisSet split →
        Integrable (fun z => φ z * g x i z) V ∧
        Integrable (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1) * f x z) V ∧
        (∫ z, φ z * g x i z ∂V) =
          -(∫ z, fderiv ℝ φ z (EuclideanSpace.single i 1) * f x z ∂V) := by
    obtain ⟨s, hs, hSteps⟩ := hApprox x
    choose fₙ gₙ hsf hsg hvf hvg hw hZ hD hJ hWeak using hSteps
    have hFixZ (n : ℕ) : (TV.comp Z) (s n) = Z (s n) := by
      change TV (Z (s n)) = Z (s n)
      rw [hZ n]
      exact cutoffTransport_toLp K hVolumeAC hMemV 1 hBoundV (hvf n) (hsf n) (hvf n)
    have hFixD (i : Fin 4) (n : ℕ) : (TV.comp (D i)) (s n) = D i (s n) := by
      change TV (D i (s n)) = D i (s n)
      rw [hD n i]
      exact cutoffTransport_toLp K hVolumeAC hMemV 1 hBoundV (hvg n i) (hsg n i) (hvg n i)
    have hWeightedEq (n : ℕ) : (TW.comp Z) (s n) = J (s n) := by
      change TW (Z (s n)) = J (s n)
      rw [hZ n, hJ n]
      exact cutoffTransport_toLp K hWeightAC hMemW C hBoundW (hvf n) (hsf n) (hw n)
    have hfEq : (hfV x).toLp (f x) = Z x :=
      continuousLinearMap_eq_of_seq (TV.comp Z) Z hs hFixZ
    have hgEq (i : Fin 4) : (hgV x i).toLp (g x i) = D i x :=
      continuousLinearMap_eq_of_seq (TV.comp (D i)) (D i) hs (hFixD i)
    refine ⟨(continuousLinearMap_eq_of_seq (TW.comp Z) J hs hWeightedEq).symm, ?_⟩
    intro i φ hφ hφc hInside
    let e := EuclideanSpace.single i (1 : ℝ)
    let ψ (z : E4) : ℝ := fderiv ℝ φ z e
    have hφV : MemLp φ 2 V := hφ.continuous.memLp_of_hasCompactSupport hφc
    have hψV : MemLp ψ 2 V :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hφc.fderiv_apply ℝ e)
    have hStepPair (n : ℕ) :
        inner ℝ (hφV.toLp φ) (D i (s n)) = -inner ℝ (hψV.toLp ψ) (Z (s n)) := by
      rw [hD n i, hZ n, ← (integral_mul_pair hφV (hvg n i)).2,
        ← (integral_mul_pair hψV (hvf n)).2]
      exact hWeak n i φ hφ hφc hInside
    have hLimG : Tendsto (fun n => inner ℝ (hφV.toLp φ) (D i (s n))) atTop
        (𝓝 (inner ℝ (hφV.toLp φ) (D i x))) :=
      (tendsto_const_nhds (x := hφV.toLp φ)).inner (𝕜 := ℝ) (((D i).continuous.tendsto x).comp hs)
    have hLimF : Tendsto (fun n => -inner ℝ (hψV.toLp ψ) (Z (s n))) atTop
        (𝓝 (-inner ℝ (hψV.toLp ψ) (Z x))) :=
      ((tendsto_const_nhds (x := hψV.toLp ψ)).inner (𝕜 := ℝ) ((Z.continuous.tendsto x).comp hs)).neg
    obtain ⟨hIntG, hPairG⟩ := integral_mul_pair hφV (hgV x i)
    obtain ⟨hIntF, hPairF⟩ := integral_mul_pair hψV (hfV x)
    refine ⟨hIntG, hIntF, ?_⟩
    change (∫ z, φ z * g x i z ∂V) = -(∫ z, ψ z * f x z ∂V)
    rw [hPairG, hPairF, hgEq i, hfEq]
    exact tendsto_nhds_unique hLimG (hLimF.congr fun n => (hStepPair n).symm)

  let Ball := Metric.closedBall (0 : X) 1
  have hUniform (a : Ball) (L : X →L[ℝ] Lp ℝ 2 V) : ‖TW (L a.val)‖ ≤ ‖TW‖ * ‖L‖ := by
    have ha : ‖a.val‖ ≤ 1 := by
      simpa only [Ball, Metric.mem_closedBall, dist_zero_right] using a.property
    refine (TW.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ha)
  let M := ‖TW‖ * (‖Z‖ + ∑ i : Fin 4, ‖D i‖)
  have hM : 0 ≤ M :=
    mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg (D i)))
  have hRead : IsScalarChartRead X split U K ρ J := by
    refine ⟨hU, hK, hKU, hρ, hcρ, hpρ, fun a => f a.val, fun a i => g a.val i, ?_, ?_, ?_,
      fun a => hfW a.val, fun a i => hgW a.val i, M, hM, ?_, fun a => (hRows a.val).1⟩
    · exact fun a => ⟨indicator_support K (Z a.val), fun i => indicator_support K (D i a.val)⟩
    · exact fun a => ⟨hfV a.val, hgV a.val⟩
    · exact fun a => (hRows a.val).2
    · intro a
      change ‖TW (Z a.val)‖ + ∑ i : Fin 4, ‖TW (D i a.val)‖ ≤ M
      dsimp only [M]
      rw [mul_add, Finset.mul_sum]
      exact add_le_add (hUniform a Z) (Finset.sum_le_sum fun i _ => hUniform a (D i))
  exact ⟨hRead, the_same_scalar_chart_read_is_actually_compact X split U K ρ J hRead⟩

end KnotHolonomy.ProofExecution20261113.ScalarChartReadsRetainTheirActualWeakLimitsAndCompactness

end
