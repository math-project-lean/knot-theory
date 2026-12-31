import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalStagePolarTransportKeepsItsActualUniformFirstJets

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalStageGaugeCarriesItsActualNativeConnectionAndCurvatureLimits

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeWeakGaugeValue)

def ExpectedActualStageNativeGaugeValuesKeepTheirSamePhysicalUniformLimit : Prop :=
  ∀ (K : Set E4) (k : ℕ → E4 → Matrix2) (κ : E4 → Matrix2)
    (a : ℕ → Fin 4 → E4 → Matrix2) (A : Fin 4 → E4 → Matrix2),
    let Bn := fun n => nativeWeakGaugeValue (k n) (a n) (derivativeRow (k n))
    let B := nativeWeakGaugeValue κ A (derivativeRow κ)
    IsCompact K → ContinuousOn κ K →
    (∀ i, ContinuousOn (A i) K ∧ ContinuousOn (derivativeRow κ i) K) →
    TendstoUniformlyOn k κ atTop K →
    TendstoUniformlyOn (fun n x => fderiv ℝ (k n) x) (fun x => fderiv ℝ κ x) atTop K →
    (∀ i, TendstoUniformlyOn (fun n => a n i) (A i) atTop K) →
    ∀ i, ContinuousOn (B i) K ∧ TendstoUniformlyOn (fun n => Bn n i) (B i) atTop K

def ExpectedActualStageNativeCurvatureConjugatesKeepTheirSameStrongTwoLimit : Prop :=
  ∀ (K W : Set E4) (k : ℕ → E4 → Matrix2) (κ : E4 → Matrix2)
    (F : ℕ → Fin 4 → Fin 4 → E4 → Matrix2) (G : Fin 4 → Fin 4 → E4 → Matrix2),
    let μ := (volume : Measure E4).restrict W
    let Fn := fun n i j x => k n x * F n i j x * (k n x)ᴴ
    let Gl := fun i j x => κ x * G i j x * (κ x)ᴴ
    IsCompact K → MeasurableSet W → W ⊆ K →
    (∀ n, ContinuousOn (k n) K) → ContinuousOn κ K →
    TendstoUniformlyOn k κ atTop K →
    (∀ n i j, MemLp (F n i j) 2 μ) → (∀ i j, MemLp (G i j) 2 μ) →
    (∀ i j, Tendsto (fun n => eLpNorm (fun x => F n i j x - G i j x) 2 μ) atTop (𝓝 0)) →
    (∀ n i j, MemLp (Fn n i j) 2 μ) ∧ (∀ i j, MemLp (Gl i j) 2 μ) ∧
    ∀ i j, Tendsto (fun n => eLpNorm (fun x => Fn n i j x - Gl i j x) 2 μ) atTop (𝓝 0)


open private bilinear_uniform_on matrix_productCLM matrix_adjointCLM from
  KnotHolonomy.ProofExecution20261113.OriginalStagePolarTransportKeepsItsActualUniformFirstJets
open private tendsto_zero_of_uniform_upper from
  KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets

private abbrev matrixMul : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 := matrix_productCLM

private abbrev matrixAdjoint : Matrix2 →L[ℝ] Matrix2 := matrix_adjointCLM

theorem the_actual_stage_native_gauge_values_keep_their_same_physical_uniform_limit :
    ExpectedActualStageNativeGaugeValuesKeepTheirSamePhysicalUniformLimit := by
  intro K k κ a A Bn B hK hκ hA hk hD ha i
  let read := ContinuousLinearMap.apply ℝ Matrix2 (S4StereographicMetric.basis i)
  have hRow : TendstoUniformlyOn (fun n => derivativeRow (k n) i) (derivativeRow κ i) atTop K :=
    read.uniformContinuous.comp_tendstoUniformlyOn hD
  have hAdj : ContinuousOn (fun x => (κ x)ᴴ) K :=
    matrixAdjoint.continuous.comp_continuousOn hκ
  have hAdjU : TendstoUniformlyOn (fun n x => (k n x)ᴴ) (fun x => (κ x)ᴴ) atTop K :=
    matrixAdjoint.uniformContinuous.comp_tendstoUniformlyOn hk
  have hProd : ContinuousOn (fun x => κ x * A i x) K :=
    matrixMul.continuous₂.comp_continuousOn (hκ.prodMk (hA i).1)
  have hProdU : TendstoUniformlyOn (fun n x => k n x * a n i x)
      (fun x => κ x * A i x) atTop K :=
    bilinear_uniform_on matrixMul hK hκ (hA i).1 hk (ha i)
  have hDiff := hProd.sub (hA i).2
  refine ⟨matrixMul.continuous₂.comp_continuousOn (hDiff.prodMk hAdj), ?_⟩
  exact bilinear_uniform_on matrixMul hK hDiff hAdj (hProdU.sub hRow) hAdjU

private theorem sandwich_measurable {μ : Measure E4} {left z right : E4 → Matrix2}
    (hLeft : AEStronglyMeasurable left μ) (hz : AEStronglyMeasurable z μ)
    (hRight : AEStronglyMeasurable right μ) :
    AEStronglyMeasurable (fun x => left x * z x * right x) μ :=
  matrixMul.aestronglyMeasurable_comp₂ (matrixMul.aestronglyMeasurable_comp₂ hLeft hz) hRight

private theorem sandwich_bound {μ : Measure E4} {left z right : E4 → Matrix2} {L R : ℝ}
    (hL : 0 ≤ L) (hLeft : ∀ᵐ x ∂μ, ‖left x‖ ≤ L) (hRight : ∀ᵐ x ∂μ, ‖right x‖ ≤ R) :
    ∀ᵐ x ∂μ, ‖left x * z x * right x‖ ≤ (L * R) * ‖z x‖ := by
  filter_upwards [hLeft, hRight] with x hl hr
  calc
    ‖left x * z x * right x‖ ≤ ‖left x * z x‖ * ‖right x‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖left x‖ * ‖z x‖) * ‖right x‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = (‖left x‖ * ‖right x‖) * ‖z x‖ := by ring
    _ ≤ (L * R) * ‖z x‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hl hr (norm_nonneg _) hL) (norm_nonneg _)

private theorem sandwich_memLp {K W : Set E4} (hK : IsCompact K)
    (hW : MeasurableSet W) (hWK : W ⊆ K) {k z : E4 → Matrix2}
    (hk : ContinuousOn k K) (hz : MemLp z 2 ((volume : Measure E4).restrict W)) :
    MemLp (fun x => k x * z x * (k x)ᴴ) 2 ((volume : Measure E4).restrict W) := by
  let μ := (volume : Measure E4).restrict W
  have hm : AEStronglyMeasurable k μ := (hk.mono hWK).aestronglyMeasurable hW
  have hmAdj : AEStronglyMeasurable (fun x => (k x)ᴴ) μ :=
    matrixAdjoint.continuous.comp_aestronglyMeasurable hm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hk
  have hBound : ∀ᵐ x ∂μ, ‖k x‖ ≤ max M 0 :=
    (ae_restrict_mem (μ := volume) hW).mono fun x hx => (hM x (hWK hx)).trans (le_max_left _ _)
  have hAdjBound : ∀ᵐ x ∂μ, ‖(k x)ᴴ‖ ≤ max M 0 := by
    simpa only [Matrix.l2_opNorm_conjTranspose] using hBound
  exact hz.of_le_mul (sandwich_measurable hm hz.aestronglyMeasurable hmAdj)
    (sandwich_bound (le_max_right _ _) hBound hAdjBound)

theorem the_actual_stage_native_curvature_conjugates_keep_their_same_strong_two_limit :
    ExpectedActualStageNativeCurvatureConjugatesKeepTheirSameStrongTwoLimit := by
  intro K W k κ F G measure Fn Gl hK hW hWK hk hκ hU hF hG hFG
  refine ⟨fun n i j => sandwich_memLp hK hW hWK (hk n) (hF n i j),
    fun i j => sandwich_memLp hK hW hWK hκ (hG i j), ?_⟩
  intro i j
  let μ := (volume : Measure E4).restrict W
  have hAE : ∀ᵐ x ∂μ, x ∈ K := (ae_restrict_mem (μ := volume) hW).mono fun _ hx => hWK hx
  have hm (n : ℕ) : AEStronglyMeasurable (k n) μ :=
    ((hk n).mono hWK).aestronglyMeasurable hW
  have hm0 : AEStronglyMeasurable κ μ := (hκ.mono hWK).aestronglyMeasurable hW
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hκ
  let C := max M 0 + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hκC : ∀ᵐ x ∂μ, ‖κ x‖ ≤ C := hAE.mono fun x hx =>
    (hM x hx).trans (by dsimp [C]; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hClose (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖k n x - κ x‖ ≤ δ :=
    (Metric.tendstoUniformlyOn_iff.mp hU δ hδ).mono fun n hn => hAE.mono fun x hx => by
      simpa only [dist_eq_norm, norm_sub_rev] using (hn x hx).le
  have hkC : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖k n x‖ ≤ C := by
    filter_upwards [hClose 1 zero_lt_one] with n hn
    filter_upwards [hAE, hn] with x hx hn
    calc
      ‖k n x‖ = ‖(k n x - κ x) + κ x‖ := by rw [sub_add_cancel]
      _ ≤ ‖k n x - κ x‖ + ‖κ x‖ := norm_add_le _ _
      _ ≤ C := by
        dsimp [C]
        calc
          _ ≤ 1 + max M 0 := add_le_add hn ((hM x hx).trans (le_max_left _ _))
          _ = _ := add_comm _ _
  have hmAdj (n : ℕ) : AEStronglyMeasurable (fun x => (k n x)ᴴ) μ :=
    matrixAdjoint.continuous.comp_aestronglyMeasurable (hm n)
  have hkAdjC : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖(k n x)ᴴ‖ ≤ C := by
    simpa only [Matrix.l2_opNorm_conjTranspose] using hkC
  let e (n : ℕ) (x : E4) := k n x * (F n i j x - G i j x) * (k n x)ᴴ
  let r (n : ℕ) (x : E4) := (k n x - κ x) * G i j x * (k n x)ᴴ
  let s (n : ℕ) (x : E4) := κ x * G i j x * ((k n x)ᴴ - (κ x)ᴴ)
  have he : Tendsto (fun n => eLpNorm (e n) 2 μ) atTop (𝓝 0) := by
    have hUpper : Tendsto
        (fun n => ENNReal.ofReal (C * C) * eLpNorm (fun x => F n i j x - G i j x) 2 μ)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hFG i j) (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ => zero_le)
    filter_upwards [hkC, hkAdjC] with n hLeft hRight
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (sandwich_measurable (hm n) ((hF n i j).sub (hG i j)).aestronglyMeasurable (hmAdj n))
      (sandwich_bound hC hLeft hRight) 2
  have hFinite : ENNReal.ofReal C * eLpNorm (G i j) 2 μ ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hG i j).eLpNorm_lt_top).ne
  have hr : Tendsto (fun n => eLpNorm (r n) 2 μ) atTop (𝓝 0) := by
    apply tendsto_zero_of_uniform_upper hFinite
    intro δ hδ
    filter_upwards [hkAdjC, hClose δ hδ] with n hRight hLeft
    have hLe := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (sandwich_measurable ((hm n).sub hm0) (hG i j).aestronglyMeasurable (hmAdj n))
      (sandwich_bound hδ.le hLeft hRight) 2
    change eLpNorm (r n) 2 μ ≤ _
    apply hLe.trans_eq
    rw [ENNReal.ofReal_mul hδ.le]
    ac_rfl
  have hs : Tendsto (fun n => eLpNorm (s n) 2 μ) atTop (𝓝 0) := by
    apply tendsto_zero_of_uniform_upper hFinite
    intro δ hδ
    filter_upwards [hClose δ hδ] with n hn
    have hAdjDiff : ∀ᵐ x ∂μ, ‖(k n x)ᴴ - (κ x)ᴴ‖ ≤ δ := by
      simpa only [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose] using hn
    have hmAdj0 : AEStronglyMeasurable (fun x => (κ x)ᴴ) μ :=
      matrixAdjoint.continuous.comp_aestronglyMeasurable hm0
    have hLe := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (sandwich_measurable hm0 (hG i j).aestronglyMeasurable ((hmAdj n).sub hmAdj0))
      (sandwich_bound hC hκC hAdjDiff) 2
    change eLpNorm (s n) 2 μ ≤ _
    apply hLe.trans_eq
    rw [ENNReal.ofReal_mul hC]
    ac_rfl
  have hUpper : Tendsto (fun n => (eLpNorm (e n) 2 μ + eLpNorm (r n) 2 μ) +
      eLpNorm (s n) 2 μ) atTop (𝓝 0) := by
    simpa using (he.add hr).add hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper (fun _ => zero_le)
  intro n
  change eLpNorm (fun x => k n x * F n i j x * (k n x)ᴴ - κ x * G i j x * (κ x)ᴴ) 2 μ ≤ _
  have hSplit : (fun x => k n x * F n i j x * (k n x)ᴴ - κ x * G i j x * (κ x)ᴴ) =
      (e n + r n) + s n := by
    funext x
    change _ = k n x * (F n i j x - G i j x) * (k n x)ᴴ +
      (k n x - κ x) * G i j x * (k n x)ᴴ + κ x * G i j x * ((k n x)ᴴ - (κ x)ᴴ)
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hSplit]
  exact (eLpNorm_add_le (p := 2) (by norm_num)).trans
    (add_le_add (eLpNorm_add_le (p := 2) (by norm_num)) le_rfl)

end KnotHolonomy.ProofExecution20261113.OriginalStageGaugeCarriesItsActualNativeConnectionAndCurvatureLimits
