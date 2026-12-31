import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateRealL6MollifierApproximation

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open Filter
open scoped MeasureTheory
open scoped Topology
open scoped ContDiff
open scoped ENNReal
open scoped NNReal
open scoped Pointwise

open Function
open scoped Convolution

noncomputable section

set_option maxHeartbeats 900000
set_option autoImplicit false

private abbrev μ : Measure E4 := volume
private abbrev H := Lp ℝ 6 μ

local instance l6NormBound : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

private def dilatedKernel (k : E4 → ℝ) (ε : ℝ) (y : E4) : ℝ :=
  k (ε⁻¹ • y)

private theorem support_dilatedKernel (k : E4 → ℝ) (ε : ℝ)
    (hk : tsupport k ⊆ Metric.closedBall (0 : E4) 1) (hε : 0 < ε) :
    tsupport (dilatedKernel k ε) ⊆ Metric.closedBall (0 : E4) ε := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  have hz : ε⁻¹ • y ∈ support k := hy
  have hzBall := hk (subset_closure hz)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hε.le)] at hzBall
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖y‖ = ε * (ε⁻¹ * ‖y‖) := by rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hzBall hε.le
    _ = ε := mul_one _

private theorem scaled_convolution (k : E4 → ℝ) (hk : ContDiff ℝ ∞ k)
    (hkBall : tsupport k ⊆ Metric.closedBall (0 : E4) 1)
    (K : Set E4) (u : E4 → ℝ) (hu : MemLp u 6 μ)
    (hK : IsCompact K) (huK : support u ⊆ K) (ε : ℝ) (hε : 0 < ε) :
    let m := fun x : E4 => ∫ z : E4, k z • u (x - ε • z) ∂μ;
    ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧
      tsupport m ⊆ K + Metric.closedBall (0 : E4) ε ∧
      ∀ x : E4, Integrable (fun z : E4 => k z • u (x - ε • z)) μ := by
  let q := dilatedKernel k ε
  let D : ℝ := ε ^ Module.finrank ℝ E4
  let g := fun y : E4 => D⁻¹ * q y
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let m := fun x : E4 => ∫ z : E4, k z • u (x - ε • z) ∂μ
  have hNegInvariant : μ.IsNegInvariant := ⟨by
    change Measure.map (fun x : E4 => -x) μ = μ
    simpa only [neg_one_smul, abs_inv, abs_neg_one_pow, inv_one, ENNReal.ofReal_one, one_smul]
      using Measure.map_addHaar_smul μ (r := (-1 : ℝ)) (by norm_num)⟩
  have hqBall : tsupport q ⊆ Metric.closedBall (0 : E4) ε :=
    support_dilatedKernel k ε hkBall hε
  have hqCompact : HasCompactSupport q :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hqBall
  have hqSmooth : ContDiff ℝ ∞ q :=
    hk.comp (ContDiff.const_smul ε⁻¹ contDiff_id)
  have hgSmooth : ContDiff ℝ ∞ g := contDiff_const.mul hqSmooth
  have hgBall : support g ⊆ Metric.closedBall (0 : E4) ε := by
    intro y hy
    apply hqBall
    apply subset_closure
    by_contra hz
    have hz0 : q y = 0 := notMem_support.mp hz
    exact hy (by simp only [g, hz0, mul_zero])
  have hgCompact : HasCompactSupport g :=
    (isCompact_closedBall _ _).closure_of_subset hgBall
  have huLoc : LocallyIntegrable u μ := hu.locallyIntegrable (by norm_num)
  have hm : m = g ⋆[L, μ] u := by
    funext x
    have hScale := Measure.integral_comp_inv_smul_of_nonneg μ
      (fun z : E4 => k z • u (x - ε • z)) (R := ε) hε.le
    have hChange :
        (∫ y : E4, q y • u (x - y) ∂μ) = D • m x := by
      simpa only [q, dilatedKernel, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, D, m]
        using hScale
    symm
    rw [convolution_def]
    change (∫ y : E4, (D⁻¹ * q y) • u (x - y) ∂μ) = m x
    calc
      (∫ y : E4, (D⁻¹ * q y) • u (x - y) ∂μ) =
          D⁻¹ • ∫ y : E4, q y • u (x - y) ∂μ := by
        rw [← integral_smul D⁻¹ (fun y : E4 => q y • u (x - y))]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => mul_smul D⁻¹ (q y) (u (x - y))
      _ = D⁻¹ • (D • m x) := congrArg (fun c : ℝ => D⁻¹ • c) hChange
      _ = m x := by
        have hD : D ≠ 0 := pow_ne_zero _ hε.ne'
        rw [← mul_smul, inv_mul_cancel₀ hD, one_smul]
  have hmBall : tsupport m ⊆ K + Metric.closedBall (0 : E4) ε := by
    rw [hm]
    refine closure_minimal ?_ (hK.add (isCompact_closedBall _ _)).isClosed
    have h := support_convolution_subset (μ := μ) (f := g) (g := u) L
    exact h.trans (by simpa only [add_comm] using Set.add_subset_add hgBall huK)
  refine ⟨?_, (hK.add (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure hmBall,
    hmBall, ?_⟩
  · change ContDiff ℝ ∞ m
    rw [hm]
    exact hgCompact.contDiff_convolution_left L hgSmooth huLoc
  · intro x
    have hqInt : Integrable (fun y : E4 => q y • u (x - y)) μ :=
      hqCompact.convolutionExists_left L hqSmooth.continuous huLoc x
    simpa only [q, dilatedKernel, smul_smul, inv_mul_cancel₀ hε.ne', one_smul] using
      hqInt.comp_smul hε.ne'

run_cmd Lean.logInfo "B423_LITERAL_SMOOTH_CONVOLUTION"

private theorem pow_six_eLpNorm (m : Measure E4) (v : E4 → ℝ) (hv : AEStronglyMeasurable v m) :
    eLpNorm v 6 m ^ (6 : ℝ) = ∫⁻ z, ‖v z‖ₑ ^ (6 : ℝ) ∂m := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (6 : ℝ≥0)) (by norm_num) hv)

private theorem probability_average_l6 (ν : Measure E4) [IsProbabilityMeasure ν]
    (f : E4 → E4 → ℝ) (hf : Measurable (uncurry f)) (b : ℝ≥0∞)
    (h : ∀ᵐ z ∂ν, eLpNorm (f z) 6 μ ≤ b) :
    eLpNorm (fun x => ∫ z, f z x ∂ν) 6 μ ≤ b := by
  let j : E4 × E4 → ℝ≥0∞ := fun zx => ‖f zx.1 zx.2‖ₑ ^ (6 : ℝ)
  have hj : Measurable j := by
    exact (ENNReal.continuous_rpow_const (y := (6 : ℝ))).measurable.comp hf.enorm
  have hAvg : AEStronglyMeasurable (fun x => ∫ z, f z x ∂ν) μ :=
    hf.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
  have hPt (x : E4) : ‖∫ z, f z x ∂ν‖ₑ ^ (6 : ℝ) ≤ ∫⁻ z, j (z, x) ∂ν := by
    have hSlice : Measurable (fun z => f z x) := hf.comp (measurable_id.prodMk measurable_const)
    rw [← pow_six_eLpNorm ν _ hSlice.aestronglyMeasurable]
    apply (ENNReal.rpow_le_rpow_iff (z := (6 : ℝ)) (by norm_num)).2
    calc
      _ ≤ ∫⁻ z, ‖f z x‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm (fun z => f z x) 1 ν :=
        (eLpNorm_one_eq_lintegral_enorm hSlice.aestronglyMeasurable).symm
      _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  apply (ENNReal.rpow_le_rpow_iff (z := (6 : ℝ)) (by norm_num)).mp
  rw [pow_six_eLpNorm μ _ hAvg]
  calc
    _ ≤ ∫⁻ x, ∫⁻ z, j (z, x) ∂ν ∂μ := lintegral_mono hPt
    _ = ∫⁻ zx, j zx ∂ν.prod μ := (lintegral_prod_symm j hj.aemeasurable).symm
    _ = ∫⁻ z, ∫⁻ x, j (z, x) ∂μ ∂ν := lintegral_prod j hj.aemeasurable
    _ ≤ ∫⁻ z, b ^ (6 : ℝ) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [h] with z hz
      have hSlice : Measurable (f z) := hf.comp (measurable_const.prodMk measurable_id)
      rw [← pow_six_eLpNorm μ _ hSlice.aestronglyMeasurable]
      exact ENNReal.rpow_le_rpow hz (by norm_num)
    _ = _ := by simp

run_cmd Lean.logInfo "B423_PROBABILITY_L6_TONELLI"

private theorem translation_preserves (z : E4) :
    MeasurePreserving (fun x : E4 => x + -z) μ μ := measurePreserving_add_right μ (-z)

private def translation (z : E4) : H →ₗᵢ[ℝ] H :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : E4 => x + -z) (translation_preserves z)

private def translationFamily : C(E4, C(E4, E4)) :=
  (ContinuousMap.mk (fun zx : E4 × E4 => zx.2 + -zx.1)
    (continuous_snd.add continuous_fst.neg)).curry

private theorem translation_ae (z : E4) (v : H) :
    (fun x : E4 => (translation z v) x) =ᵐ[μ] fun x : E4 => v (x - z) := by
  change (fun x : E4 => (Lp.compMeasurePreserving (fun y : E4 => y + -z)
    (translation_preserves z) v) x) =ᵐ[μ] fun x : E4 => v (x - z)
  simpa only [Function.comp_def, sub_eq_add_neg] using
    Lp.coeFn_compMeasurePreserving v (translation_preserves z)

private theorem translation_continuous (v : H) : Continuous (fun z : E4 => translation z v) := by
  exact continuous_const.compMeasurePreservingLp translationFamily.continuous
    translation_preserves (by norm_num)

private theorem translation_zero (v : H) : translation 0 v = v := by
  apply Lp.ext
  simpa only [sub_zero] using translation_ae 0 v

private theorem translation_difference (v : E4 → ℝ) (hv : MemLp v 6 μ) (a : E4) :
    eLpNorm (fun x => v (x - a) - v x) 6 μ = ‖translation a (hv.toLp v) - hv.toLp v‖ₑ := by
  let V := hv.toLp v
  have hShift : (fun x : E4 => (translation a V) x) =ᵐ[μ] fun x : E4 => v (x - a) :=
    (translation_ae a V).trans
      ((measurePreserving_sub_right μ a).quasiMeasurePreserving.ae hv.coeFn_toLp)
  have hr : (fun x : E4 => (translation a V - V) x) =ᵐ[μ] fun x => v (x - a) - v x :=
    (Lp.coeFn_sub (translation a V) V).trans (hShift.sub hv.coeFn_toLp)
  calc
    _ = eLpNorm (fun x => (translation a V - V) x) 6 μ := eLpNorm_congr_ae hr.symm
    _ = _ := (Lp.enorm_def _).symm

private theorem affine_quasiPreserves (x : E4) {ε : ℝ} (hε : 0 < ε) :
    Measure.QuasiMeasurePreserving (fun z : E4 => x - ε • z) μ μ := by
  have hs := Measure.quasiMeasurePreserving_smul μ (r := -ε) (neg_ne_zero.mpr hε.ne')
  simpa only [Function.comp_def, neg_smul, sub_eq_add_neg] using
    (measurePreserving_add_left μ x).quasiMeasurePreserving.comp hs

run_cmd Lean.logInfo "B423_ACTUAL_L6_TRANSLATION"

theorem original_compact_four_coordinate_l6_mollifier :
    let μ : Measure E4 := volume;
      ∀ (k : E4 → ℝ), ContDiff ℝ ∞ k → tsupport k ⊆ Metric.closedBall (0 : E4) 1 →
        (∀ z : E4, 0 ≤ k z) → (∫ z : E4, k z ∂μ) = 1 →
      ∀ (K : Set E4) (u : E4 → ℝ), IsCompact K → Function.support u ⊆ K → MemLp u 6 μ →
        let smooth := fun (ε : ℝ) (x : E4) => ∫ z : E4, k z • u (x - ε • z) ∂μ;
        (∀ ε : ℝ, 0 < ε →
          ContDiff ℝ ∞ (smooth ε) ∧ HasCompactSupport (smooth ε) ∧
          tsupport (smooth ε) ⊆ K + Metric.closedBall (0 : E4) ε ∧
          MemLp (smooth ε) 6 μ ∧ eLpNorm (smooth ε) 6 μ ≤ eLpNorm u 6 μ) ∧
        Tendsto (fun ε : ℝ => eLpNorm (fun x : E4 => smooth ε x - u x) 6 μ)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  dsimp only
  intro k hk hkBall hkNonneg hkMass K u hK huK hu
  let smooth := fun (ε : ℝ) (x : E4) => ∫ z : E4, k z • u (x - ε • z) ∂μ
  let v := hu.aestronglyMeasurable.mk u
  have hvMeas : Measurable v := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have huv : u =ᵐ[μ] v := hu.aestronglyMeasurable.ae_eq_mk
  have hv : MemLp v 6 μ := (memLp_congr_ae huv).1 hu
  let κ := fun z => (k z).toNNReal
  have hκ : Measurable κ := hk.continuous.measurable.real_toNNReal
  have hκReal (z : E4) : (κ z : ℝ) = k z := Real.coe_toNNReal _ (hkNonneg z)
  have hκEnn (z : E4) : (κ z : ℝ≥0∞) = ENNReal.ofReal (k z) := rfl
  let ν := μ.withDensity (fun z => (κ z : ℝ≥0∞))
  have hkCompact : HasCompactSupport k :=
    (isCompact_closedBall (0 : E4) 1).of_isClosed_subset isClosed_closure hkBall
  have hkInt : Integrable k μ := hk.continuous.integrable_of_hasCompactSupport hkCompact
  have hProbability : IsProbabilityMeasure ν := ⟨by
    change μ.withDensity (fun z => (κ z : ℝ≥0∞)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [hκEnn]
    rw [← ofReal_integral_eq_lintegral_ofReal hkInt (Eventually.of_forall hkNonneg), hkMass,
      ENNReal.ofReal_one]⟩
  have hνBall : ∀ᵐ z ∂ν, z ∈ Metric.closedBall (0 : E4) 1 := by
    apply (ae_withDensity_iff hκ.coe_nnreal_ennreal).2
    refine Eventually.of_forall fun z hz => ?_
    apply hkBall
    apply subset_closure
    intro hkz
    apply hz
    rw [hκEnn, hkz, ENNReal.ofReal_zero]
  have hCont (ε : ℝ) (hε : 0 < ε) :
      ContDiff ℝ ∞ (smooth ε) ∧ HasCompactSupport (smooth ε) ∧
        tsupport (smooth ε) ⊆ K + Metric.closedBall (0 : E4) ε ∧
        ∀ x : E4, Integrable (fun z => k z • u (x - ε • z)) μ :=
    scaled_convolution k hk hkBall K u hu hK huK ε hε
  have hMean (ε : ℝ) (hε : 0 < ε) (x : E4) : (∫ z, v (x - ε • z) ∂ν) = smooth ε x := by
    rw [integral_withDensity_eq_integral_smul hκ]
    apply integral_congr_ae
    filter_upwards [(affine_quasiPreserves x hε).ae huv] with z hz
    change (κ z : ℝ) * v (x - ε • z) = k z * u (x - ε • z)
    rw [hκReal, hz]
  have hMeanInt (ε : ℝ) (hε : 0 < ε) (x : E4) :
      Integrable (fun z => v (x - ε • z)) ν := by
    apply (integrable_withDensity_iff_integrable_smul hκ).2
    refine ((hCont ε hε).2.2.2 x).congr ?_
    filter_upwards [(affine_quasiPreserves x hε).ae huv] with z hz
    change k z * u (x - ε • z) = (κ z : ℝ) * v (x - ε • z)
    rw [hκReal, hz]
  have hMeasTrans (ε : ℝ) : Measurable (uncurry fun z x : E4 => v (x - ε • z)) := by
    apply hvMeas.comp
    change Measurable (fun zx : E4 × E4 => zx.2 - ε • zx.1)
    fun_prop
  have hErr (ε : ℝ) (hε : 0 < ε) (b : ℝ≥0∞)
      (hb : ∀ z ∈ Metric.closedBall (0 : E4) 1, eLpNorm (fun x => v (x - ε • z) - v x) 6 μ ≤ b) :
      eLpNorm (fun x => smooth ε x - u x) 6 μ ≤ b := by
    let f := fun z x : E4 => v (x - ε • z) - v x
    have hf : Measurable (uncurry f) := (hMeasTrans ε).sub (hvMeas.comp measurable_snd)
    have hBound := probability_average_l6 ν f hf b (hνBall.mono hb)
    have heq : (fun x => smooth ε x - u x) =ᵐ[μ] fun x => ∫ z, f z x ∂ν := by
      filter_upwards [huv] with x hx
      simp only [f, hx]
      rw [integral_sub (hMeanInt ε hε x) (integrable_const _), hMean ε hε x, integral_const]
      simp
    exact (eLpNorm_congr_ae heq).trans_le hBound
  constructor
  · intro ε hε
    obtain ⟨hmSmooth, hmCompact, hmBall, _⟩ := hCont ε hε
    have hb : eLpNorm (smooth ε) 6 μ ≤ eLpNorm u 6 μ := by
      have hVRaw : eLpNorm v 6 μ = eLpNorm u 6 μ := (eLpNorm_congr_ae huv).symm
      have hSlices : ∀ᵐ z ∂ν, eLpNorm (fun x => v (x - ε • z)) 6 μ ≤ eLpNorm u 6 μ := by
        refine Eventually.of_forall fun z => ?_
        exact (eLpNorm_comp_measurePreserving hv.aestronglyMeasurable
          (measurePreserving_sub_right μ (ε • z))).trans_le hVRaw.le
      have hBnd := probability_average_l6 ν (fun z x => v (x - ε • z))
        (hMeasTrans ε) (eLpNorm u 6 μ) hSlices
      exact (eLpNorm_congr_ae (Eventually.of_forall fun x => (hMean ε hε x).symm)).trans_le hBnd
    have hmLp : MemLp (smooth ε) 6 μ :=
      hb.trans_lt hu.eLpNorm_lt_top
    exact ⟨hmSmooth, hmCompact, hmBall, hmLp, hb⟩
  · apply ENNReal.tendsto_nhds_zero.2
    intro b hb
    let c := min b 1
    have hc : 0 < c := lt_min hb zero_lt_one
    have hcTop : c ≠ ⊤ := ((min_le_right b 1).trans_lt ENNReal.one_lt_top).ne
    have hcReal : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hcTop
    let V := hv.toLp v
    have hC : Continuous (fun a : E4 => ‖translation a V - V‖) :=
      ((translation_continuous V).sub continuous_const).norm
    have hC0 : ‖translation 0 V - V‖ = 0 := by simp [translation_zero]
    obtain ⟨δ, hδ, hδsmall⟩ := Metric.continuousAt_iff.mp (hC.continuousAt (x := (0 : E4))) c.toReal hcReal
    have hδEvent : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < δ :=
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
    have hPosEvent : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    filter_upwards [hδEvent, hPosEvent] with ε hεδ hε
    refine (hErr ε hε c ?_).trans (min_le_left _ _)
    intro z hz
    have hNormZ : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hSmall : dist (ε • z) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
      exact ((mul_le_mul_of_nonneg_left hNormZ hε.le).trans_eq (mul_one _)).trans_lt hεδ
    have hRealDist : dist ‖translation (ε • z) V - V‖ ‖translation 0 V - V‖ < c.toReal :=
      hδsmall hSmall
    have hReal : ‖translation (ε • z) V - V‖ < c.toReal := by
      simpa only [hC0, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hRealDist
    rw [translation_difference v hv (ε • z), ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hReal.le).trans_eq (ENNReal.ofReal_toReal hcTop)

end

end KnotHolonomy.ProofExecution20261113.FourCoordinateRealL6MollifierApproximation

run_cmd Lean.logInfo "B423_SOURCE_EOF"
