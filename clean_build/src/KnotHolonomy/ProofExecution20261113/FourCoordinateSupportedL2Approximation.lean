import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSupportedL2Approximation

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open Filter
open scoped ContDiff
open scoped MeasureTheory
open scoped Topology
open scoped Manifold

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private abbrev volume4 : Measure E4 := volume
local notation "L2Real" => Lp ℝ 2 volume4

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B322:{label}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private theorem compact_neighborhood_cutoff (K U : Set E4)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ J : Set E4, IsCompact J ∧ K ⊆ J ∧ J ⊆ U ∧
      ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ EqOn χ (fun _ => 1) K ∧
        (∀ x ∉ J, χ x = 0) ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨s, hs, hsCompact⟩ := hK.exists_isCompact_cthickening
  let δ := min r s
  have hδ : 0 < δ := lt_min hr hs
  let J := Metric.cthickening δ K
  have hJ : IsCompact J :=
    hsCompact.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right r s) K)
  have hKint : K ⊆ interior J :=
    (Metric.self_subset_thickening hδ K).trans
      (Metric.thickening_subset_interior_cthickening δ K)
  have hJU : J ⊆ U := (Metric.cthickening_mono (min_le_left r s) K).trans hrU
  obtain ⟨χ, hχOne, hχZero, hχRange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E4)) (n := ⊤) hK.isClosed hKint
  refine ⟨J, hJ, hKint.trans interior_subset, hJU, χ, χ.contMDiff.contDiff, ?_,
    hχZero, hχRange⟩
  exact fun x hx => hχOne.self_of_nhdsSet x hx

run_cmd recordBoundary "ACTUAL_COMPACT_NEIGHBORHOOD_AND_FIXED_SMOOTH_CUTOFF_END"

private theorem smooth_dense_approximation (f : L2Real) {η : ℝ} (hη : 0 < η) :
    ∃ (a : L2Real) (q : E4 → ℝ), ‖a - f‖ < η ∧
      (⇑a : E4 → ℝ) =ᵐ[volume4] q ∧ ContDiff ℝ ∞ q := by
  let S : Set L2Real := {a | ∃ q : E4 → ℝ,
    (⇑a : E4 → ℝ) =ᵐ[volume4] q ∧ HasCompactSupport q ∧ ContDiff ℝ ∞ q}
  have hS : Dense S := Lp.dense_hasCompactSupport_contDiff (p := 2) (by norm_num)
  obtain ⟨a, ⟨q, ha, _, hq⟩, hdist⟩ := (Metric.mem_closure_iff.1 (hS f)) η hη
  refine ⟨a, q, ?_, ha, hq⟩
  simpa only [dist_comm f a, dist_eq_norm] using hdist

private theorem cutoff_l2_contraction {K : Set E4} {f a : L2Real}
    {χ q g : E4 → ℝ} (hK : MeasurableSet K)
    (ha : (⇑a : E4 → ℝ) =ᵐ[volume4] q)
    (hf : (⇑f : E4 → ℝ) =ᵐ[volume4.restrict Kᶜ] 0)
    (hχOne : EqOn χ (fun _ => 1) K) (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hg : MemLp g 2 volume4) (hgχ : g = fun x => χ x * q x) :
    ‖hg.toLp g - f‖ ≤ ‖a - f‖ := by
  have hfOutside : ∀ᵐ x ∂volume4, x ∈ Kᶜ → f x = 0 :=
    (ae_restrict_iff' hK.compl).1 hf
  have hPoint : ∀ᵐ x ∂volume4,
      ‖(hg.toLp g - f) x‖ ≤ (1 : ℝ) * ‖(a - f) x‖ := by
    filter_upwards [Lp.coeFn_sub (hg.toLp g) f, Lp.coeFn_sub a f, hg.coeFn_toLp, ha,
      hfOutside] with x hxg hxa hxg' hxq hxf
    change (hg.toLp g - f) x = hg.toLp g x - f x at hxg
    change (a - f) x = a x - f x at hxa
    rw [hxg, hxa, hxg', hxq, hgχ, one_mul]
    have hχf : χ x * f x = f x := by
      by_cases hx : x ∈ K
      · rw [hχOne hx, one_mul]
      · rw [hxf hx, mul_zero]
    calc
      ‖χ x * q x - f x‖ = ‖χ x * (q x - f x)‖ := by rw [mul_sub, hχf]
      _ = χ x * ‖q x - f x‖ := by
        rw [norm_mul, Real.norm_of_nonneg (hχRange x).1]
      _ ≤ ‖q x - f x‖ := mul_le_of_le_one_left (norm_nonneg _) (hχRange x).2
  simpa only [one_mul] using Lp.norm_le_mul_norm_of_ae_le_mul hPoint

run_cmd recordBoundary "ACTUAL_DENSE_SMOOTH_AND_L2_CUTOFF_CONTRACTION_END"

private def compactMeasureFactor (J : Set E4) : ENNReal :=
  (volume4.restrict J) univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal)

private theorem compact_error_l1 {J : Set E4} (hJ : IsCompact J)
    {e : E4 → ℝ} (he : MemLp e 2 volume4)
    (hZero : e =ᵐ[volume4.restrict Jᶜ] (0 : E4 → ℝ)) :
    Integrable (fun x => |e x|) volume4 ∧
      (∫ x, |e x| ∂volume4) ≤ (eLpNorm e 2 volume4).toReal * (compactMeasureFactor J).toReal := by
  let ν := volume4.restrict J
  have hJm : MeasurableSet J := hJ.isClosed.measurableSet
  let : IsFiniteMeasure ν := ⟨by
    change (volume4.restrict J) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hJ.measure_lt_top⟩
  have heν : MemLp e 2 ν := he.mono_measure Measure.restrict_le_self
  have heOne : Integrable e ν :=
    memLp_one_iff_integrable.1 (heν.mono_exponent (by norm_num : (1 : ENNReal) ≤ 2))
  have heAbsJ : Integrable (fun x => |e x|) ν := by
    simpa only [Real.norm_eq_abs] using heOne.norm
  have hZeroAbs : (fun x => |e x|) =ᵐ[volume4.restrict Jᶜ] (0 : E4 → ℝ) := by
    filter_upwards [hZero] with x hx
    change e x = 0 at hx
    simp [hx]
  have hInt : Integrable (fun x => |e x|) volume4 := by
    have hComplement : Integrable (fun x => |e x|) (volume4.restrict Jᶜ) :=
      (integrable_zero E4 ℝ (volume4.restrict Jᶜ)).congr hZeroAbs.symm
    rw [← Measure.restrict_add_restrict_compl (μ := volume4) hJm]
    exact heAbsJ.add_measure hComplement
  have hIntegral : (∫ x, |e x| ∂volume4) = ∫ x, |e x| ∂ν := by
    have h := integral_add_compl hJm hInt
    have hComplement : (∫ x, |e x| ∂volume4.restrict Jᶜ) = 0 :=
      (integral_congr_ae hZeroAbs).trans (by simp)
    rw [hComplement, add_zero] at h
    exact h.symm
  have hLp : eLpNorm e 1 ν ≤ eLpNorm e 2 volume4 * compactMeasureFactor J := by
    calc
      eLpNorm e 1 ν ≤ eLpNorm e 2 ν * compactMeasureFactor J :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) heν.aestronglyMeasurable
      _ ≤ _ := mul_le_mul_left (eLpNorm_mono_measure e Measure.restrict_le_self) _
  have hFactor : compactMeasureFactor J ≠ ⊤ := by
    unfold compactMeasureFactor
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top ν univ)).ne
  have hIntNorm : (∫ x, |e x| ∂ν) = (eLpNorm e 1 ν).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm heν.aestronglyMeasurable]
    simpa only [Real.norm_eq_abs] using integral_norm_eq_lintegral_enorm heν.aestronglyMeasurable
  refine ⟨hInt, ?_⟩
  rw [hIntegral, hIntNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top he.eLpNorm_ne_top hFactor) hLp

run_cmd recordBoundary "ACTUAL_FINITE_MEASURE_L1_CONTROL_END"

theorem original_compact_support_local_smooth_l2_l1_density :
    let μ : Measure E4 := volume;
      let H := Lp ℝ 2 μ;
      ∀ (K U : Set E4), IsCompact K → IsOpen U → K ⊆ U →
      ∃ J : Set E4, IsCompact J ∧ K ⊆ J ∧ J ⊆ U ∧
        ∀ f : H, ((fun x : E4 => f x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
        ∀ ε : ℝ, 0 < ε →
          ∃ g : E4 → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ J ∧
            ∃ hg : MemLp g 2 μ,
              ‖hg.toLp g - f‖ < ε ∧
              Integrable (fun x : E4 => |g x - f x|) μ ∧
              (∫ x : E4, |g x - f x| ∂μ) < ε := by
  intro μ H K U hK hU hKU
  obtain ⟨J, hJ, hKJ, hJU, χ, hχ, hχOne, hχZero, hχRange⟩ :=
    compact_neighborhood_cutoff K U hK hU hKU
  refine ⟨J, hJ, hKJ, hJU, ?_⟩
  intro f hf ε hε
  let C := (compactMeasureFactor J).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hDen : 0 < 1 + C := by linarith
  have hη : 0 < ε / (1 + C) := div_pos hε hDen
  obtain ⟨a, q, ha, haq, hq⟩ := smooth_dense_approximation f hη
  let g := fun x : E4 => χ x * q x
  have hgs : ContDiff ℝ ∞ g := hχ.mul hq
  have hgZero : ∀ x ∉ J, g x = 0 := by
    intro x hx
    dsimp [g]
    rw [hχZero x hx, zero_mul]
  have hgSupp : tsupport g ⊆ J := by
    apply closure_minimal _ hJ.isClosed
    intro x hx
    by_contra h
    exact hx (hgZero x h)
  have hgc : HasCompactSupport g := hJ.of_isClosed_subset (isClosed_tsupport g) hgSupp
  have hg : MemLp g 2 volume4 := hgs.continuous.memLp_of_hasCompactSupport hgc
  have hL2 : ‖hg.toLp g - f‖ < ε / (1 + C) :=
    (cutoff_l2_contraction hK.isClosed.measurableSet haq hf hχOne hχRange hg rfl).trans_lt ha
  let e := fun x : E4 => g x - f x
  have he : MemLp e 2 volume4 := hg.sub (Lp.memLp f)
  have hfJ : (⇑f : E4 → ℝ) =ᵐ[volume4.restrict Jᶜ] 0 :=
    hf.filter_mono (ae_mono (Measure.restrict_mono (compl_subset_compl.mpr hKJ) le_rfl))
  have heZero : e =ᵐ[volume4.restrict Jᶜ] (0 : E4 → ℝ) := by
    filter_upwards [hfJ, ae_restrict_mem hJ.isClosed.measurableSet.compl] with x hx hxJ
    change f x = 0 at hx
    simp [e, hgZero x hxJ, hx]
  obtain ⟨hInt, hL1⟩ := compact_error_l1 hJ he heZero
  have hNorm : (eLpNorm e 2 volume4).toReal = ‖hg.toLp g - f‖ := by
    rw [Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (hg.toLp g) f, hg.coeFn_toLp] with x hsub hx
    change (hg.toLp g - f) x = hg.toLp g x - f x at hsub
    change g x - f x = (hg.toLp g - f) x
    rw [hsub, hx]
  have hProduct := (lt_div_iff₀ hDen).1 hL2
  have hMul : 0 ≤ ‖hg.toLp g - f‖ * C := mul_nonneg (norm_nonneg _) hC
  have hNormLt : ‖hg.toLp g - f‖ < ε := by nlinarith
  have hIntegralLt : (∫ x : E4, |g x - f x| ∂volume4) < ε := by
    rw [hNorm] at hL1
    exact hL1.trans_lt (by nlinarith [norm_nonneg (hg.toLp g - f)])
  exact ⟨g, hgs, hgc, hgSupp, hg, hNormLt, hInt, hIntegralLt⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_L2_AND_L1_APPROXIMATION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSupportedL2Approximation
