import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter
open scoped Topology MeasureTheory ContDiff ENNReal Manifold

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateSupportedL2L3Approximation

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B367:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2afb08cb0253_B367_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B367" then
    IO.FS.withFile "B367_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private abbrev μ : Measure E4 := volume
private abbrev L3Real := Lp ℝ 3 μ

private theorem compact_neighborhood_cutoff (K U : Set E4)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ J : Set E4, IsCompact J ∧ K ⊆ interior J ∧ J ⊆ U ∧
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
  exact ⟨J, hJ, hKint, hJU, χ, χ.contMDiff.contDiff,
    fun x hx => hχOne.self_of_nhdsSet x hx, hχZero, hχRange⟩

run_cmd recordBoundary "ORIGINAL_FIXED_COMPACT_NEIGHBORHOOD_AND_CUTOFF_END"

private theorem eLpNorm_restrict_of_ae_supported {J : Set E4} (hJ : MeasurableSet J)
    {f : E4 → ℝ} (hSupp : f =ᵐ[μ.restrict Jᶜ] (0 : E4 → ℝ)) (p : ENNReal) :
    eLpNorm f p μ = eLpNorm f p (μ.restrict J) := by
  have hOutside : ∀ᵐ x ∂μ, x ∈ Jᶜ → f x = 0 :=
    (ae_restrict_iff' hJ.compl).1 hSupp
  have hIndicator : J.indicator f =ᵐ[μ] f := by
    filter_upwards [hOutside] with x hx
    by_cases hMem : x ∈ J
    · exact indicator_of_mem hMem f
    · rw [indicator_of_notMem hMem f, hx hMem]
  exact (eLpNorm_congr_ae hIndicator.symm).trans (eLpNorm_indicator_eq_eLpNorm_restrict hJ)

private abbrev measureFactor (J : Set E4) : ENNReal :=
  ((μ.restrict J) univ) ^ (1 / 6 : ℝ)

private theorem measureFactor_ne_top {J : Set E4} (hJ : IsCompact J) :
    measureFactor J ≠ ⊤ := by
  have hMass : (μ.restrict J) univ ≠ ⊤ := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hJ.measure_lt_top.ne
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hMass

private theorem compact_support_l2_l3 {J : Set E4} (hJ : IsCompact J) {f : E4 → ℝ}
    (hf : MemLp f 3 μ) (hSupp : f =ᵐ[μ.restrict Jᶜ] (0 : E4 → ℝ)) :
    MemLp f 2 μ ∧ eLpNorm f 2 μ ≤ eLpNorm f 3 μ * measureFactor J := by
  let ν := μ.restrict J
  let : IsFiniteMeasure ν := ⟨by
    change (μ.restrict J) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hJ.measure_lt_top⟩
  have hJm := hJ.isClosed.measurableSet
  have hf3 : MemLp f 3 ν := hf.mono_measure Measure.restrict_le_self
  have hf2 : MemLp f 2 ν := hf3.mono_exponent (by norm_num)
  have hComparison : eLpNorm f 2 ν ≤ eLpNorm f 3 ν * measureFactor J := by
    have hExp : 1 / (2 : ENNReal).toReal - 1 / (3 : ENNReal).toReal = (1 / 6 : ℝ) := by
      norm_num
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (p := 2) (q := 3) (by norm_num) hf3.aestronglyMeasurable
    rw [hExp] at h
    exact h
  have h2 := eLpNorm_restrict_of_ae_supported hJm hSupp 2
  have h3 := eLpNorm_restrict_of_ae_supported hJm hSupp 3
  constructor
  · exact memLp_iff.mpr (h2.trans_lt hf2.eLpNorm_lt_top)
  · rw [h2, h3]
    exact hComparison

run_cmd recordBoundary "ACTUAL_SUPPORTED_L2_L3_RESTRICTION_AND_HOLDER_END"


private theorem smooth_l3_approximation {f : E4 → ℝ} (hf : MemLp f 3 μ) {η : ℝ} (hη : 0 < η) :
    ∃ q : E4 → ℝ, ContDiff ℝ ∞ q ∧
      eLpNorm (fun x : E4 => q x - f x) 3 μ < ENNReal.ofReal η := by
  let : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  let F : L3Real := hf.toLp f
  let candidates : Set L3Real := {a | ∃ q : E4 → ℝ,
    (⇑a : E4 → ℝ) =ᵐ[μ] q ∧ HasCompactSupport q ∧ ContDiff ℝ ∞ q}
  have hDense : Dense candidates := Lp.dense_hasCompactSupport_contDiff (p := 3) (by norm_num)
  obtain ⟨a, ⟨q, ha, _, hq⟩, hDist⟩ := (Metric.mem_closure_iff.1 (hDense F)) η hη
  have hNorm : ‖a - F‖ < η := by
    simpa only [dist_comm F a, dist_eq_norm] using hDist
  have hAE : (fun x : E4 => q x - f x) =ᵐ[μ] fun x : E4 => (a - F) x := by
    filter_upwards [ha, hf.coeFn_toLp, Lp.coeFn_sub a F] with x hqval hfval hsub
    change a x = q x at hqval
    change F x = f x at hfval
    change (a - F) x = a x - F x at hsub
    rw [hsub, hqval, hfval]
  refine ⟨q, hq, ?_⟩
  rw [eLpNorm_congr_ae hAE, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (a - F)),
    ← Lp.norm_def (a - F)]
  exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr hNorm

private theorem cutoff_error_le {K : Set E4} (hK : MeasurableSet K) {f q χ : E4 → ℝ}
    (hf : f =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) (hχOne : EqOn χ (fun _ => 1) K)
    (hχRange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (he : AEStronglyMeasurable (fun x : E4 => χ x * q x - f x) μ) :
    eLpNorm (fun x : E4 => χ x * q x - f x) 3 μ ≤ eLpNorm (fun x : E4 => q x - f x) 3 μ := by
  apply eLpNorm_mono_ae he
  have hOutside : ∀ᵐ x ∂μ, x ∈ Kᶜ → f x = 0 :=
    (ae_restrict_iff' hK.compl).1 hf
  filter_upwards [hOutside] with x hx
  have hχf : χ x * f x = f x := by
    by_cases hMem : x ∈ K
    · rw [hχOne hMem, one_mul]
    · rw [hx hMem, mul_zero]
  calc
    ‖χ x * q x - f x‖ = ‖χ x * (q x - f x)‖ := by rw [mul_sub, hχf]
    _ = χ x * ‖q x - f x‖ := by rw [norm_mul, Real.norm_of_nonneg (hχRange x).1]
    _ ≤ ‖q x - f x‖ := mul_le_of_le_one_left (norm_nonneg _) (hχRange x).2

run_cmd recordBoundary "ACTUAL_L3_SMOOTH_DENSITY_AND_CUTOFF_CONTRACTION_END"

private theorem simultaneous_tolerance {J : Set E4} (hJ : IsCompact J)
    {e : E4 → ℝ} (he3 : MemLp e 3 μ) (heSupp : e =ᵐ[μ.restrict Jᶜ] (0 : E4 → ℝ))
    {ε : ℝ} (hε : 0 < ε)
    (hSmall : eLpNorm e 3 μ < ENNReal.ofReal (ε / (1 + (measureFactor J).toReal))) :
    eLpNorm e 2 μ < ENNReal.ofReal ε ∧ eLpNorm e 3 μ < ENNReal.ofReal ε := by
  obtain ⟨he2, hComp⟩ := compact_support_l2_l3 hJ he3 heSupp
  let C := (measureFactor J).toReal
  let E := (eLpNorm e 3 μ).toReal
  have hDen : 0 < 1 + C := by positivity
  have hη : 0 < ε / (1 + C) := div_pos hε hDen
  have hReal : E < ε / (1 + C) := by
    rw [← ENNReal.ofReal_toReal he3.eLpNorm_ne_top] at hSmall
    exact (ENNReal.ofReal_lt_ofReal_iff hη).mp hSmall
  have hExpanded : E + E * C < ε := by
    have hProduct := (lt_div_iff₀ hDen).mp hReal
    simpa only [mul_add, mul_one] using hProduct
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hE3Real : E < ε :=
    (le_add_of_nonneg_right (mul_nonneg hE hC)).trans_lt hExpanded
  have hE2Real : (eLpNorm e 2 μ).toReal < ε := calc
    _ ≤ (eLpNorm e 3 μ * measureFactor J).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top he3.eLpNorm_ne_top (measureFactor_ne_top hJ)) hComp
    _ = E * C := ENNReal.toReal_mul
    _ ≤ E + E * C := le_add_of_nonneg_left hE
    _ < _ := hExpanded
  constructor
  · rw [← ENNReal.ofReal_toReal he2.eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hE2Real
  · rw [← ENNReal.ofReal_toReal he3.eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hE3Real

run_cmd recordBoundary "ACTUAL_COMMON_TOLERANCE_IN_BOTH_NORMS_END"

theorem original_compact_source_joint_smooth_l2_l3_density :
    let μ : Measure E4 := volume;
      ∀ (K U : Set E4), IsCompact K → IsOpen U → K ⊆ U →
        ∃ J : Set E4, IsCompact J ∧ K ⊆ interior J ∧ J ⊆ U ∧
          ∀ f : E4 → ℝ, MemLp f 3 μ →
            (f =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
            MemLp f 2 μ ∧
            ∀ ε : ℝ, 0 < ε →
              ∃ g : E4 → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ J ∧
                MemLp g 2 μ ∧ MemLp g 3 μ ∧
                eLpNorm (fun x : E4 => g x - f x) 2 μ < ENNReal.ofReal ε ∧
                eLpNorm (fun x : E4 => g x - f x) 3 μ < ENNReal.ofReal ε := by
  intro μ K U hK hU hKU
  obtain ⟨J, hJ, hKint, hJU, χ, hχ, hχOne, hχZero, hχRange⟩ :=
    compact_neighborhood_cutoff K U hK hU hKU
  refine ⟨J, hJ, hKint, hJU, ?_⟩
  intro f hf hSupp
  have hKJ : K ⊆ J := hKint.trans interior_subset
  have hfJ : f =ᵐ[μ.restrict Jᶜ] (0 : E4 → ℝ) :=
    hSupp.filter_mono (ae_mono (Measure.restrict_mono (compl_subset_compl.mpr hKJ) le_rfl))
  refine ⟨(compact_support_l2_l3 hJ hf hfJ).1, ?_⟩
  intro ε hε
  let η := ε / (1 + (measureFactor J).toReal)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨q, hq, hApprox⟩ := smooth_l3_approximation hf hη
  let g := fun x : E4 => χ x * q x
  have hgs : ContDiff ℝ ∞ g := hχ.mul hq
  have hgZero (x : E4) (hx : x ∉ J) : g x = 0 := by
    simp only [g, hχZero x hx, zero_mul]
  have hgSupp : tsupport g ⊆ J := by
    apply closure_minimal _ hJ.isClosed
    intro x hx
    by_contra hxJ
    exact hx (hgZero x hxJ)
  have hgc : HasCompactSupport g := hJ.of_isClosed_subset (isClosed_tsupport g) hgSupp
  have hg2 : MemLp g 2 μ := hgs.continuous.memLp_of_hasCompactSupport hgc
  have hg3 : MemLp g 3 μ := hgs.continuous.memLp_of_hasCompactSupport hgc
  let e := fun x : E4 => g x - f x
  have he3 : MemLp e 3 μ := hg3.sub hf
  have heSupp : e =ᵐ[μ.restrict Jᶜ] (0 : E4 → ℝ) := by
    filter_upwards [hfJ, ae_restrict_mem hJ.isClosed.measurableSet.compl] with x hx hxJ
    change f x = 0 at hx
    simp only [e, hgZero x hxJ, hx, sub_zero, Pi.zero_apply]
  have hSmall : eLpNorm e 3 μ < ENNReal.ofReal η :=
    (cutoff_error_le hK.isClosed.measurableSet hSupp hχOne hχRange he3.aestronglyMeasurable).trans_lt hApprox
  exact ⟨g, hgs, hgc, hgSupp, hg2, hg3, simultaneous_tolerance hJ he3 heSupp hε hSmall⟩

run_cmd recordBoundary "ORIGINAL_WHOLE_JOINT_L2_L3_DENSITY_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateSupportedL2L3Approximation
