import KnotHolonomy.ProofExecution20261113.OriginalTheCompactComplexFourRowHasACommonStrongFirstSmoothCore
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators NNReal
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets
open OriginalTheCompactComplexFourRowHasACommonStrongFirstSmoothCore

namespace KnotHolonomy.ProofExecution20261113.OriginalACompactFirstWeakComplexRowHasAnActualFourthMomentBound

private abbrev direction (u : E4 → C4) (i : Fin 4) (x : E4) :=
  fderiv ℝ u x (S4StereographicMetric.basis i)

private abbrev bound : ℝ≥0∞ :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E4) 2

private theorem bound_finite : bound ≠ (⊤ : ℝ≥0∞) := ENNReal.coe_ne_top

private theorem operator_estimate (L : E4 →L[ℝ] C4) :
    ‖L‖ ≤ ∑ i, ‖L (S4StereographicMetric.basis i)‖ := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  have hx : ∑ i : Fin 4, x i • S4StereographicMetric.basis i = x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      S4StereographicMetric.basis] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
  calc
    ‖L x‖ = ‖∑ i : Fin 4, x i • L (S4StereographicMetric.basis i)‖ := by
      conv_lhs => rw [← hx, map_sum]
      simp only [map_smul]
    _ ≤ ∑ i : Fin 4, ‖x i • L (S4StereographicMetric.basis i)‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)

private theorem direction_mem {u : E4 → C4}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (i : Fin 4) :
    MemLp (direction u i) 2 volume := by
  have hs : ContDiff ℝ ∞ (direction u i) :=
    (ContinuousLinearMap.apply ℝ C4 (S4StereographicMetric.basis i)).contDiff.comp
      (hu.fderiv_right (by simp))
  exact hs.continuous.memLp_of_hasCompactSupport
    (hc.fderiv_apply (𝕜 := ℝ) (S4StereographicMetric.basis i))

private theorem smooth_estimate {u : E4 → C4}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    eLpNorm u 4 volume ≤ bound * ∑ i, eLpNorm (direction u i) 2 volume := by
  have h1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hG : eLpNorm u 4 volume ≤ bound * eLpNorm (fderiv ℝ u) 2 volume := by
    apply eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure E4)
      h1 hc (p := 2) (p' := 4)
    · norm_num
    · simp [E4, S4StereographicMetric.E4]
    · norm_num [E4, S4StereographicMetric.E4, finrank_euclideanSpace_fin]
  let g : Fin 4 → E4 → ℝ := fun i x => ‖direction u i x‖
  refine hG.trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ bound))
  calc
    eLpNorm (fderiv ℝ u) 2 volume ≤ eLpNorm (∑ i, g i) 2 volume := by
      refine eLpNorm_mono (h1.continuous_fderiv one_ne_zero).aestronglyMeasurable ?_
      intro x
      rw [Finset.sum_apply, Real.norm_eq_abs]
      exact (operator_estimate (fderiv ℝ u x)).trans (le_abs_self _)
    _ ≤ ∑ i, eLpNorm (g i) 2 volume := eLpNorm_sum_le (by norm_num)
    _ = _ := Finset.sum_congr rfl fun i _ =>
      eLpNorm_norm (direction u i) (direction_mem hu hc i).aestronglyMeasurable

private theorem norm_convergence {f : ℕ → E4 → C4} {g : E4 → C4}
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume)
    (ht : Tendsto (fun n => eLpNorm (f n - g) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 volume) atTop (𝓝 (eLpNorm g 2 volume)) := by
  have hn := ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr ht).norm
  simp only [Lp.norm_toLp] at hn
  exact (ENNReal.tendsto_toReal_iff (fun n => (hf n).eLpNorm_ne_top)
    hg.eLpNorm_ne_top).mp hn

private theorem transfer {u : ℕ → E4 → C4} {v : E4 → C4} {J : Fin 4 → E4 → C4}
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hc : ∀ n, HasCompactSupport (u n))
    (hv : MemLp v 2 volume) (hJ : ∀ i, MemLp (J i) 2 volume)
    (ht : Tendsto (fun n => eLpNorm (u n - v) 2 volume) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun n => eLpNorm (direction (u n) i - J i) 2 volume)
      atTop (𝓝 0)) :
    eLpNorm v 4 volume ≤ bound * ∑ i, eLpNorm (J i) 2 volume := by
  obtain ⟨σ, hσ, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ht).exists_seq_tendsto_ae
  have hsum : Tendsto (fun n => ∑ i, eLpNorm (direction (u n) i) 2 volume)
      atTop (𝓝 (∑ i, eLpNorm (J i) 2 volume)) :=
    tendsto_finsetSum Finset.univ fun i _ =>
      norm_convergence (fun n => direction_mem (hu n) (hc n) i) (hJ i) (hd i)
  have hlim := (ENNReal.Tendsto.const_mul hsum (Or.inr bound_finite)).comp hσ.tendsto_atTop
  calc
    eLpNorm v 4 volume ≤ atTop.liminf (fun n => eLpNorm (u (σ n)) 4 volume) :=
      Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n => u (σ n))
        (fun n => (hu (σ n)).continuous.aestronglyMeasurable) v hv.aestronglyMeasurable hae
    _ ≤ atTop.liminf (fun n => bound * ∑ i, eLpNorm (direction (u (σ n)) i) 2 volume) :=
      liminf_le_liminf (Eventually.of_forall fun n => smooth_estimate (hu (σ n)) (hc (σ n)))
    _ = _ := hlim.liminf_eq

theorem the_compact_first_weak_complex_row_has_a_uniform_fourth_moment_bound :
∃ C : ℝ, 0 ≤ C ∧
∀ (x₀ : E4) (R : ℝ), 0 < R →
  Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ K : Set E4, IsCompact K → K ⊆ Metric.ball x₀ R →
  ∀ (v : E4 → C4) (J : Fin 4 → E4 → C4),
    Function.support v ⊆ K → MemLp v 2 volume →
    (∀ i, Function.support (J i) ⊆ K) → (∀ i, MemLp (J i) 2 volume) →
    (∀ i, firstWeakJet v (J i) i) →
    MemLp v 4 volume ∧
    (eLpNorm v 4 volume).toReal ≤ C * ∑ i, (eLpNorm (J i) 2 volume).toReal := by
  refine ⟨bound.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro x₀ R hR hbox K hK hKB v J hvK hv hJK hJ hw
  obtain ⟨u, hu, ht, hd⟩ :=
    the_compact_complex_four_row_has_a_common_strong_first_smooth_core
      x₀ R hR hbox K hK hKB v J hvK hv hJK hJ hw
  have hle := transfer (u := u) (fun n => (hu n).1) (fun n => (hu n).2.1) hv hJ ht hd
  have hs : ∀ i ∈ Finset.univ, eLpNorm (J i) 2 volume ≠ (⊤ : ℝ≥0∞) :=
    fun i _ => (hJ i).eLpNorm_ne_top
  have hfin := ENNReal.mul_ne_top bound_finite (ENNReal.sum_ne_top.mpr hs)
  refine ⟨hle.trans_lt (lt_top_iff_ne_top.mpr hfin), ?_⟩
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_sum hs] using ENNReal.toReal_mono hfin hle

private theorem checkedExpected :
  ∃ C : ℝ, 0 ≤ C ∧
∀ (x₀ : E4) (R : ℝ), 0 < R →
  Metric.closedBall x₀ R ⊆ {x : E4 | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
  ∀ K : Set E4, IsCompact K → K ⊆ Metric.ball x₀ R →
  ∀ (v : E4 → C4) (J : Fin 4 → E4 → C4),
    Function.support v ⊆ K → MemLp v 2 volume →
    (∀ i, Function.support (J i) ⊆ K) → (∀ i, MemLp (J i) 2 volume) →
    (∀ i, firstWeakJet v (J i) i) →
    MemLp v 4 volume ∧
    (eLpNorm v 4 volume).toReal ≤ C * ∑ i, (eLpNorm (J i) 2 volume).toReal := the_compact_first_weak_complex_row_has_a_uniform_fourth_moment_bound

end KnotHolonomy.ProofExecution20261113.OriginalACompactFirstWeakComplexRowHasAnActualFourthMomentBound
