import KnotHolonomy.ProofExecution20261113.OriginalRegularLocusHasCountablyManySignedChangeOfVariablesPieces
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13700000
set_option synthInstance.maxHeartbeats 510000
set_option maxRecDepth 10000
open KnotHolonomy.ProofExecution20261113.OriginalRegularLocusHasCountablyManySignedChangeOfVariablesPieces
set_option maxHeartbeats 19800000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedJacobianPushesForwardToAnIntegrableIntegerMultiplicity

theorem each_smooth_map_of_open_three_charts_with_integrable_signed_jacobian_reads_a_single_integrable_integer_multiplicity :
  let E := Fin 3 → ℝ
    ∀ (O : Set E) (F : E → E), IsOpen O → ContDiffOn ℝ ∞ F O →
    let J := fun x => (fderiv ℝ F x).det
    IntegrableOn J O →
    ∀ (V : Set E), IsOpen V → MapsTo F O V →
    ∃ f : E → ℝ, Integrable f ∧
      (∀ᵐ y, ∃ n : ℤ, f y = (n : ℝ)) ∧ (∀ y ∉ V, f y = 0) ∧
      ∀ φ : E → ℝ, Continuous φ → (∃ C : ℝ, ∀ y, |φ y| ≤ C) →
        (∫ x in O, J x * φ (F x)) = ∫ y, f y * φ y := by
  classical
  intro E O F hO hF J hJ V _hV hFV
  obtain ⟨P, s, hdisj, hcover, hP⟩ :=
    the_whole_regular_locus_in_one_euclidean_chart_splits_into_countably_many_disjoint_injective_signed_jacobian_pieces
      O F hO hF
  let Q := fun n => F '' P n
  have hm (n : ℕ) : MeasurableSet (P n) := (hP n).1
  have hQ (n : ℕ) : MeasurableSet (Q n) := (hP n).2.2.2.1
  have hs (n : ℕ) : s n = 1 ∨ s n = -1 := (hP n).2.2.2.2.1
  have hsub : (⋃ n, P n) ⊆ O := iUnion_subset fun n => (hP n).2.1
  have hvol : (∑' n, volume (Q n)) ≠ ⊤ := by
    have he (n : ℕ) : volume (Q n) = ∫⁻ x in P n, ‖J x‖ₑ := by
      simp only [Real.enorm_eq_ofReal_abs]
      exact (hP n).2.2.2.2.2.2.1
    rw [tsum_congr he, ← lintegral_iUnion hm hdisj]
    exact (hJ.mono_set hsub).hasFiniteIntegral.ne
  let g : ℕ → E → ℝ := fun n => (Q n).indicator (fun _ => s n)
  let f : E → ℝ := fun y => ∑' n, g n y
  have hg (n : ℕ) : Measurable (g n) := measurable_const.indicator (hQ n)
  have hnorm (n : ℕ) : (∫⁻ y, ‖g n y‖ₑ) = volume (Q n) := by
    have he : (fun y => ‖g n y‖ₑ) = (Q n).indicator (1 : E → ℝ≥0∞) := by
      funext y
      by_cases hy : y ∈ Q n
      · rcases hs n with h | h <;> simp [g, hy, h]
      · simp [g, hy]
    rw [he, lintegral_indicator_one (hQ n)]
  have hfi : Integrable f := by
    refine ⟨(Measurable.tsum hg).aestronglyMeasurable, ?_⟩
    change (∫⁻ y, ‖∑' n, g n y‖ₑ) < ⊤
    calc
      _ ≤ ∫⁻ y, ∑' n, ‖g n y‖ₑ := lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
      _ = ∑' n, volume (Q n) := by
        rw [lintegral_tsum (fun n => (hg n).enorm.aemeasurable), tsum_congr hnorm]
      _ < ⊤ := lt_top_iff_ne_top.mpr hvol
  refine ⟨f, hfi, ?_, ?_, ?_⟩
  · have hsign (n : ℕ) : ∃ k : ℤ, s n = (k : ℝ) := by
      rcases hs n with h | h
      · exact ⟨1, by simpa using h⟩
      · exact ⟨-1, by simpa using h⟩
    choose k hk using hsign
    filter_upwards [ae_finite_setOfPred_mem hvol] with y hy
    refine ⟨∑ n ∈ hy.toFinset, k n, ?_⟩
    unfold f
    rw [tsum_eq_sum (s := hy.toFinset), Int.cast_sum]
    · refine Finset.sum_congr rfl ?_
      intro n hn
      have hn' : y ∈ Q n := hy.mem_toFinset.mp hn
      exact (indicator_of_mem hn' (fun _ => s n)).trans (hk n)
    · intro n hn
      have hn' : y ∉ Q n := fun h => hn (hy.mem_toFinset.mpr h)
      exact indicator_of_notMem hn' _
  · intro y hy
    have hz (n : ℕ) : g n y = 0 := by
      apply indicator_of_notMem
      rintro ⟨x, hx, rfl⟩
      exact hy (hFV ((hP n).2.1 hx))
    simp [f, hz]
  intro φ hφ hb
  obtain ⟨C, hC⟩ := hb
  let w : ℕ → E → ℝ := fun n y => g n y * φ y
  have hw (n : ℕ) : AEStronglyMeasurable (w n) volume :=
    ((hg n).mul hφ.measurable).aestronglyMeasurable
  have hwfin : (∑' n, ∫⁻ y, ‖w n y‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hvol (show ENNReal.ofReal C ≠ ⊤ by simp)) ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← hnorm n, ← lintegral_mul_const _ (hg n).enorm]
    apply lintegral_mono
    intro y
    change ‖g n y * φ y‖ₑ ≤ ‖g n y‖ₑ * ENNReal.ofReal C
    rw [enorm_mul, Real.enorm_eq_ofReal_abs (φ y)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hC y)) _
  have ht : IntegrableOn (fun x => J x * φ (F x)) O := by
    exact Integrable.mul_bdd (c := C) (g := fun x => φ (F x)) hJ
      ((hφ.comp_continuousOn hF.continuousOn).aestronglyMeasurable hO.measurableSet)
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC (F x))
  calc
    _ = ∫ x in ⋃ n, P n, J x * φ (F x) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO.measurableSet hsub
      intro x hx
      have hj : J x = 0 := by
        by_contra hn
        apply hx.2
        rw [hcover]
        exact ⟨hx.1, hn⟩
      rw [hj, zero_mul]
    _ = ∑' n, ∫ x in P n, J x * φ (F x) := integral_iUnion hm hdisj (ht.mono_set hsub)
    _ = ∑' n, ∫ y, w n y := by
      apply tsum_congr
      intro n
      have he : w n = (Q n).indicator (fun y => s n * φ y) := by
        funext y
        by_cases hy : y ∈ Q n <;> simp [w, g, hy]
      rw [he, integral_indicator (hQ n), integral_const_mul]
      exact (hP n).2.2.2.2.2.2.2 φ
    _ = ∫ y, ∑' n, w n y := (integral_tsum hw hwfin).symm
    _ = ∫ y, f y * φ y := by simp only [w, f, tsum_mul_right]

end KnotHolonomy.ProofExecution20261113.OriginalSignedJacobianPushesForwardToAnIntegrableIntegerMultiplicity
