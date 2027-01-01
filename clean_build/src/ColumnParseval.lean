import HSPair
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace BigOperators InnerProductSpace

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Knot036.ShortIndex

variable {α ι H K : Type*} [MeasurableSpace α] [Countable ι]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

theorem column_parseval (μ : Measure α) (e : HilbertBasis ι ℝ H) (A : H →L[ℝ] K)
    (v : α → H) (hv : AEStronglyMeasurable v μ) (hi : Integrable (fun p => ‖v p‖ ^ 2) μ)
    (hread : ∀ i, ‖A (e i)‖ ^ 2 = ∫ p, ⟪v p, e i⟫_ℝ ^ 2 ∂μ) :
    HasSum (fun i => ‖A (e i)‖ ^ 2) (∫ p, ‖v p‖ ^ 2 ∂μ) := by
  classical
  let q (i : ι) (p : α) : ℝ := ⟪v p, e i⟫_ℝ ^ 2
  have hNonneg (i : ι) (p : α) : 0 ≤ q i p := sq_nonneg _
  have hParseval (p : α) : HasSum (fun i => q i p) (‖v p‖ ^ 2) := coeff_sq e (v p)
  have hPartial (s : Finset ι) (p : α) : (∑ i ∈ s, q i p) ≤ ‖v p‖ ^ 2 := by
    calc
      _ ≤ ∑' i, q i p := (hParseval p).summable.sum_le_tsum s (fun i _ => hNonneg i p)
      _ = _ := (hParseval p).tsum_eq
  have hIntegrable (i : ι) : Integrable (q i) μ := by
    have hc : Continuous (fun z : H => ⟪z, e i⟫_ℝ) := continuous_id.inner continuous_const
    refine hi.mono' ((hc.pow 2).comp_aestronglyMeasurable hv) (ae_of_all μ fun p => ?_)
    rw [Real.norm_of_nonneg (hNonneg i p)]
    simpa only [Finset.sum_singleton] using hPartial ({i} : Finset ι) p
  have hSummable : Summable (fun i => ∫ p, q i p ∂μ) := by
    refine summable_of_sum_le (c := ∫ p, ‖v p‖ ^ 2 ∂μ) (fun i => integral_nonneg (hNonneg i)) ?_
    intro s
    rw [← integral_finsetSum s (fun i _ => hIntegrable i)]
    exact integral_mono (integrable_finsetSum s (fun i _ => hIntegrable i)) hi (hPartial s)
  have hNormIntegral : (fun i => ∫ p, ‖q i p‖ ∂μ) = (fun i => ∫ p, q i p ∂μ) := by
    funext i
    exact integral_congr_ae (ae_of_all μ fun p => Real.norm_of_nonneg (hNonneg i p))
  have hSum := hasSum_integral_of_summable_integral_norm hIntegrable (hNormIntegral.symm ▸ hSummable)
  have hIntegral : (∫ p, ∑' i, q i p ∂μ) = ∫ p, ‖v p‖ ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all μ fun p => (hParseval p).tsum_eq)
  have hColumns : (fun i => ‖A (e i)‖ ^ 2) = (fun i => ∫ p, q i p ∂μ) := funext hread
  rw [hColumns, ← hIntegral]
  exact hSum

theorem hs_of_columns (μ : Measure α) (e : HilbertBasis ι ℝ H) (A : H →L[ℝ] K)
    (v : α → H) (hv : AEStronglyMeasurable v μ) (hi : Integrable (fun p => ‖v p‖ ^ 2) μ)
    (hread : ∀ i, ‖A (e i)‖ ^ 2 = ∫ p, ⟪v p, e i⟫_ℝ ^ 2 ∂μ)
    (a : ℝ) (ha : 0 ≤ a) (hb : (∫ p, ‖v p‖ ^ 2 ∂μ) ≤ a ^ 2) :
    HSBound e A a := by
  have hColumns := column_parseval μ e A v hv hi hread
  exact ⟨ha, hColumns.summable, hColumns.tsum_eq.trans_le hb⟩

#print axioms column_parseval
#print axioms hs_of_columns

end Knot036.ShortIndex

end
