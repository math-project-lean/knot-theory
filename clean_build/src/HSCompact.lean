import HSOperator
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group

noncomputable section

open ContinuousLinearMap
open scoped RealInnerProductSpace BigOperators InnerProductSpace

namespace Knot036.ShortIndex

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

theorem HSBound.compact {ι H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {e : HilbertBasis ι ℝ H} {A : H →L[ℝ] K} {a : ℝ} (h : HSBound e A a) :
    IsCompactOperator A := by
  classical
  let C : Set (H →L[ℝ] K) := {T | IsCompactOperator T}
  have hC : IsClosed C := isClosed_setOf_isCompactOperator
  change A ∈ C
  refine hC.closure_subset (Metric.mem_closure_iff.mpr ?_)
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  let f : ι → ℝ := fun i => ‖A (e i)‖ ^ 2
  have hf : Summable f := h.2.1
  obtain ⟨s, hs⟩ := hf.tsum_vanishing (Iio_mem_nhds (pow_pos hhalf 2))
  let U : Set ι := (s : Set ι)ᶜ
  have htail : (∑' i : U, f i) < (ε / 2) ^ 2 := by
    exact hs U (Set.disjoint_left.mpr (fun _ hi hj => hi hj))
  let T (i : ι) : ℝ →L[ℝ] K := (ContinuousLinearMap.id ℝ ℝ).smulRight (A (e i))
  let R (i : ι) : H →L[ℝ] K := (T i).comp (innerSL ℝ (e i))
  let B : H →L[ℝ] K := ∑ i ∈ s, R i
  have hB : B ∈ C := by
    change (∑ i ∈ s, R i) ∈ compactOperator (RingHom.id ℝ) H K
    apply (compactOperator (RingHom.id ℝ) H K).sum_mem
    intro i _
    exact (isCompactOperator_of_locallyCompactSpace_rng (T i)).comp_clm (innerSL ℝ (e i))
  have hBapply (i : ι) : B (e i) = if i ∈ s then A (e i) else 0 := by
    have hdiag : ⟪e i, e i⟫_ℝ = 1 := by
      simpa using (orthonormal_iff_ite.mp e.orthonormal) i i
    simp only [B, sum_apply, R, T, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply]
    calc
      _ = if i ∈ s then ⟪e i, e i⟫_ℝ • A (e i) else 0 :=
        Finset.sum_eq_ite i (fun j _ hji => by rw [e.orthonormal.inner_eq_zero hji, zero_smul])
      _ = _ := by rw [hdiag, one_smul]
  have hterm (i : ι) : ‖(A - B) (e i)‖ ^ 2 = U.indicator f i := by
    rw [ContinuousLinearMap.sub_apply, hBapply]
    by_cases hi : i ∈ s
    · have hiU : i ∉ U := fun hu => hu hi
      rw [if_pos hi, Set.indicator_of_notMem hiU]
      simp
    · have hiU : i ∈ U := hi
      rw [if_neg hi, Set.indicator_of_mem hiU]
      simp [f]
  have herror : HSBound e (A - B) (ε / 2) := by
    refine ⟨hhalf.le, (hf.indicator U).congr (fun i => (hterm i).symm), ?_⟩
    calc
      _ = ∑' i, U.indicator f i := tsum_congr hterm
      _ = ∑' i : U, f i := (tsum_subtype U f).symm
      _ ≤ (ε / 2) ^ 2 := htail.le
  refine ⟨B, hB, ?_⟩
  rw [dist_eq_norm]
  exact (HSBound.opNorm herror).trans_lt (half_lt_self hε)

#print axioms HSBound.compact

end Knot036.ShortIndex
end
