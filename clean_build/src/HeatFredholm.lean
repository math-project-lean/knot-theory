import HeatControl
import CompactEstimate
import HSCompact

/-! On the closed piece the same short-time data give Fredholmness.
A singular estimate on the first derivative is enough at the source,
and the second-order term pairs to zero on the target annihilator. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
open Filter Topology Set
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap
variable {ι κ H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {T M t : ℝ}

open Function
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

theorem from_compact_reads
    (D : W →L[ℝ] K) (L : W →L[ℝ] H) (R : K →L[ℝ] K)
    (hL : IsCompactOperator L) (hR : IsCompactOperator R)
    (ha : ∀ x, ‖x‖ ≤ 2 * (‖D x‖ + ‖L x‖))
    (hb : ∀ y ∈ D.rangeᗮ, ‖y‖ ≤ 2 * ‖R y‖) :
    D.IsFredholm := by
  obtain ⟨hk,hc⟩ := compact_estimate D L hL 2 (by norm_num) ha
  letI : CompleteSpace D.range := hc.completeSpace_coe
  letI : CompleteSpace D.ker := D.isClosed_ker.completeSpace_coe
  letI : CompleteSpace D.rangeᗮ := D.range.isClosed_orthogonal.completeSpace_coe
  letI : FiniteDimensional ℝ D.rangeᗮ :=
    finite_of_compact_lower (R.comp D.rangeᗮ.subtypeL) (hR.comp_clm _) 2 (by norm_num)
      (fun y => hb y y.property)
  have he : (K ⧸ D.range) ≃ₗ[ℝ] D.rangeᗮ :=
    D.range.quotientEquivOfIsCompl _ D.range.isCompl_orthogonal
  refine ⟨?_,hc,hk,FiniteDimensional.of_injective he.toLinearMap he.injective,
    D.ker.isTopCompl_orthogonal.closedComplemented⟩
  change IsQuotientMap D.rangeRestrict
  have hsurj : Surjective D.rangeRestrict := D.toLinearMap.surjective_rangeRestrict
  exact (D.rangeRestrict.isOpenMap hsurj).isQuotientMap D.rangeRestrict.continuous hsurj

theorem heat_fredholm (J : W →L[ℝ] H) (D : W →L[ℝ] K)
    (hg : ∀ w, ‖w‖ ≤ ‖J w‖ + ‖D w‖)
    {A : Approximation H} {B : Approximation K}
    {e : HilbertBasis ι ℝ H} {f : HilbertBasis κ ℝ K}
    (P : GreenPair A B) (hA : Bounds A e T M) (hB : Bounds B f T M)
    (hP : CrossBounds P e T M) (hT : 0 < T)
    (hsrc : ∀ s ∈ Ioc 0 T, ∀ x w, ⟪A.L s x,J w⟫_ℝ = ⟪P.X s x,D w⟫_ℝ)
    (htgt : ∀ s ∈ Ioc 0 T, ∀ y, B.L s y ∈ D.range) :
    D.IsFredholm := by
  obtain ⟨t,ht,h1,hsmall⟩ := choose_time hT hA.nonneg
  refine from_compact_reads D ((A.U t).comp J) (B.U t)
    ((hA.size t ht).compact.comp_clm _) (hB.size t ht).compact ?_ ?_
  · intro w
    have h : ‖J w‖ ≤ 2 * ‖A.U t (J w)‖ + ‖D w‖ := by
      refine heat_control hA ht h1 hsmall (J w) _ (norm_nonneg _) ?_
      intro s hs
      have hi : s ∈ Ioc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
      rw [hsrc s hi]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((P.X s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hP.source s hi) (norm_nonneg _)))
        (norm_nonneg _))
    change ‖w‖ ≤ 2 * (‖D w‖ + ‖A.U t (J w)‖)
    linarith only [h,hg w]
  intro y hy
  have h := heat_control hB ht h1 hsmall y 0 le_rfl (by
    intro s hs
    have he := hy (B.L s y) (htgt s ⟨hs.1,hs.2.trans ht.2⟩ y)
    rw [he,abs_zero,mul_zero])
  simpa only [add_zero] using h

#print axioms from_compact_reads
#print axioms heat_fredholm
end Knot036.ShortIndex
end
