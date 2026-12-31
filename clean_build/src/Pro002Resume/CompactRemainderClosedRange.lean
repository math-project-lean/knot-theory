import Pro002Resume.CompactRemainderLeftParametrix
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

noncomputable section
open Set Function ContinuousLinearMap Topology Filter
open scoped BigOperators Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

namespace Pro002Resume.CompactRemainderClosedRange

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

-- Exact proof-body replay from the pinned OriginalASDParametrixGlobalGluing.
-- Only the two external visibility modifiers and the namespace are changed.
theorem finite_ker_of_left_compact (T : E →L[ℝ] F) (A : F →L[ℝ] E)
    (hK : IsCompactOperator (((ContinuousLinearMap.id ℝ E) - A.comp T) : E → E)) :
    FiniteDimensional ℝ T.ker := by
  let N := T.ker
  letI : CompleteSpace N := T.isClosed_ker.isComplete.completeSpace_coe
  let K := (ContinuousLinearMap.id ℝ E) - A.comp T
  have hc : IsCompactOperator (N.orthogonalProjectionOnto ∘ K ∘ N.subtypeL) :=
    (hK.comp_clm N.subtypeL).clm_comp N.orthogonalProjectionOnto
  have heq : (N.orthogonalProjectionOnto ∘ K ∘ N.subtypeL) = (id : N → N) := by
    funext x
    have hx : T (x : E) = 0 := x.property
    simp [K, hx]
  rw [heq] at hc
  exact FiniteDimensional.of_isCompactOperator_id hc


private theorem bounded_below_on_orthogonal (T : E →L[ℝ] F) (A : F →L[ℝ] E)
    (hK : IsCompactOperator (((ContinuousLinearMap.id ℝ E) - A.comp T) : E → E)) :
    ∃ c > 0, ∀ x : T.kerᗮ, c * ‖x‖ ≤ ‖T x‖ := by
  let X := T.kerᗮ
  let U : X →L[ℝ] F := T.comp X.subtypeL
  let K : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - A.comp T
  by_contra h
  push_neg at h
  have hsmall : ∀ ε > 0, ∃ x : X, ‖U x‖ < ε * ‖x‖ := by
    intro ε hε
    obtain ⟨x, hx⟩ := h ε hε
    exact ⟨x, hx⟩
  obtain ⟨C, hC⟩ := NormedField.exists_one_lt_norm ℝ
  have hshell : ∃ c > 0, ∀ ε > 0, ∃ x : X,
      ‖x‖ ≤ 1 ∧ c ≤ ‖x‖ ∧ ‖U x‖ < ε := by
    refine ⟨‖C‖⁻¹, by positivity, fun ε hε ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsmall ε hε
    have hx0 : x ≠ 0 := by aesop
    obtain ⟨η, hη, h₁, h₂, h₃⟩ := rescale_to_shell hC (ε := 1) (by simp) hx0
    refine ⟨η • x, h₁.le, by simpa using h₂, ?_⟩
    grw [map_smul, norm_smul, hx, mul_left_comm, ← norm_smul]
    linear_combination ε * h₁
  obtain ⟨c, hc0, hc⟩ := hshell
  obtain ⟨φ, hφanti, hφpos, hφ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hxexist (n : ℕ) : ∃ x : X, ‖x‖ ≤ 1 ∧ c ≤ ‖x‖ ∧ ‖U x‖ < φ n :=
    hc (φ n) (hφpos n)
  choose x hxupper hxlower hxbound using hxexist
  have hU : Tendsto (fun n ↦ U (x n)) atTop (𝓝 0) :=
    squeeze_zero_norm (by grind) hφ
  have hK' : IsCompactOperator (K : E → E) := hK
  obtain ⟨S, hS, hSimage⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := K.toLinearMap) hK' 1
  have hin (n : ℕ) : K (x n : E) ∈ S := by
    apply hSimage
    refine ⟨(x n : E), ?_, rfl⟩
    simpa using hxupper n
  obtain ⟨z, hzS, ψ, hψ, hz⟩ := hS.tendsto_subseq hin
  have hAx : Tendsto (fun n ↦ A (U (x (ψ n)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using A.continuous.continuousAt.tendsto.comp (hU.comp hψ.tendsto_atTop)
  have hxlim : Tendsto (fun n ↦ (x (ψ n) : E)) atTop (𝓝 z) := by
    have hh := hAx.add hz
    simpa [K, U, Function.comp_def] using hh
  have hzX : z ∈ X := T.ker.isClosed_orthogonal.mem_of_tendsto hxlim (Filter.Eventually.of_forall fun n ↦ (x (ψ n)).property)
  have hzT : T z = 0 := by
    apply tendsto_nhds_unique _ (hU.comp hψ.tendsto_atTop)
    simpa [U, Function.comp_def] using T.continuous.continuousAt.tendsto.comp hxlim
  have hz0 : z = 0 := by
    have hzker : z ∈ T.ker := hzT
    exact Submodule.disjoint_def.mp T.ker.orthogonal_disjoint z hzker hzX
  have hnorm : Tendsto (fun n ↦ ‖(x (ψ n) : E)‖) atTop (𝓝 0) := by
    simpa [hz0, Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hxlim
  have hevent := hnorm.eventually_lt_const hc0
  obtain ⟨n, hn⟩ := hevent.exists
  have := hxlower (ψ n)
  change ‖x (ψ n)‖ < c at hn
  linarith


theorem closed_range_of_left_compact (T : E →L[ℝ] F) (A : F →L[ℝ] E)
    (hK : IsCompactOperator (((ContinuousLinearMap.id ℝ E) - A.comp T) : E → E)) :
    IsClosed (T.range : Set F) := by
  let N := T.ker
  letI : CompleteSpace N := T.isClosed_ker.isComplete.completeSpace_coe
  let X := Nᗮ
  letI : CompleteSpace X := N.isClosed_orthogonal.isComplete.completeSpace_coe
  let U : X →L[ℝ] F := T.comp X.subtypeL
  obtain ⟨c, hc, hbound⟩ := bounded_below_on_orthogonal T A hK
  have hanti : ∃ C, AntilipschitzWith C U := by
    rw [antilipschitzWith_iff_exists_mul_le_norm]
    exact ⟨c, hc, hbound⟩
  obtain ⟨C, hC⟩ := hanti
  have hclosed : IsClosed (Set.range U) := hC.isClosed_range U.uniformContinuous
  have hrange : U.range = T.range := by
    change (T.toLinearMap.domRestrict X).range = T.toLinearMap.range
    apply LinearMap.range_domRestrict_eq_range_iff.mpr
    exact N.isCompl_orthogonal.symm.codisjoint
  rw [← hrange]
  exact hclosed



/-- A supplied compact-remainder estimate has the left Fredholm consequences.
No estimate for the original ASD map, right parametrix, or cokernel assertion
is part of this conditional theorem. -/
theorem compact_remainder_estimate_has_finite_kernel_and_closed_range
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (Q : E →L[ℝ] F) (K : E →L[ℝ] Z) (hK : IsCompactOperator K)
    (c : ℝ) (hc : 0 < c)
    (hEstimate : ∀ x : E, ‖x‖ ≤ c * (‖Q x‖ + ‖K x‖)) :
    FiniteDimensional ℝ Q.ker ∧ IsClosed (Q.range : Set F) := by
  obtain ⟨L, D, hD, hCompact⟩ :=
    CompactRemainderLeftParametrix.compact_remainder_estimate_supplies_a_bounded_left_parametrix
      Q K hK c hc hEstimate
  have hLeft : IsCompactOperator ((ContinuousLinearMap.id ℝ E - L.comp Q) : E → E) := by
    change IsCompactOperator ((ContinuousLinearMap.id ℝ E - L.comp Q) : E →L[ℝ] E)
    rw [hD]
    exact hCompact
  exact ⟨finite_ker_of_left_compact Q L hLeft, closed_range_of_left_compact Q L hLeft⟩

/-- The same compact difference preserves the left Fredholm conclusions.
In the production assembly the supplied C is the already constructed moving
Hessian difference; this lemma does not substitute a different perturbation. -/
theorem the_same_compact_difference_preserves_finite_kernel_and_closed_range
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (P0 Q : E →L[ℝ] F) (C : E →L[ℝ] F)
    (hDifference : Q - P0 = C) (hC : IsCompactOperator C)
    (K : E →L[ℝ] Z) (hK : IsCompactOperator K)
    (c : ℝ) (hc : 0 < c)
    (hEstimate : ∀ x : E, ‖x‖ ≤ c * (‖P0 x‖ + ‖K x‖)) :
    FiniteDimensional ℝ Q.ker ∧ IsClosed (Q.range : Set F) := by
  obtain ⟨L, D, hD, hCompact⟩ :=
    CompactRemainderLeftParametrix.compact_remainder_estimate_supplies_a_bounded_left_parametrix
      P0 K hK c hc hEstimate
  have hOld : IsCompactOperator ((ContinuousLinearMap.id ℝ E - L.comp P0) : E → E) := by
    change IsCompactOperator ((ContinuousLinearMap.id ℝ E - L.comp P0) : E →L[ℝ] E)
    rw [hD]
    exact hCompact
  have hIdentity : ContinuousLinearMap.id ℝ E - L.comp Q =
      (ContinuousLinearMap.id ℝ E - L.comp P0) - L.comp C := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : Q x - P0 x = C x := congrArg (fun T : E →L[ℝ] F => T x) hDifference
    change x - L (Q x) = (x - L (P0 x)) - L (C x)
    rw [← hx, map_sub]
    abel
  have hNew : IsCompactOperator ((ContinuousLinearMap.id ℝ E - L.comp Q) : E → E) := by
    change IsCompactOperator ((ContinuousLinearMap.id ℝ E - L.comp Q) : E →L[ℝ] E)
    rw [hIdentity]
    exact hOld.sub (hC.clm_comp L)
  exact ⟨finite_ker_of_left_compact Q L hNew, closed_range_of_left_compact Q L hNew⟩

end Pro002Resume.CompactRemainderClosedRange
