import HSPair
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Topology.Sequences

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000

open Set Filter Topology
open scoped InnerProductSpace

namespace Knot036.ShortIndex

theorem finite_of_compact_lower {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →L[ℝ] Z) (hL : IsCompactOperator L) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, ‖x‖ ≤ C * ‖L x‖) : FiniteDimensional ℝ X := by
  have hAnti : AntilipschitzWith ⟨C,hC⟩ L := L.antilipschitz_of_bound h
  obtain ⟨K,hK,hImage⟩ := hL.image_closedBall_subset_compact (f := L.toLinearMap) 1
  apply FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one
  apply ((hAnti.isClosedEmbedding L.uniformContinuous).isCompact_preimage hK).of_isClosed_subset
    Metric.isClosed_closedBall
  intro x hx
  exact hImage ⟨x,hx,rfl⟩

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem lower_on_orthogonal (D : X →L[ℝ] Y) (L : X →L[ℝ] Z)
    (hL : IsCompactOperator L) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, ‖x‖ ≤ C * (‖D x‖ + ‖L x‖)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : D.kerᗮ, c * ‖x‖ ≤ ‖D (x : X)‖ := by
  let T : X →L[ℝ] Y × Z := D.prod L
  have hAnti : AntilipschitzWith ⟨2*C,mul_nonneg (by norm_num) hC⟩ T :=
    T.antilipschitz_of_bound (by
      intro x
      have h₁ : ‖D x‖ ≤ ‖T x‖ := by simp [T, Prod.norm_def]
      have h₂ : ‖L x‖ ≤ ‖T x‖ := by simp [T, Prod.norm_def]
      calc
        ‖x‖ ≤ C * (‖D x‖ + ‖L x‖) := h x
        _ ≤ C * (‖T x‖ + ‖T x‖) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC
        _ = (2*C) * ‖T x‖ := by ring)
  by_contra hFail
  have hSmall (ε : ℝ) (hε : 0 < ε) : ∃ x : D.kerᗮ, ‖D (x : X)‖ < ε * ‖x‖ := by
    by_contra hb
    exact hFail ⟨ε,hε,fun x => le_of_not_gt (fun hx => hb ⟨x,hx⟩)⟩
  have hNormalize (ε : ℝ) (hε : 0 < ε) :
      ∃ x : D.kerᗮ, ‖x‖ = 1 ∧ ‖D (x : X)‖ < ε := by
    obtain ⟨x,hx⟩ := hSmall ε hε
    have hx0 : x ≠ 0 := by
      intro he
      subst x
      simpa using hx
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hinv : 0 < ‖x‖⁻¹ := inv_pos.mpr hnorm
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv, inv_mul_cancel₀ hnorm.ne']
    · change ‖D (‖x‖⁻¹ • (x : X))‖ < ε
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
      exact (mul_lt_mul_of_pos_left hx hinv).trans_eq (by
        rw [mul_left_comm ‖x‖⁻¹ ε, inv_mul_cancel₀ hnorm.ne', mul_one])
  obtain ⟨ε,_,hεPos,hεLim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose x hxUnit hxD using fun n => hNormalize (ε n) (hεPos n)
  have hDZero : Tendsto (fun n => D (x n : X)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hxD n).le) hεLim
  obtain ⟨K,hK,hImage⟩ := hL.image_closedBall_subset_compact (f := L.toLinearMap) 1
  have hImageSeq (n : ℕ) : L (x n : X) ∈ K := by
    refine hImage ⟨(x n : X), ?_, rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hxUnit n).le
  obtain ⟨z,_,φ,hφ,hLlim⟩ := hK.tendsto_subseq hImageSeq
  have hTlim : Tendsto (fun n => T (x (φ n) : X)) atTop (𝓝 (0,z)) := by
    simpa [T, Function.comp_def] using (hDZero.comp hφ.tendsto_atTop).prodMk_nhds hLlim
  have hClosed : IsClosed (Set.range T) := hAnti.isClosed_range T.uniformContinuous
  have hIn : (0,z) ∈ Set.range T :=
    hClosed.mem_of_tendsto hTlim (Eventually.of_forall (fun n => ⟨(x (φ n) : X),rfl⟩))
  obtain ⟨y,hy⟩ := hIn
  have hyLim : Tendsto (fun n => (x (φ n) : X)) atTop (𝓝 y) := by
    apply (hAnti.isInducing T.continuous).tendsto_nhds_iff.mpr
    simpa [Function.comp_def, hy] using hTlim
  have hyOrth : y ∈ D.kerᗮ :=
    D.ker.isClosed_orthogonal.mem_of_tendsto hyLim (Eventually.of_forall (fun n => (x (φ n)).property))
  have hyKer : y ∈ D.ker := by
    change D y = 0
    simpa [T] using congrArg Prod.fst hy
  have hyZero : y = 0 := Submodule.disjoint_def.mp D.ker.orthogonal_disjoint y hyKer hyOrth
  have hNormLim : Tendsto (fun n => ‖(x (φ n) : X)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def, hyZero] using continuous_norm.continuousAt.tendsto.comp hyLim
  obtain ⟨n,hn⟩ := (hNormLim.eventually_lt_const zero_lt_one).exists
  exact (not_lt_of_ge (hxUnit (φ n)).ge) hn

theorem compact_estimate
    (D : X →L[ℝ] Y) (L : X →L[ℝ] Z) (hL : IsCompactOperator L)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ x, ‖x‖ ≤ C * (‖D x‖ + ‖L x‖)) :
    FiniteDimensional ℝ D.ker ∧ IsClosed (Set.range D) := by
  let N := D.ker
  letI : CompleteSpace N := D.isClosed_ker.isComplete.completeSpace_coe
  constructor
  · let J : N →L[ℝ] Z := L.comp N.subtypeL
    refine finite_of_compact_lower J (hL.comp_clm N.subtypeL) C hC ?_
    intro x
    have hx : D (x : X) = 0 := x.property
    change ‖(x : X)‖ ≤ C * ‖L (x : X)‖
    simpa only [hx, norm_zero, zero_add] using h (x : X)
  · let W := Nᗮ
    letI : CompleteSpace W := N.isClosed_orthogonal.isComplete.completeSpace_coe
    let U : W →L[ℝ] Y := D.comp W.subtypeL
    obtain ⟨c,hc,hLower⟩ := lower_on_orthogonal D L hL C hC h
    have hAnti : ∃ K, AntilipschitzWith K U := by
      rw [antilipschitzWith_iff_exists_mul_le_norm]
      exact ⟨c,hc,hLower⟩
    obtain ⟨K,hK⟩ := hAnti
    have hClosed : IsClosed (Set.range U) := hK.isClosed_range U.uniformContinuous
    have hRange : U.range = D.range := by
      change (D.toLinearMap.domRestrict W).range = D.toLinearMap.range
      apply LinearMap.range_domRestrict_eq_range_iff.mpr
      exact N.isCompl_orthogonal.symm.codisjoint
    change IsClosed (D.range : Set Y)
    rw [← hRange]
    exact hClosed

#print axioms finite_of_compact_lower
#print axioms compact_estimate

end Knot036.ShortIndex
end
