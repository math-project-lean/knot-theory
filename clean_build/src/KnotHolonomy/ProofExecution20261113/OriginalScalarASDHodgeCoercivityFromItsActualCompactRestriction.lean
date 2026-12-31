import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section

open Set Filter
open scoped _root_.Topology InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarASDHodgeCoercivityFromItsActualCompactRestriction

universe u v w z

def ExpectedScalarHodgeCoercivityAndInverse : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : Type v) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (Y : Type w) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : Type z) [NormedAddCommGroup K] [NormedSpace ℝ K],
  ∀ (J : H →L[ℝ] L) (D : H →L[ℝ] Y) (restriction : H →L[ℝ] K) (E C : ℝ),
    0 < E → 0 < C →
    IsCompactOperator (fun h : H => restriction h) →
    (∀ h, D h = 0 → h = 0) →
    (∀ h, ‖h‖ ^ 2 ≤ E * (‖D h‖ ^ 2 + ‖J h‖ ^ 2)) →
    (∀ h, ‖J h‖ ^ 2 ≤ C * (‖D h‖ ^ 2 + ‖restriction h‖ ^ 2)) →
    ∃ c : ℝ, 0 < c ∧
      (∀ h, c * ‖h‖ ^ 2 ≤ ‖D h‖ ^ 2) ∧
      ∃ solve : L →L[ℝ] H,
        ‖solve‖ ≤ ‖J‖ / c ∧
        (∀ f h, ⟪D (solve f), D h⟫_ℝ = ⟪f, J h⟫_ℝ) ∧
        ∀ f u, (∀ h, ⟪D u, D h⟫_ℝ = ⟪f, J h⟫_ℝ) ↔ u = solve f

open InnerProductSpace

private theorem coercive_of_compact_restriction
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {L : Type v} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    {Y : Type w} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {K : Type z} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (J : H →L[ℝ] L) (D : H →L[ℝ] Y) (restriction : H →L[ℝ] K)
    (E C : ℝ) (hEpos : 0 < E)
    (hcompact : IsCompactOperator (fun h : H => restriction h))
    (hzero : ∀ h, D h = 0 → h = 0)
    (hE : ∀ h, ‖h‖ ^ 2 ≤ E * (‖D h‖ ^ 2 + ‖J h‖ ^ 2))
    (hC : ∀ h, ‖J h‖ ^ 2 ≤ C * (‖D h‖ ^ 2 + ‖restriction h‖ ^ 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ h, c * ‖h‖ ^ 2 ≤ ‖D h‖ ^ 2 := by
  classical
  by_contra hcoercive
  have bad (ε : ℝ) (hε : 0 < ε) : ∃ x : H, ‖x‖ = 1 ∧ ‖D x‖ ^ 2 < ε := by
    have failure : ∃ x : H, ‖D x‖ ^ 2 < ε * ‖x‖ ^ 2 := by
      by_contra! lower
      exact hcoercive ⟨ε, hε, lower⟩
    obtain ⟨x, hx⟩ := failure
    have hx0 : x ≠ 0 := by
      intro eq
      simp [eq] at hx
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
      exact inv_mul_cancel₀ hn.ne'
    · calc
        ‖D (‖x‖⁻¹ • x)‖ ^ 2 = (‖x‖⁻¹) ^ 2 * ‖D x‖ ^ 2 := by
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
            mul_pow]
        _ < (‖x‖⁻¹) ^ 2 * (ε * ‖x‖ ^ 2) :=
          mul_lt_mul_of_pos_left hx (sq_pos_of_pos (inv_pos.mpr hn))
        _ = ε := by field_simp
  have rate_pos (n : ℕ) : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  choose x hxUnit hxD using
    (fun n : ℕ => bad (((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) (sq_pos_of_pos (rate_pos n)))
  have D_tends_zero : Tendsto (fun n => D (x n)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact ((sq_lt_sq₀ (norm_nonneg _) (rate_pos n).le).mp (hxD n)).le
  obtain ⟨S, hS, hsubset⟩ :=
    IsCompactOperator.image_closedBall_subset_compact
      (f := restriction.toLinearMap) hcompact 1
  have hmem (n : ℕ) : restriction (x n) ∈ S :=
    hsubset ⟨x n, by simp [Metric.mem_closedBall, dist_zero_right, hxUnit n], rfl⟩
  obtain ⟨a, _, φ, hφ, hrestriction⟩ := hS.tendsto_subseq hmem
  let y : ℕ → H := x ∘ φ
  have hD : Tendsto (fun n => D (y n)) atTop (𝓝 0) :=
    D_tends_zero.comp hφ.tendsto_atTop
  have hR : Tendsto (fun n => restriction (y n)) atTop (𝓝 a) := hrestriction
  have first_tends : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.mpr fun n => eventually_atTop.mpr ⟨(n, 0), fun _ hp => hp.1⟩
  have second_tends : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.mpr fun n => eventually_atTop.mpr ⟨(0, n), fun _ hp => hp.2⟩
  have Ddiff : Tendsto
      (fun p : ℕ × ℕ => ‖D (y p.1) - D (y p.2)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((hD.comp first_tends).sub (hD.comp second_tends)).norm
  have Rdiff : Tendsto
      (fun p : ℕ × ℕ => ‖restriction (y p.1) - restriction (y p.2)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((hR.comp first_tends).sub (hR.comp second_tends)).norm
  let bound (p : ℕ × ℕ) : ℝ :=
    E * (‖D (y p.1) - D (y p.2)‖ ^ 2 +
      C * (‖D (y p.1) - D (y p.2)‖ ^ 2 +
        ‖restriction (y p.1) - restriction (y p.2)‖ ^ 2))
  have bound_tends_zero : Tendsto bound atTop (𝓝 0) := by
    simpa [bound] using
      ((Ddiff.pow 2).add (((Ddiff.pow 2).add (Rdiff.pow 2)).const_mul C)).const_mul E
  have estimate (i j : ℕ) : ‖y i - y j‖ ^ 2 ≤ bound (i, j) := by
    have step := (hE (y i - y j)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (hC (y i - y j))) hEpos.le)
    simpa only [bound, map_sub] using step
  have hy : CauchySeq y := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨⟨N, M⟩, hNM⟩ :=
      eventually_atTop.mp ((tendsto_order.mp bound_tends_zero).2 (ε ^ 2) (sq_pos_of_pos hε))
    refine ⟨max N M, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    exact (estimate i j).trans_lt
      (hNM (i, j) ⟨(le_max_left N M).trans hi, (le_max_right N M).trans hj⟩)
  obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hy
  have D_at_limit : Tendsto (fun n => D (y n)) atTop (𝓝 (D y₀)) :=
    (D.continuous.continuousAt.tendsto).comp hy₀
  have hy₀zero : y₀ = 0 := hzero y₀ (tendsto_nhds_unique D_at_limit hD)
  have norm_y : (fun n => ‖y n‖) = fun _ : ℕ => (1 : ℝ) :=
    funext fun n => hxUnit (φ n)
  have norm_at_limit := hy₀.norm
  rw [norm_y] at norm_at_limit
  have norm_y₀ : ‖y₀‖ = (1 : ℝ) :=
    tendsto_nhds_unique norm_at_limit tendsto_const_nhds
  simp [hy₀zero] at norm_y₀

theorem the_same_scalar_hodge_graph_has_its_coercive_weak_inverse :
    ExpectedScalarHodgeCoercivityAndInverse.{u, v, w, z} := by
  intro H _ _ _ L _ _ Y _ _ K _ _ J D restriction E C hEpos _hCpos hcompact hzero hE hC
  obtain ⟨c, hc, hcoercive⟩ :=
    coercive_of_compact_restriction J D restriction E C hEpos hcompact hzero hE hC

  let B : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ (E := Y)).bilinearComp D D
  have hB : IsCoercive B := by
    refine ⟨c, hc, fun h => ?_⟩
    change c * ‖h‖ * ‖h‖ ≤ ⟪D h, D h⟫_ℝ
    simpa only [real_inner_self_eq_norm_sq, pow_two, mul_assoc] using hcoercive h
  let A : H ≃L[ℝ] H := hB.continuousLinearEquivOfBilin
  let rhsForm : L →L[ℝ] H →L[ℝ] ℝ :=
    (innerSL ℝ (E := L)).bilinearComp (ContinuousLinearMap.id ℝ L) J
  let rhs : L →L[ℝ] H :=
    (toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp rhsForm
  let solve : L →L[ℝ] H := A.symm.toContinuousLinearMap.comp rhs

  have rhs_eval (f : L) (h : H) : ⟪rhs f, h⟫_ℝ = ⟪f, J h⟫_ℝ :=
    toDual_symm_apply
  have A_solve (f : L) : A (solve f) = rhs f := A.apply_symm_apply (rhs f)
  have weak (f : L) (h : H) : ⟪D (solve f), D h⟫_ℝ = ⟪f, J h⟫_ℝ := by
    calc
      ⟪D (solve f), D h⟫_ℝ = B (solve f) h := rfl
      _ = ⟪A (solve f), h⟫_ℝ := (hB.continuousLinearEquivOfBilin_apply _ _).symm
      _ = ⟪rhs f, h⟫_ℝ := by rw [A_solve]
      _ = ⟪f, J h⟫_ℝ := rhs_eval f h

  refine ⟨c, hc, hcoercive, solve, ?_, weak, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg J) hc.le) ?_
    intro f
    by_cases hzero_norm : ‖solve f‖ = 0
    · rw [hzero_norm]
      exact mul_nonneg (div_nonneg (norm_nonneg J) hc.le) (norm_nonneg f)
    have hpositive : 0 < ‖solve f‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero_norm)
    have estimate : c * ‖solve f‖ * ‖solve f‖ ≤ (‖J‖ * ‖f‖) * ‖solve f‖ := by
      calc
        _ = c * ‖solve f‖ ^ 2 := by rw [pow_two, mul_assoc]
        _ ≤ ‖D (solve f)‖ ^ 2 := hcoercive (solve f)
        _ = ⟪D (solve f), D (solve f)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪f, J (solve f)⟫_ℝ := weak f (solve f)
        _ ≤ ‖f‖ * ‖J (solve f)‖ := real_inner_le_norm _ _
        _ ≤ ‖f‖ * (‖J‖ * ‖solve f‖) :=
          mul_le_mul_of_nonneg_left (J.le_opNorm _) (norm_nonneg _)
        _ = _ := by ring
    have hbound := (mul_le_mul_iff_left₀ hpositive).mp estimate
    calc
      ‖solve f‖ ≤ (‖J‖ * ‖f‖) / c :=
        (le_div_iff₀ hc).mpr (by simpa only [mul_comm ‖solve f‖ c] using hbound)
      _ = (‖J‖ / c) * ‖f‖ := by ring
  · intro f u₀
    constructor
    · intro hu
      have Riesz : rhs f = A u₀ :=
        hB.unique_continuousLinearEquivOfBilin (fun h => (rhs_eval f h).trans (hu h).symm)
      apply A.injective
      exact Riesz.symm.trans (A_solve f).symm
    · rintro rfl
      exact weak f

end KnotHolonomy.ProofExecution20261113.OriginalScalarASDHodgeCoercivityFromItsActualCompactRestriction
