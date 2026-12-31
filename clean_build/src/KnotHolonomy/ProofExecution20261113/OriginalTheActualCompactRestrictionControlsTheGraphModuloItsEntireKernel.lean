import KnotHolonomy.ProofExecution20261113.OriginalScalarASDHodgeCoercivityFromItsActualCompactRestriction
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section
open Set
open scoped InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCompactRestrictionControlsTheGraphModuloItsEntireKernel

universe u

section

variable {H L Y K : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup K] [NormedSpace ℝ K]

private theorem compact_on_kernel [CompleteSpace H]
    (D : H →L[ℝ] Y) (restriction : H →L[ℝ] K) (B : ℝ) (hB : 0 < B)
    (hc : IsCompactOperator (fun h : H => restriction h))
    (hb : ∀ k, D k = 0 → ‖k‖ ^ 2 ≤ B * ‖restriction k‖ ^ 2) :
    FiniteDimensional ℝ D.ker := by
  let : CompleteSpace D.ker := D.isClosed_ker.isComplete.completeSpace_coe
  let R := restriction.comp D.ker.subtypeL
  have hR : IsCompactOperator (R : D.ker → K) := hc.comp_clm D.ker.subtypeL
  have ha : AntilipschitzWith ⟨Real.sqrt B, Real.sqrt_nonneg B⟩ R := by
    apply R.antilipschitz_of_bound
    intro k
    change ‖(k : H)‖ ≤ Real.sqrt B * ‖restriction (k : H)‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hB.le]
    exact hb k k.property
  obtain ⟨S, hS, hsub⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := R.toLinearMap) hR 1
  apply FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one
  apply ((ha.isClosedEmbedding R.uniformContinuous).isCompact_preimage hS).of_isClosed_subset
    Metric.isClosed_closedBall
  intro k hk
  exact hsub ⟨k, hk, rfl⟩

private theorem closed_image_of_complement_bound [CompleteSpace H]
    (D : H →L[ℝ] Y) (c : ℝ) (hc : 0 < c)
    (hb : ∀ x : D.kerᗮ, c * ‖x‖ ^ 2 ≤ ‖D (x : H)‖ ^ 2) :
    IsClosed (D.range : Set Y) := by
  let : CompleteSpace D.ker := D.isClosed_ker.isComplete.completeSpace_coe
  let X := D.kerᗮ
  let : CompleteSpace X := D.ker.isClosed_orthogonal.isComplete.completeSpace_coe
  let T := D.comp X.subtypeL
  have hanti : ∃ b, AntilipschitzWith b T := by
    rw [antilipschitzWith_iff_exists_mul_le_norm]
    refine ⟨Real.sqrt c, Real.sqrt_pos.mpr hc, ?_⟩
    intro x
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hc.le]
    exact hb x
  obtain ⟨b, hb'⟩ := hanti
  have hrange : T.range = D.range := by
    change (D.toLinearMap.domRestrict X).range = D.toLinearMap.range
    rw [LinearMap.range_domRestrict, Submodule.map_eq_range_iff]
    exact D.ker.isCompl_orthogonal.symm.codisjoint
  rw [← hrange]
  exact hb'.isClosed_range T.uniformContinuous

private theorem solve_bound_on_subspace
    (X : Submodule ℝ H) (J : H →L[ℝ] L) (s : L →L[ℝ] X)
    (c : ℝ) (hc : 0 < c)
    (hs : ‖s‖ ≤ ‖J.comp X.subtypeL‖ / c) :
    ‖X.subtypeL.comp s‖ ≤ ‖J‖ / c := by
  have hJ : ‖J.comp X.subtypeL‖ ≤ ‖J‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg J)
    intro x
    exact J.le_opNorm (x : H)
  have hbound := hs.trans (div_le_div_of_nonneg_right hJ hc.le)
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg J) hc.le)
  intro f
  exact (s.le_opNorm f).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg f))

end

theorem the_actual_compact_restriction_controls_the_graph_modulo_its_entire_kernel :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : Type u) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : Type u) [NormedAddCommGroup K] [NormedSpace ℝ K]
    (J : H →L[ℝ] L) (D : H →L[ℝ] Y) (restriction : H →L[ℝ] K) (E C : ℝ),
    0 < E → 0 < C →
    IsCompactOperator (fun h : H => restriction h) →
    (∀ h, ‖h‖ ^ 2 ≤ E * (‖D h‖ ^ 2 + ‖J h‖ ^ 2)) →
    (∀ h, ‖J h‖ ^ 2 ≤ C * (‖D h‖ ^ 2 + ‖restriction h‖ ^ 2)) →
    ∃ (P : H →L[ℝ] H) (c : ℝ) (solve : L →L[ℝ] H),
      FiniteDimensional ℝ D.ker ∧ IsClosed (D.range : Set Y) ∧
      (∀ x, D (P x) = 0) ∧
      (∀ x, P x = x ↔ D x = 0) ∧
      (∀ x, P (P x) = P x) ∧
      (∀ x k, D k = 0 → ⟪x - P x, k⟫_ℝ = 0) ∧
      (∀ x, D (x - P x) = D x) ∧
      0 < c ∧
      (∀ x, c * ‖x - P x‖ ^ 2 ≤ ‖D x‖ ^ 2) ∧
      (∀ x y, c * ‖(x - P x) - (y - P y)‖ ^ 2 ≤ ‖D x - D y‖ ^ 2) ∧
      ‖solve‖ ≤ ‖J‖ / c ∧
      (∀ f, P (solve f) = 0) ∧
      (∀ f k, D k = 0 → ⟪solve f, k⟫_ℝ = 0) ∧
      (∀ f x, ⟪D (solve f), D x⟫_ℝ = ⟪f, J (x - P x)⟫_ℝ) ∧
      ‖P‖ ≤ 1 ∧ P.range = D.ker ∧ P.ker = D.kerᗮ ∧
      (∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) ∧
      (∀ x, ‖x‖ ^ 2 = ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2) ∧
      (∀ x y, D x = D y ↔ x - P x = y - P y) ∧
      (∀ x y, D x = D y → J x = J y → x = y) ∧
      (∀ x y, D x = D y → restriction x = restriction y → x = y) ∧
      ∀ f u, (∀ x, ⟪D u, D x⟫_ℝ = ⟪f, J (x - P x)⟫_ℝ) ↔ u - P u = solve f := by
  intro H _ _ _ L _ _ Y _ _ K _ _ J D restriction E C hEpos hCpos hcompact hE hC
  have hK (k : H) (hk : D k = 0) :
      ‖k‖ ^ 2 ≤ E * C * ‖restriction k‖ ^ 2 := by
    have h₁ : ‖k‖ ^ 2 ≤ E * ‖J k‖ ^ 2 := by
      simpa only [hk, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] using hE k
    have h₂ : ‖J k‖ ^ 2 ≤ C * ‖restriction k‖ ^ 2 := by
      simpa only [hk, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] using hC k
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hEpos.le)
  have hfinite := compact_on_kernel D restriction (E * C) (mul_pos hEpos hCpos) hcompact hK
  let : CompleteSpace D.ker := D.isClosed_ker.isComplete.completeSpace_coe
  let X := D.kerᗮ
  let : CompleteSpace X := D.ker.isClosed_orthogonal.isComplete.completeSpace_coe
  let i : X →L[ℝ] H := X.subtypeL
  let T := D.comp i
  let J₀ := J.comp i
  let R := restriction.comp i
  have hR : IsCompactOperator (fun x : X => R x) := hcompact.comp_clm i
  have hzero (x : X) (hx : T x = 0) : x = 0 := by
    apply Subtype.ext
    exact Submodule.disjoint_def.mp D.ker.orthogonal_disjoint (x : H) hx x.property
  have hE₀ (x : X) : ‖x‖ ^ 2 ≤ E * (‖T x‖ ^ 2 + ‖J₀ x‖ ^ 2) := hE (i x)
  have hC₀ (x : X) : ‖J₀ x‖ ^ 2 ≤ C * (‖T x‖ ^ 2 + ‖R x‖ ^ 2) := hC (i x)
  obtain ⟨c, hc, hcoercive, s, hs, hw, hu⟩ :=
    OriginalScalarASDHodgeCoercivityFromItsActualCompactRestriction.the_same_scalar_hodge_graph_has_its_coercive_weak_inverse.{u, u, u, u}
      X L Y K J₀ T R E C hEpos hCpos hR hzero hE₀ hC₀
  have hclosed := closed_image_of_complement_bound D c hc hcoercive
  let P : H →L[ℝ] H := D.ker.starProjection
  let solve := i.comp s
  have hP (x : H) : D (P x) = 0 := D.ker.starProjection_apply_mem x
  have hfix (x : H) : P x = x ↔ D x = 0 :=
    Submodule.starProjection_eq_self_iff (K := D.ker)
  have hidem (x : H) : P (P x) = P x := (hfix _).mpr (hP x)
  have hperp (x k : H) (hk : D k = 0) : ⟪x - P x, k⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero (K := D.ker) x k hk
  have hproj (x : H) : D (x - P x) = D x := by rw [map_sub, hP, sub_zero]
  let q (x : H) : X := ⟨x - P x, Submodule.sub_starProjection_mem_orthogonal (K := D.ker) x⟩
  have hT (x : H) : T (q x) = D x := hproj x
  have hbound (x : H) : c * ‖x - P x‖ ^ 2 ≤ ‖D x‖ ^ 2 := by
    have h := hcoercive (q x)
    rw [hT] at h
    exact h
  have hdiff (x y : H) :
      c * ‖(x - P x) - (y - P y)‖ ^ 2 ≤ ‖D x - D y‖ ^ 2 := by
    have h := hcoercive (q x - q y)
    rw [map_sub, hT, hT] at h
    exact h
  have hker : P.ker = X := D.ker.ker_starProjection
  have hsol (f : L) : solve f ∈ X := (s f).property
  have hnull (f : L) : P (solve f) = 0 := by
    change solve f ∈ P.ker
    rw [hker]
    exact hsol f
  have horth (f : L) (k : H) (hk : D k = 0) : ⟪solve f, k⟫_ℝ = 0 :=
    (D.ker.mem_orthogonal' (solve f)).mp (hsol f) k hk
  have hweak (f : L) (x : H) : ⟪D (solve f), D x⟫_ℝ = ⟪f, J (x - P x)⟫_ℝ := by
    have h := hw f (q x)
    rw [hT] at h
    exact h
  have hequiv (x y : H) : D x = D y ↔ x - P x = y - P y := by
    constructor
    · intro hxy
      have he : T (q x - q y) = 0 := by rw [map_sub, hT, hT, hxy, sub_self]
      have he' := sub_eq_zero.mp (hzero _ he)
      exact congrArg i he'
    · intro hxy
      exact (hproj x).symm.trans ((congrArg D hxy).trans (hproj y))
  have hsplit (x : H) : ‖x‖ ^ 2 = ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2 := by
    calc
      _ = ‖x - P x + P x‖ ^ 2 := by rw [sub_add_cancel]
      _ = _ := by
        simpa only [hperp x (P x) (hP x), mul_zero, add_zero] using
          norm_add_sq_real (x - P x) (P x)
  have hJinj (x y : H) (hxy : D x = D y) (hJ : J x = J y) : x = y := by
    have h : ‖x - y‖ ^ 2 ≤ 0 := by
      simpa [map_sub, hxy, hJ] using hE (x - y)
    apply sub_eq_zero.mp
    exact norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq (by simpa using h) (le_refl 0))
      (norm_nonneg _))
  have hRinj (x y : H) (hxy : D x = D y) (hr : restriction x = restriction y) : x = y := by
    have hd : D (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h : ‖x - y‖ ^ 2 ≤ 0 := by
      simpa [map_sub, hr] using hK (x - y) hd
    apply sub_eq_zero.mp
    exact norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq (by simpa using h) (le_refl 0))
      (norm_nonneg _))
  refine ⟨P, c, solve, hfinite, hclosed, hP, hfix, hidem, hperp, hproj, hc, hbound, hdiff,
    solve_bound_on_subspace X J s c hc hs, hnull, horth, hweak, D.ker.starProjection_norm_le,
    D.ker.range_starProjection, hker, D.ker.inner_starProjection_left_eq_right,
    hsplit, hequiv, hJinj, hRinj, ?_⟩
  intro f u
  constructor
  · intro h
    have hq : q u = s f := by
      apply (hu f (q u)).mp
      intro x
      have hx : P (i x) = 0 := by
        change i x ∈ P.ker
        rw [hker]
        exact x.property
      rw [hT]
      have hx' := h (i x)
      rw [hx, sub_zero] at hx'
      exact hx'
    exact congrArg i hq
  · intro h x
    rw [← hproj u, h]
    exact hweak f x

private theorem checkedExpected :
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : Type u) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (Y : Type u) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : Type u) [NormedAddCommGroup K] [NormedSpace ℝ K]
    (J : H →L[ℝ] L) (D : H →L[ℝ] Y) (restriction : H →L[ℝ] K) (E C : ℝ),
    0 < E → 0 < C →
    IsCompactOperator (fun h : H => restriction h) →
    (∀ h, ‖h‖ ^ 2 ≤ E * (‖D h‖ ^ 2 + ‖J h‖ ^ 2)) →
    (∀ h, ‖J h‖ ^ 2 ≤ C * (‖D h‖ ^ 2 + ‖restriction h‖ ^ 2)) →
    ∃ (P : H →L[ℝ] H) (c : ℝ) (solve : L →L[ℝ] H),
      FiniteDimensional ℝ D.ker ∧ IsClosed (D.range : Set Y) ∧
      (∀ x, D (P x) = 0) ∧
      (∀ x, P x = x ↔ D x = 0) ∧
      (∀ x, P (P x) = P x) ∧
      (∀ x k, D k = 0 → ⟪x - P x, k⟫_ℝ = 0) ∧
      (∀ x, D (x - P x) = D x) ∧
      0 < c ∧
      (∀ x, c * ‖x - P x‖ ^ 2 ≤ ‖D x‖ ^ 2) ∧
      (∀ x y, c * ‖(x - P x) - (y - P y)‖ ^ 2 ≤ ‖D x - D y‖ ^ 2) ∧
      ‖solve‖ ≤ ‖J‖ / c ∧
      (∀ f, P (solve f) = 0) ∧
      (∀ f k, D k = 0 → ⟪solve f, k⟫_ℝ = 0) ∧
      (∀ f x, ⟪D (solve f), D x⟫_ℝ = ⟪f, J (x - P x)⟫_ℝ) ∧
      ‖P‖ ≤ 1 ∧ P.range = D.ker ∧ P.ker = D.kerᗮ ∧
      (∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) ∧
      (∀ x, ‖x‖ ^ 2 = ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2) ∧
      (∀ x y, D x = D y ↔ x - P x = y - P y) ∧
      (∀ x y, D x = D y → J x = J y → x = y) ∧
      (∀ x y, D x = D y → restriction x = restriction y → x = y) ∧
      ∀ f u, (∀ x, ⟪D u, D x⟫_ℝ = ⟪f, J (x - P x)⟫_ℝ) ↔ u - P u = solve f := the_actual_compact_restriction_controls_the_graph_modulo_its_entire_kernel.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCompactRestrictionControlsTheGraphModuloItsEntireKernel
