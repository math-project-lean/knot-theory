import KnotHolonomy.ProofExecution20261113.OriginalScalarASDHodgeCoercivityFromItsActualCompactRestriction

noncomputable section
open Set Filter
open scoped _root_.Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarASDHodgeInverseSuppliesItsSameCoexactCorrection

universe u v w z j

def ExpectedSameWeakCoexactCorrection : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : Type v) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (Y : Type w) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : Type z) [NormedAddCommGroup K] [NormedSpace ℝ K]
    (U : Type j) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (J : H →L[ℝ] L) (D : H →L[ℝ] Y) (restriction : H →L[ℝ] K)
    (d0 : U →L[ℝ] Y) (E C : ℝ),
    0 < E → 0 < C → IsCompactOperator (fun h : H => restriction h) →
    (∀ h, D h = 0 → h = 0) →
    (∀ h, ‖h‖ ^ 2 ≤ E * (‖D h‖ ^ 2 + ‖J h‖ ^ 2)) →
    (∀ h, ‖J h‖ ^ 2 ≤ C * (‖D h‖ ^ 2 + ‖restriction h‖ ^ 2)) →
    (∀ h g, ⟪D h, d0 g⟫_ℝ = 0) →
    ∃ (c : ℝ) (solve : L →L[ℝ] H) (correct : L →L[ℝ] Y),
      0 < c ∧ ‖solve‖ ≤ ‖J‖ / c ∧
      correct = -(D.comp solve) ∧ ‖correct‖ ≤ ‖D‖ * (‖J‖ / c) ∧
      (∀ f h, ⟪correct f, D h⟫_ℝ = -⟪f, J h⟫_ℝ) ∧
      (∀ f g, ⟪correct f, d0 g⟫_ℝ = 0) ∧
      ∀ f (y : Y), y ∈ Set.range D →
        ((∀ h, ⟪y, D h⟫_ℝ = -⟪f, J h⟫_ℝ) ↔ y = correct f)

def ExpectedSameExactMinimumCoexactCorrection : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : Type v) [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (Y : Type w) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (K : Type z) [NormedAddCommGroup K] [NormedSpace ℝ K]
    (U : Type j) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (J : H →L[ℝ] L) (D : H →L[ℝ] Y) (restriction : H →L[ℝ] K)
    (d0 : U →L[ℝ] Y) (dPlus : Y →L[ℝ] L) (E C : ℝ),
    0 < E → 0 < C → IsCompactOperator (fun h : H => restriction h) →
    (∀ h, D h = 0 → h = 0) →
    (∀ h, ‖h‖ ^ 2 ≤ E * (‖D h‖ ^ 2 + ‖J h‖ ^ 2)) →
    (∀ h, ‖J h‖ ^ 2 ≤ C * (‖D h‖ ^ 2 + ‖restriction h‖ ^ 2)) →
    (∀ h g, ⟪D h, d0 g⟫_ℝ = 0) → DenseRange J →
    (∀ y h, ⟪dPlus y, J h⟫_ℝ = ⟪y, D h⟫_ℝ) →
    ∃ (c : ℝ) (solve : L →L[ℝ] H) (correct : L →L[ℝ] Y),
      0 < c ∧ correct = -(D.comp solve) ∧ ‖correct‖ ≤ ‖D‖ * (‖J‖ / c) ∧
      (∀ f, dPlus (correct f) = -f) ∧ (∀ f g, ⟪correct f, d0 g⟫_ℝ = 0) ∧
      ∀ f y, dPlus y = -f → ‖y‖ ^ 2 = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2

theorem the_same_scalar_hodge_inverse_supplies_its_weak_coexact_correction :
    ExpectedSameWeakCoexactCorrection.{u, v, w, z, j} := by
  intro H _ _ _ L _ _ Y _ _ K _ _ U _ _ J D restriction d0 E C
    hEpos hCpos hcompact hzero hE hC horthogonal
  obtain ⟨c, hc, _, solve, hsolve, solve_weak, hunique⟩ :=
    OriginalScalarASDHodgeCoercivityFromItsActualCompactRestriction.the_same_scalar_hodge_graph_has_its_coercive_weak_inverse.{u, v, w, z}
      H L Y K J D restriction E C hEpos hCpos hcompact hzero hE hC
  let correct : L →L[ℝ] Y := -(D.comp solve)
  have correct_apply (f : L) : correct f = -D (solve f) := rfl
  have hnorm : ‖correct‖ ≤ ‖D‖ * (‖J‖ / c) := by
    change ‖-(D.comp solve)‖ ≤ ‖D‖ * (‖J‖ / c)
    rw [norm_neg]
    exact (D.opNorm_comp_le solve).trans (mul_le_mul_of_nonneg_left hsolve (norm_nonneg D))
  have hweak (f : L) (h : H) : ⟪correct f, D h⟫_ℝ = -⟪f, J h⟫_ℝ := by
    rw [correct_apply, inner_neg_left, solve_weak]
  have hCoulomb (f : L) (g : U) : ⟪correct f, d0 g⟫_ℝ = 0 := by
    simp only [correct_apply, inner_neg_left, horthogonal, neg_zero]
  refine ⟨c, solve, correct, hc, hsolve, rfl, hnorm, hweak, hCoulomb, ?_⟩
  intro f y hy
  constructor
  · intro hrow
    obtain ⟨x, rfl⟩ := hy
    have negative_preimage : -x = solve f :=
      (hunique f (-x)).mp fun h => by
        simp only [map_neg, inner_neg_left, hrow, neg_neg]
    calc
      D x = -D (-x) := by simp only [map_neg, neg_neg]
      _ = -D (solve f) := by rw [negative_preimage]
      _ = correct f := (correct_apply f).symm
  · rintro rfl
    exact hweak f

theorem the_same_scalar_hodge_inverse_supplies_its_exact_minimum_coexact_correction :
    ExpectedSameExactMinimumCoexactCorrection.{u, v, w, z, j} := by
  intro H _ _ _ L _ _ Y _ _ K _ _ U _ _ J D restriction d0 dPlus E C
    hEpos hCpos hcompact hzero hE hC horthogonal hdense hadjoint
  obtain ⟨c, solve, correct, hc, _, hcorrect, hnorm, hweak, hCoulomb, _⟩ :=
    the_same_scalar_hodge_inverse_supplies_its_weak_coexact_correction.{u, v, w, z, j}
      H L Y K U J D restriction d0 E C hEpos hCpos hcompact hzero hE hC horthogonal
  have hexact (f : L) : dPlus (correct f) = -f :=
    hdense.eq_of_inner_left ℝ fun h => by
      rw [hadjoint, hweak, inner_neg_left]
  refine ⟨c, solve, correct, hc, hcorrect, hnorm, hexact, hCoulomb, ?_⟩
  intro f y hy
  have hkernel : dPlus (y - correct f) = 0 := by
    rw [map_sub, hy, hexact, sub_self]
  have hpairing : ⟪y - correct f, D (solve f)⟫_ℝ = 0 := by
    rw [← hadjoint, hkernel, inner_zero_left]
  have hvalue : correct f = -D (solve f) :=
    congrArg (fun correction : L →L[ℝ] Y => correction f) hcorrect
  have hperpendicular : ⟪y - correct f, correct f⟫_ℝ = 0 := by
    calc
      ⟪y - correct f, correct f⟫_ℝ = ⟪y - correct f, -D (solve f)⟫_ℝ :=
        congrArg (fun v : Y => ⟪y - correct f, v⟫_ℝ) hvalue
      _ = 0 := by rw [inner_neg_right, hpairing, neg_zero]
  calc
    ‖y‖ ^ 2 = ‖y - correct f + correct f‖ ^ 2 := by rw [sub_add_cancel]
    _ = ‖y - correct f‖ ^ 2 + ‖correct f‖ ^ 2 := by
      simpa only [hperpendicular, mul_zero, add_zero] using norm_add_sq_real (y - correct f) (correct f)
    _ = ‖correct f‖ ^ 2 + ‖y - correct f‖ ^ 2 := add_comm _ _

end KnotHolonomy.ProofExecution20261113.OriginalScalarASDHodgeInverseSuppliesItsSameCoexactCorrection
