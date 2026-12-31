import KnotHolonomy.ProofExecution20261113.OriginalScalarASDHodgeCoercivityFromItsActualCompactRestriction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option maxHeartbeats 380000000
open Filter
open scoped _root_.Topology InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalScalarASDHodgeCoercivityFromItsActualCompactRestriction

namespace KnotHolonomy.ProofExecution20261113.OriginalTheDirichletCorrectionLeavesOnlyItsSmallOrthogonalCovariantResidual

universe u v w

section

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Y : Type w} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem graph_estimate
    (J : V →L[ℝ] H) (D : V →L[ℝ] Y) (T E : ℝ)
    (hT : 0 < T) (hE : 0 < E)
    (hshort : ∀ x, ‖J x‖ ≤ T * ‖D x‖)
    (hgraph : ∀ x, ‖x‖ ^ 2 ≤ E * (‖D x‖ ^ 2 + ‖J x‖ ^ 2))
    (x : V) :
    ‖x‖ ^ 2 ≤ E * (1 + T ^ 2) * ‖D x‖ ^ 2 := by
  have hs := (sq_le_sq₀ (norm_nonneg (J x))
    (mul_nonneg hT.le (norm_nonneg (D x)))).mpr (hshort x)
  calc
    ‖x‖ ^ 2 ≤ E * (‖D x‖ ^ 2 + ‖J x‖ ^ 2) := hgraph x
    _ ≤ E * (‖D x‖ ^ 2 + (T * ‖D x‖) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) hE.le
    _ = E * (1 + T ^ 2) * ‖D x‖ ^ 2 := by ring

private theorem kernel_vanishes
    (D : V →L[ℝ] Y) (B : ℝ)
    (hb : ∀ x, ‖x‖ ^ 2 ≤ B * ‖D x‖ ^ 2)
    (x : V) (hx : D x = 0) : x = 0 := by
  have hs : ‖x‖ ^ 2 ≤ (0 : ℝ) ^ 2 := by simpa [hx] using hb x
  exact norm_eq_zero.mp (le_antisymm
    ((sq_le_sq₀ (norm_nonneg x) le_rfl).mp hs) (norm_nonneg x))

private theorem orthogonal_error
    (D : V →L[ℝ] Y) (f : Y) (x : V)
    (horth : ∀ z, ⟪f - D x, D z⟫_ℝ = 0) (z : V) :
    ‖f - D z‖ ^ 2 = ‖f - D x‖ ^ 2 + ‖D (x - z)‖ ^ 2 := by
  have heq : f - D z = f - D x + D (x - z) := by
    rw [map_sub, ← add_sub_assoc, sub_add_cancel]
  calc
    ‖f - D z‖ ^ 2 = ‖f - D x + D (x - z)‖ ^ 2 := by rw [← heq]
    _ = _ := by rw [norm_add_sq_real, horth, mul_zero, add_zero]

private theorem orthogonal_bounds
    (D : V →L[ℝ] Y) (f : Y) (x : V)
    (horth : ∀ z, ⟪f - D x, D z⟫_ℝ = 0) :
    ‖f‖ ^ 2 = ‖f - D x‖ ^ 2 + ‖D x‖ ^ 2 ∧
      ‖f - D x‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ := by
  have heq : ‖f‖ ^ 2 = ‖f - D x‖ ^ 2 + ‖D x‖ ^ 2 := by
    simpa only [map_zero, sub_zero] using orthogonal_error D f x horth 0
  refine ⟨heq, ?_, ?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (le_add_of_nonneg_right (sq_nonneg ‖D x‖)).trans_eq heq.symm
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (le_add_of_nonneg_left (sq_nonneg ‖f - D x‖)).trans_eq heq.symm

private theorem unique_minimum
    (D : V →L[ℝ] Y) (hzero : ∀ x, D x = 0 → x = 0)
    (f : Y) (x : V)
    (herr : ∀ z, ‖f - D z‖ ^ 2 = ‖f - D x‖ ^ 2 + ‖D (x - z)‖ ^ 2) :
    (∀ z, ‖f - D x‖ ≤ ‖f - D z‖) ∧
    (∀ z, ‖f - D z‖ = ‖f - D x‖ ↔ z = x) ∧
    (∀ z, (∀ y, ‖f - D z‖ ≤ ‖f - D y‖) ↔ z = x) := by
  have hmin (z : V) : ‖f - D x‖ ≤ ‖f - D z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [herr z]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have heq (z : V) : ‖f - D z‖ = ‖f - D x‖ ↔ z = x := by
    constructor
    · intro hz
      have h := herr z
      rw [hz] at h
      have hsq : ‖D (x - z)‖ ^ 2 = 0 := by
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      have hd : D (x - z) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      exact (sub_eq_zero.mp (hzero _ hd)).symm
    · intro hz
      rw [hz]
  refine ⟨hmin, heq, fun z => ⟨fun hz => (heq z).mp
    (le_antisymm (hz x) (hmin z)), ?_⟩⟩
  intro hz
  rw [hz]
  exact hmin

private theorem complementary_maps
    (D : V →L[ℝ] Y) (S : Y →L[ℝ] V)
    (hleft : ∀ x, S (D x) = x) :
    let P := D.comp S
    let A := ContinuousLinearMap.id ℝ Y - P
    S.comp D = ContinuousLinearMap.id ℝ V ∧
    P.comp P = P ∧ A.comp A = A ∧ P.comp A = 0 ∧ A.comp P = 0 := by
  let P := D.comp S
  let A := ContinuousLinearMap.id ℝ Y - P
  have hp (f : Y) : P (P f) = P f := congrArg D (hleft (S f))
  have hpa (f : Y) : P (A f) = 0 := by
    change P (f - P f) = 0
    rw [map_sub, hp, sub_self]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ContinuousLinearMap.ext hleft
  · exact ContinuousLinearMap.ext hp
  · apply ContinuousLinearMap.ext
    intro f
    change A f - P (A f) = A f
    rw [hpa, sub_zero]
  · exact ContinuousLinearMap.ext hpa
  · apply ContinuousLinearMap.ext
    intro f
    change P f - P (P f) = 0
    rw [hp, sub_self]

end

theorem the_dirichlet_correction_leaves_only_its_small_orthogonal_covariant_residual :
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y : Type w) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (J : V →L[ℝ] H) (D : V →L[ℝ] Y) (T E : ℝ),
    0 < T → 0 < E →
    (∀ x, ‖J x‖ ≤ T * ‖D x‖) →
    (∀ x, ‖x‖ ^ 2 ≤ E * (‖D x‖ ^ 2 + ‖J x‖ ^ 2)) →
    ∃ S : Y →L[ℝ] V,
      let P := D.comp S
      let A := ContinuousLinearMap.id ℝ Y - P
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      P.comp P = P ∧ A.comp A = A ∧
      P.comp A = 0 ∧ A.comp P = 0 ∧
      ‖P‖ ≤ 1 ∧ ‖A‖ ≤ 1 ∧ ‖J.comp S‖ ≤ T ∧
      (∀ f g, ⟪A f, P g⟫_ℝ = 0) ∧
      ∀ f : Y,
        let x := S f
        let r := f - D x
        (∀ z, ⟪r, D z⟫_ℝ = 0) ∧
        ‖f‖ ^ 2 = ‖r‖ ^ 2 + ‖D x‖ ^ 2 ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ ∧ ‖J x‖ ≤ T * ‖f‖ ∧
        ‖x‖ ^ 2 ≤ E * (1 + T ^ 2) * ‖f‖ ^ 2 ∧
        (∀ z, ‖f - D z‖ ^ 2 = ‖r‖ ^ 2 + ‖D (x - z)‖ ^ 2) ∧
        (∀ z, ‖r‖ ≤ ‖f - D z‖) ∧
        (∀ z, ‖f - D z‖ = ‖r‖ ↔ z = x) ∧
        (∀ z, (∀ y, ‖f - D z‖ ≤ ‖f - D y‖) ↔ z = x) ∧
        (∀ z, (∀ y, ⟪f - D z, D y⟫_ℝ = 0) ↔ z = x) := by
  intro V _ _ _ H _ _ Y _ _ J D T E hT hE hshort hgraph
  let B := E * (1 + T ^ 2)
  have hB : 0 < B := mul_pos hE (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  have hbound : ∀ x, ‖x‖ ^ 2 ≤ B * ‖D x‖ ^ 2 :=
    graph_estimate J D T E hT hE hshort hgraph
  have hzero := kernel_vanishes D B hbound
  have hgraphD (x : V) : ‖x‖ ^ 2 ≤ B * (‖D x‖ ^ 2 + ‖D x‖ ^ 2) :=
    (hbound x).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) hB.le)
  have hcompact : IsCompactOperator (fun x : V => (0 : V →L[ℝ] ℝ) x) :=
    isCompactOperator_zero
  have hlocal (x : V) :
      ‖D x‖ ^ 2 ≤ 1 * (‖D x‖ ^ 2 + ‖(0 : V →L[ℝ] ℝ) x‖ ^ 2) := by
    simp
  obtain ⟨_, _, _, S, _, weak, unique⟩ :=
    the_same_scalar_hodge_graph_has_its_coercive_weak_inverse.{u,w,w,0}
      V Y Y ℝ D D 0 B 1 hB one_pos hcompact hzero hgraphD hlocal
  have hleft (x : V) : S (D x) = x :=
    ((unique (D x) x).mp (fun _ => rfl)).symm
  have horth (f : Y) (z : V) : ⟪f - D (S f), D z⟫_ℝ = 0 := by
    rw [inner_sub_left, weak, sub_self]
  have hbounds (f : Y) := orthogonal_bounds D f (S f) (horth f)
  have hvalue (f : Y) : ‖J (S f)‖ ≤ T * ‖f‖ :=
    (hshort _).trans (mul_le_mul_of_nonneg_left (hbounds f).2.2 hT.le)
  have hsol (f : Y) : ‖S f‖ ^ 2 ≤ B * ‖f‖ ^ 2 :=
    (hbound _).trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hbounds f).2.2) hB.le)
  obtain ⟨hsd, hpp, haa, hpa, hap⟩ := complementary_maps D S hleft
  refine ⟨S, hsd, hpp, haa, hpa, hap, ?_, ?_, ?_, fun f g => horth f (S g), ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact (hbounds f).2.2
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact (hbounds f).2.1
  · exact ContinuousLinearMap.opNorm_le_bound _ hT.le hvalue
  intro f
  have herr := orthogonal_error D f (S f) (horth f)
  obtain ⟨hmin, heq, hbest⟩ := unique_minimum D hzero f (S f) herr
  obtain ⟨hpyth, hr, hd⟩ := hbounds f
  refine ⟨horth f, hpyth, hr, hd, hvalue f, hsol f, herr, hmin, heq, hbest, ?_⟩
  intro z
  constructor
  · intro hz
    apply (unique f z).mp
    intro y
    have hy := hz y
    rw [inner_sub_left] at hy
    exact (sub_eq_zero.mp hy).symm
  · intro hz
    rw [hz]
    exact horth f

private theorem checkedExpected :
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y : Type w) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (J : V →L[ℝ] H) (D : V →L[ℝ] Y) (T E : ℝ),
    0 < T → 0 < E →
    (∀ x, ‖J x‖ ≤ T * ‖D x‖) →
    (∀ x, ‖x‖ ^ 2 ≤ E * (‖D x‖ ^ 2 + ‖J x‖ ^ 2)) →
    ∃ S : Y →L[ℝ] V,
      let P := D.comp S
      let A := ContinuousLinearMap.id ℝ Y - P
      S.comp D = ContinuousLinearMap.id ℝ V ∧
      P.comp P = P ∧ A.comp A = A ∧
      P.comp A = 0 ∧ A.comp P = 0 ∧
      ‖P‖ ≤ 1 ∧ ‖A‖ ≤ 1 ∧ ‖J.comp S‖ ≤ T ∧
      (∀ f g, ⟪A f, P g⟫_ℝ = 0) ∧
      ∀ f : Y,
        let x := S f
        let r := f - D x
        (∀ z, ⟪r, D z⟫_ℝ = 0) ∧
        ‖f‖ ^ 2 = ‖r‖ ^ 2 + ‖D x‖ ^ 2 ∧
        ‖r‖ ≤ ‖f‖ ∧ ‖D x‖ ≤ ‖f‖ ∧ ‖J x‖ ≤ T * ‖f‖ ∧
        ‖x‖ ^ 2 ≤ E * (1 + T ^ 2) * ‖f‖ ^ 2 ∧
        (∀ z, ‖f - D z‖ ^ 2 = ‖r‖ ^ 2 + ‖D (x - z)‖ ^ 2) ∧
        (∀ z, ‖r‖ ≤ ‖f - D z‖) ∧
        (∀ z, ‖f - D z‖ = ‖r‖ ↔ z = x) ∧
        (∀ z, (∀ y, ‖f - D z‖ ≤ ‖f - D y‖) ↔ z = x) ∧
        (∀ z, (∀ y, ⟪f - D z, D y⟫_ℝ = 0) ↔ z = x) := the_dirichlet_correction_leaves_only_its_small_orthogonal_covariant_residual.{u,v,w}

end KnotHolonomy.ProofExecution20261113.OriginalTheDirichletCorrectionLeavesOnlyItsSmallOrthogonalCovariantResidual
