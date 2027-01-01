import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01Boundary
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Algebraic normal-derivative lemma. Its cone-preservation premise is not
an assumed property of the actual cap: that chart-derivative proof is separate.
An invertible real linear map preserving the closed inward half-space has a
strictly positive normal coefficient and no tangential normal component. -/
theorem halfspace_linear_equiv_normal_positive (L : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
    (hL : ∀ v, 0 ≤ v 0 → 0 ≤ L v 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ v, L v 0 = a * v 0 := by
  let e : Fin 4 → ℝ := Pi.single 0 1
  have he : e 0 = 1 := by simp [e]
  have hk : ∀ v : Fin 4 → ℝ, v 0 = 0 → L v 0 = 0 := by
    intro v hv
    have hplus := hL v (by rw [hv])
    have hminus := hL (-v) (by simp [hv])
    rw [map_neg] at hminus
    change 0 ≤ -(L v 0) at hminus
    linarith
  let a := L e 0
  have ha : 0 ≤ a := hL e (by rw [he]; norm_num)
  have hformula : ∀ v : Fin 4 → ℝ, L v 0 = a * v 0 := by
    intro v
    have hzero : (v - (v 0) • e) 0 = 0 := by simp [he]
    have hw := hk (v - (v 0) • e) hzero
    rw [map_sub, map_smul] at hw
    change L v 0 - v 0 * a = 0 at hw
    linarith
  have hne : a ≠ 0 := by
    intro hz
    obtain ⟨v,hv⟩ := L.surjective e
    have h := hformula v
    rw [hv, he, hz, zero_mul] at h
    norm_num at h
  exact ⟨a, lt_of_le_of_ne ha (Ne.symm hne), hformula⟩

/-- A positive weighted average of the actual normal coefficients is positive.
The caller must provide the chart coefficients; this lemma does not manufacture
transversality from mere vanishing of the boundary function. -/
theorem partition_normal_coefficient_positive {ι : Type*} [Fintype ι]
    (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 < a i)
    (hws : ∑ i, w i = 1) : 0 < ∑ i, w i * a i := by
  have hnon : 0 ≤ ∑ i, w i * a i := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (ha i).le)
  apply lt_of_le_of_ne hnon
  intro hz
  have hsumzero : ∑ i, w i = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hle : w i * a i ≤ ∑ j, w j * a j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (ha j).le) (Finset.mem_univ i)
    rw [← hz] at hle
    have heq : w i * a i = 0 := le_antisymm hle (mul_nonneg (hw i) (ha i).le)
    exact (mul_eq_zero.mp heq).resolve_right (ne_of_gt (ha i))
  rw [hws] at hsumzero
  norm_num at hsumzero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.halfspace_linear_equiv_normal_positive
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.partition_normal_coefficient_positive
