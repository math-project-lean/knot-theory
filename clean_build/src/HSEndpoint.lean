import HSTest
import ShortSegment
import WeakPair

/-! For each finite family of tests the derivative is scalar. Endpoint
control in Hilbert–Schmidt norm follows without differentiating a map
into a space of operators. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 410000
set_option maxRecDepth 6144
set_option linter.unusedSectionVars false
open Filter Topology
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap

variable {ι κ H K M : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

open Set

theorem hs_endpoint (e : HilbertBasis ι ℝ H) (t M : ℝ) (ht : 0 < t)
    (hM : 0 ≤ M) (F L R : ℝ → H →L[ℝ] K)
    (hc : ∀ x y, ContinuousOn (fun s => ⟪F s x, y⟫_ℝ) (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∀ x y, HasDerivAt (fun u => ⟪F u x, y⟫_ℝ)
      (⟪L s x, y⟫_ℝ - ⟪R s x, y⟫_ℝ) s)
    (hL : ∀ s ∈ Ioo 0 t, HSBound e (L s) (M / Real.sqrt (t-s)))
    (hR : ∀ s ∈ Ioo 0 t, HSBound e (R s) (M / Real.sqrt s)) :
    HSBound e (F t - F 0) (4 * M * Real.sqrt t) := by
  refine hs_of_test e _ _ (by positivity) ?_
  intro J y
  let f := fun s : ℝ => ∑ i ∈ J, ⟪F s (e i), y i⟫_ℝ
  let a := Real.sqrt (∑ i ∈ J, ‖y i‖ ^ 2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hcf : ContinuousOn f (Icc 0 t) :=
    continuousOn_finsetSum _ (fun i _ => hc _ _)
  have hdf (s : ℝ) (hs : s ∈ Ioo 0 t) : ∃ v : ℝ, HasDerivAt f v s ∧
      |v| ≤ M * a * (1 / Real.sqrt s + 1 / Real.sqrt (t-s)) := by
    refine ⟨∑ i ∈ J, (⟪L s (e i),y i⟫_ℝ - ⟪R s (e i),y i⟫_ℝ), ?_,?_⟩
    · exact HasDerivAt.fun_sum (fun i _ => hd s hs (e i) (y i))
    · rw [Finset.sum_sub_distrib]
      refine (abs_sub _ _).trans ((add_le_add ((hL s hs).test J y) ((hR s hs).test J y)).trans_eq ?_)
      unfold a
      ring
  have h := endpoint_bound ht (mul_nonneg hM ha) f hcf hdf
  simp only [sub_apply, inner_sub_left, Finset.sum_sub_distrib]
  exact h.trans_eq (by unfold a; ring)

theorem hs_constant_endpoint (e : HilbertBasis ι ℝ H) (t M : ℝ) (ht : 0 < t)
    (hM : 0 ≤ M) (F L R : ℝ → H →L[ℝ] K)
    (hc : ∀ x y, ContinuousOn (fun s => ⟪F s x, y⟫_ℝ) (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∀ x y, HasDerivAt (fun u => ⟪F u x, y⟫_ℝ)
      (⟪L s x, y⟫_ℝ - ⟪R s x, y⟫_ℝ) s)
    (hL : ∀ s ∈ Ioo 0 t, HSBound e (L s) M)
    (hR : ∀ s ∈ Ioo 0 t, HSBound e (R s) M) :
    HSBound e (F t - F 0) (2 * M * t) := by
  refine hs_of_test e _ _ (by positivity) ?_
  intro J y
  let f := fun s : ℝ => ∑ i ∈ J, ⟪F s (e i), y i⟫_ℝ
  let a := Real.sqrt (∑ i ∈ J, ‖y i‖ ^ 2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hcf : ContinuousOn f (Icc 0 t) :=
    continuousOn_finsetSum _ (fun i _ => hc _ _)
  have hdf (s : ℝ) (hs : s ∈ Ioo 0 t) : ∃ v : ℝ, HasDerivAt f v s ∧ |v| ≤ 2 * M * a := by
    refine ⟨∑ i ∈ J, (⟪L s (e i),y i⟫_ℝ - ⟪R s (e i),y i⟫_ℝ), ?_,?_⟩
    · exact HasDerivAt.fun_sum (fun i _ => hd s hs (e i) (y i))
    · rw [Finset.sum_sub_distrib]
      refine (abs_sub _ _).trans ((add_le_add ((hL s hs).test J y) ((hR s hs).test J y)).trans_eq ?_)
      unfold a
      ring
  have h := half_bound ht (show 0 ≤ 2 * M * a by positivity) f hcf hdf
  simp only [sub_apply,inner_sub_left,Finset.sum_sub_distrib]
  exact h.trans_eq (by unfold a; ring)

#print axioms hs_endpoint
#print axioms hs_constant_endpoint
end Knot036.ShortIndex
end
