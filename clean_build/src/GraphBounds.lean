import CoreBilateral
import DenseFredholm

/-! Graph norm control for cut-and-paste. All comparison estimates on
the smooth cores use only the *value* norm in the zeroth-order term. -/
noncomputable section
namespace Knot036.Excision
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 630000
set_option linter.unusedSectionVars false
open Set ContinuousLinearMap

variable {X Y H X' Y' H' ι : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
  [NormedAddCommGroup H'] [NormedSpace ℝ H']

/-- Graph estimate for one direction of a source rotation. -/
theorem graph_bound (J : X →L[ℝ] H) (D : X →L[ℝ] Y)
    (I : X' →L[ℝ] H') (E : X' →L[ℝ] Y') (V : Y →L[ℝ] Y')
    {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (x : X) (y : X')
    (hg : ‖y‖ ≤ ‖I y‖ + ‖E y‖)
    (hv : ‖I y‖ ≤ c * ‖J x‖)
    (hd : ‖E y - V (D x)‖ ≤ m * ‖J x‖) :
    ‖y‖ ≤ ((c + m) * ‖J‖ + ‖V‖ * ‖D‖) * ‖x‖ := by
  have ht : ‖E y‖ ≤ m * ‖J x‖ + ‖V‖ * (‖D‖ * ‖x‖) := by
    calc
      _ = ‖E y - V (D x) + V (D x)‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hd <|
        (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (D.le_opNorm x) (norm_nonneg _)))
  calc
    _ ≤ c * ‖J x‖ + (m * ‖J x‖ + ‖V‖ * (‖D‖ * ‖x‖)) :=
      hg.trans (add_le_add hv ht)
    _ = (c + m) * ‖J x‖ + ‖V‖ * (‖D‖ * ‖x‖) := by ring
    _ ≤ (c + m) * (‖J‖ * ‖x‖) + ‖V‖ * (‖D‖ * ‖x‖) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (J.le_opNorm x) (add_nonneg hc hm)) _
    _ = _ := by ring

theorem graph_inverse_error (J : X →L[ℝ] H) (D : X →L[ℝ] Y)
    (I : X' →L[ℝ] H') (E : X' →L[ℝ] Y') (V : Y ≃L[ℝ] Y')
    {c m : ℝ} (hm : 0 ≤ m) (x : X) (y : X')
    (hv : ‖J x‖ ≤ c * ‖I y‖) (hd : ‖E y - V (D x)‖ ≤ m * ‖J x‖) :
    ‖D x - V.symm (E y)‖ ≤ (‖(V.symm : Y' →L[ℝ] Y)‖ * m * c) * ‖I y‖ := by
  have he : V.symm (V (D x) - E y) = D x - V.symm (E y) := by
    rw [map_sub, V.symm_apply_apply]
  rw [← he]
  refine ((V.symm : Y' →L[ℝ] Y).le_opNorm _).trans ?_
  rw [norm_sub_rev, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hd.trans (mul_le_mul_of_nonneg_left hv hm)) (norm_nonneg _)

/-- An isomorphism of the graph completions, without any higher-order
norms, any postulated graph map, or an inverse differentiation rule. -/
theorem graph_equivalence
    (J : X →L[ℝ] H) (D : X →L[ℝ] Y)
    (I : X' →L[ℝ] H') (E : X' →L[ℝ] Y') (V : Y ≃L[ℝ] Y')
    (a : ι → X) (b : ι → X') (ha : DenseRange a) (hb : DenseRange b)
    (hlin : ∀ i j : ι, ∀ r : ℝ, ∃ k, a k = a i + r • a j ∧ b k = b i + r • b j)
    (hg : ∀ i, ‖a i‖ ≤ ‖J (a i)‖ + ‖D (a i)‖)
    (hg' : ∀ i, ‖b i‖ ≤ ‖I (b i)‖ + ‖E (b i)‖)
    {c c' m : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (hm : 0 ≤ m)
    (hv : ∀ i, ‖I (b i)‖ ≤ c * ‖J (a i)‖)
    (hv' : ∀ i, ‖J (a i)‖ ≤ c' * ‖I (b i)‖)
    (hd : ∀ i, ‖E (b i) - V (D (a i))‖ ≤ m * ‖J (a i)‖) :
    ∃ U : X ≃L[ℝ] X', ∀ i, U (a i) = b i := by
  have h1 := fun i => graph_bound J D I E (V : Y →L[ℝ] Y') hc hm (a i) (b i)
    (hg' i) (hv i) (hd i)
  have h2 := fun i => graph_bound I E J D (V.symm : Y' →L[ℝ] Y) hc'
    (mul_nonneg (mul_nonneg (norm_nonneg (V.symm : Y' →L[ℝ] Y)) hm) hc')
    (b i) (a i) (hg i) (hv' i) (graph_inverse_error J D I E V hm _ _ (hv' i) (hd i))
  exact core_bilateral a b ha hb hlin _ _ h1 h2

#print axioms graph_bound
#print axioms graph_inverse_error
#print axioms graph_equivalence
end Knot036.Excision
end
