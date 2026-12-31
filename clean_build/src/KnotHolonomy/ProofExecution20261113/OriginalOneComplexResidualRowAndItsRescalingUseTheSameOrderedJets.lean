import KnotHolonomy.ProofExecution20261113.OriginalTheThreeActualComplexDerivativesGiveEveryOrderedLocalRow

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 60000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff
open KnotHolonomy.ProofExecution20261113
open OriginalCoulombSameFieldHasItsActualHigherWeakJets (E4 C4 firstWeakJet)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
  (OrderedWeakJets same_fixed_linear_read_preserves_every_actual_ordered_weak_jet)
open OriginalTheThreeActualComplexDerivativesGiveEveryOrderedLocalRow

namespace KnotHolonomy.ProofExecution20261113.OriginalOneComplexResidualRowAndItsRescalingUseTheSameOrderedJets

private theorem scaled_ordered_rows
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (O : Set E4) (a : List (Fin 4) → Lp F 2 (volume.restrict O))
    (h : OrderedWeakJets O 3 a) (c : ℝ) :
    OrderedWeakJets O 3 (fun w => c • a w) := by
  let L : F →L[ℝ] F := c • ContinuousLinearMap.id ℝ F
  have he : (fun w => L.compLpL 2 (volume.restrict O) (a w)) =
      (fun w => c • a w) := by
    funext w
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (a w), Lp.coeFn_smul c (a w)] with x hx hy
    exact hx.trans hy.symm
  rw [← he]
  exact same_fixed_linear_read_preserves_every_actual_ordered_weak_jet L O 3 a h

private theorem scaled_value
    {O : Set E4} {v : E4 → C4} {a : Lp C4 2 (volume.restrict O)}
    (ha : ⇑a =ᵐ[volume.restrict O] v) (c : ℝ) :
    ⇑(c • a) =ᵐ[volume.restrict O] fun x => c • v x := by
  filter_upwards [Lp.coeFn_smul c a, ha] with x hx hy
  exact hx.trans (congrArg (fun y : C4 => c • y) hy)

theorem one_complex_residual_row_and_its_rescaling_use_the_same_ordered_jets :
∀ (O : Set E4), IsOpen O →
  ∀ (v : E4 → C4) (U : Fin 4 → E4 → C4)
    (D : Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4) (B : ℝ), 0 ≤ B →
  (MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ B) →
  (∀ j, MemLp (U j) 2 volume ∧ firstWeakJet v (U j) j ∧
    (eLpNorm (U j) 2 volume).toReal ≤ B) →
  (∀ j k, MemLp (D j k) 2 volume ∧ firstWeakJet (U j) (D j k) k ∧
    (eLpNorm (D j k) 2 volume).toReal ≤ B) →
  (∀ j k i, MemLp (Q j k i) 2 volume ∧ firstWeakJet (D j k) (Q j k i) i ∧
    (eLpNorm (Q j k i) 2 volume).toReal ≤ B) →
  ∀ c : ℝ,
  letI : InnerProductSpace ℝ C4 := InnerProductSpace.complexToReal
  ∃ a : List (Fin 4) → Lp C4 2 (volume.restrict O),
    let a' := fun w => c • a w
    OrderedWeakJets O 3 a ∧ OrderedWeakJets O 3 a' ∧
    ⇑(a []) =ᵐ[volume.restrict O] v ∧
    ⇑(a' []) =ᵐ[volume.restrict O] (fun x => c • v x) ∧
    ∀ w : List (Fin 4), w.length ≤ 3 → ‖a w‖ ≤ B ∧ ‖a' w‖ ≤ |c| * B := by
  intro O hO v U D Q B hB hv hU hD hQ c
  let _ : InnerProductSpace ℝ C4 := InnerProductSpace.complexToReal
  obtain ⟨a, hw, ha, hn, _⟩ :=
    the_three_actual_complex_derivatives_give_every_ordered_local_row
      O hO v U D Q B hB hv hU hD hQ C4 (ContinuousLinearMap.id ℝ C4)
  have hbase : ⇑(a []) =ᵐ[volume.restrict O] v := ha
  refine ⟨a, hw, scaled_ordered_rows O a hw c, hbase, scaled_value hbase c, ?_⟩
  intro w hw'
  have h : ‖a w‖ ≤ B := by
    simpa only [ContinuousLinearMap.norm_id, one_mul] using hn w hw'
  refine ⟨h, ?_⟩
  change ‖c • a w‖ ≤ |c| * B
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

private theorem checkedExpected :
  ∀ (O : Set E4), IsOpen O →
  ∀ (v : E4 → C4) (U : Fin 4 → E4 → C4)
    (D : Fin 4 → Fin 4 → E4 → C4)
    (Q : Fin 4 → Fin 4 → Fin 4 → E4 → C4) (B : ℝ), 0 ≤ B →
  (MemLp v 2 volume ∧ (eLpNorm v 2 volume).toReal ≤ B) →
  (∀ j, MemLp (U j) 2 volume ∧ firstWeakJet v (U j) j ∧
    (eLpNorm (U j) 2 volume).toReal ≤ B) →
  (∀ j k, MemLp (D j k) 2 volume ∧ firstWeakJet (U j) (D j k) k ∧
    (eLpNorm (D j k) 2 volume).toReal ≤ B) →
  (∀ j k i, MemLp (Q j k i) 2 volume ∧ firstWeakJet (D j k) (Q j k i) i ∧
    (eLpNorm (Q j k i) 2 volume).toReal ≤ B) →
  ∀ c : ℝ,
  letI : InnerProductSpace ℝ C4 := InnerProductSpace.complexToReal
  ∃ a : List (Fin 4) → Lp C4 2 (volume.restrict O),
    let a' := fun w => c • a w
    OrderedWeakJets O 3 a ∧ OrderedWeakJets O 3 a' ∧
    ⇑(a []) =ᵐ[volume.restrict O] v ∧
    ⇑(a' []) =ᵐ[volume.restrict O] (fun x => c • v x) ∧
    ∀ w : List (Fin 4), w.length ≤ 3 → ‖a w‖ ≤ B ∧ ‖a' w‖ ≤ |c| * B := one_complex_residual_row_and_its_rescaling_use_the_same_ordered_jets

end KnotHolonomy.ProofExecution20261113.OriginalOneComplexResidualRowAndItsRescalingUseTheSameOrderedJets
