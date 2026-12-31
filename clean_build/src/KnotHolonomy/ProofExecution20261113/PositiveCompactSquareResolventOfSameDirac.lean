import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Compact

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.PositiveCompactSquareResolventOfSameDirac

universe u

open Set Complex Submodule
open scoped _root_.Topology InnerProductSpace

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B456:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "ACTUAL_ADJOINT_START"

private theorem actual_resolvent_adjoint
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (RPlus RMinus : H →L[ℂ] H)
    (hG : D.graph.adjoint = D.graph)
    (hGraph : ∀ x : H, (RPlus x, x - Complex.I • RPlus x) ∈ D.graph ∧
      (RMinus x, x + Complex.I • RMinus x) ∈ D.graph) :
    RPlus.adjoint = RMinus := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hMinus : (RMinus y, y + Complex.I • RMinus y) ∈ D.graph.adjoint := by
    rw [hG]
    exact (hGraph y).2
  have h := (Submodule.mem_adjoint_iff D.graph (RMinus y, y + Complex.I • RMinus y)).1
    hMinus (RPlus x) (x - Complex.I • RPlus x) (hGraph x).1
  change inner ℂ (x - Complex.I • RPlus x) (RMinus y) -
    inner ℂ (RPlus x) (y + Complex.I • RMinus y) = 0 at h
  rw [inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right] at h
  have hStar : starRingEnd ℂ Complex.I = -Complex.I := by
    apply Complex.ext <;> simp
  rw [hStar, neg_mul, sub_neg_eq_add] at h
  exact (add_right_cancel (sub_eq_zero.mp h)).symm

run_cmd recordBoundary "ACTUAL_ADJOINT_END"
run_cmd recordBoundary "ACTUAL_SQUARE_GRAPH_START"

private theorem actual_square_graph
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : H →ₗ.[ℂ] H) (RPlus RMinus : H →L[ℂ] H)
    (hGraph : ∀ x : H, (RPlus x, x - Complex.I • RPlus x) ∈ D.graph ∧
      (RMinus x, x + Complex.I • RMinus x) ∈ D.graph)
    (hLeft : ∀ y t : H, (y, t) ∈ D.graph →
      RPlus (t + Complex.I • y) = y ∧ RMinus (t - Complex.I • y) = y) :
    ∀ x y : H, RMinus (RPlus x) = y ↔
      ∃ z : H, (y, z) ∈ D.graph ∧ (z, x - y) ∈ D.graph := by
  intro x y
  constructor
  · rintro rfl
    let r := RPlus x
    let y := RMinus r
    let z := r + Complex.I • y
    have hy : (y, z) ∈ D.graph := (hGraph r).2
    have hr : (r, x - Complex.I • r) ∈ D.graph := (hGraph x).1
    have hz := D.graph.add_mem hr (D.graph.smul_mem Complex.I hy)
    change (z, (x - Complex.I • r) + Complex.I • (r + Complex.I • y)) ∈ D.graph at hz
    have hSecond : (x - Complex.I • r) + Complex.I • (r + Complex.I • y) = x - y := by
      rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    rw [hSecond] at hz
    exact ⟨z, hy, hz⟩
  · rintro ⟨z, hy, hz⟩
    have hp := D.graph.sub_mem hz (D.graph.smul_mem Complex.I hy)
    change (z - Complex.I • y, (x - y) - Complex.I • z) ∈ D.graph at hp
    have hArg : (x - y) - Complex.I • z + Complex.I • (z - Complex.I • y) = x := by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    have hPlus := (hLeft _ _ hp).1
    rw [hArg] at hPlus
    rw [hPlus]
    exact (hLeft _ _ hy).2

run_cmd recordBoundary "ACTUAL_SQUARE_GRAPH_END"
run_cmd recordBoundary "PUBLIC_POSITIVE_COMPACT_SQUARE_START"

theorem original_positive_compact_square_resolvent_of_same_dirac :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : H →ₗ.[ℂ] H) (RPlus RMinus : H →L[ℂ] H),
  Dense (D.domain : Set H) → D.adjoint = D →
  IsCompactOperator RPlus → IsCompactOperator RMinus →
  (∀ x : H, (RPlus x, x - Complex.I • RPlus x) ∈ D.graph ∧
    (RMinus x, x + Complex.I • RMinus x) ∈ D.graph) →
  (∀ y t : H, (y, t) ∈ D.graph →
    RPlus (t + Complex.I • y) = y ∧ RMinus (t - Complex.I • y) = y) →
  (∀ x : H, ‖RPlus x‖ ≤ ‖x‖ ∧ ‖RMinus x‖ ≤ ‖x‖) →
  let K := RMinus.comp RPlus;
  RPlus.adjoint = RMinus ∧
  RPlus.comp RMinus = K ∧
  K.IsPositive ∧ IsSelfAdjoint K ∧ IsCompactOperator K ∧ Function.Injective K ∧
  (∀ x : H, inner ℂ x (K x) = inner ℂ (RPlus x) (RPlus x)) ∧
  (∀ x : H, ‖K x‖ ≤ ‖x‖) ∧
  ∀ x y : H, K x = y ↔
    ∃ z : H, (y, z) ∈ D.graph ∧ (z, x - y) ∈ D.graph := by
  intro H _ _ _ D RPlus RMinus hDense hSelf _hCompactPlus hCompactMinus hGraph hLeft hNorm
  dsimp only
  let K := RMinus.comp RPlus
  have hG : D.graph.adjoint = D.graph := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hDense, hSelf]
  have hAdj : RPlus.adjoint = RMinus := actual_resolvent_adjoint D RPlus RMinus hG hGraph
  have hSquare (x y : H) : K x = y ↔
      ∃ z : H, (y, z) ∈ D.graph ∧ (z, x - y) ∈ D.graph :=
    actual_square_graph D RPlus RMinus hGraph hLeft x y
  have hComm : RPlus.comp RMinus = K := by
    apply ContinuousLinearMap.ext
    intro x
    let r := RMinus x
    let y := RPlus r
    let z := r - Complex.I • y
    have hy : (y, z) ∈ D.graph := (hGraph r).1
    have hr : (r, x + Complex.I • r) ∈ D.graph := (hGraph x).2
    have hz := D.graph.sub_mem hr (D.graph.smul_mem Complex.I hy)
    change (z, (x + Complex.I • r) - Complex.I • (r - Complex.I • y)) ∈ D.graph at hz
    have hSecond : (x + Complex.I • r) - Complex.I • (r - Complex.I • y) = x - y := by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
      abel
    rw [hSecond] at hz
    exact ((hSquare x y).2 ⟨z, hy, hz⟩).symm
  have hPositive : K.IsPositive := by
    change (RMinus.comp RPlus).IsPositive
    rw [← hAdj]
    exact RPlus.isPositive_adjoint_comp_self
  have hPlusInj : Function.Injective RPlus := by
    intro x y h
    have hSnd := D.mem_graph_snd_inj (hGraph x).1 (hGraph y).1 h
    rw [h] at hSnd
    simpa only [sub_add_cancel] using congrArg (fun z : H => z + Complex.I • RPlus y) hSnd
  have hMinusInj : Function.Injective RMinus := by
    intro x y h
    have hSnd := D.mem_graph_snd_inj (hGraph x).2 (hGraph y).2 h
    rw [h] at hSnd
    exact add_right_cancel hSnd
  refine ⟨hAdj, hComm, hPositive, hPositive.isSelfAdjoint, hCompactMinus.comp_clm RPlus,
    hMinusInj.comp hPlusInj, ?_, ?_, hSquare⟩
  · intro x
    change inner ℂ x (RMinus (RPlus x)) = inner ℂ (RPlus x) (RPlus x)
    rw [← hAdj, ContinuousLinearMap.adjoint_inner_right]
  · intro x
    exact ((hNorm (RPlus x)).2).trans (hNorm x).1

run_cmd recordBoundary "PUBLIC_POSITIVE_COMPACT_SQUARE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.PositiveCompactSquareResolventOfSameDirac
