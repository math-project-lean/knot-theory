import KnotHolonomy.ProofExecution20261113.PositiveCompactSquareResolventOfSameDirac
import KnotHolonomy.ProofExecution20261113.SameDiracCompleteCountableHilbertEigenbasis

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.SameDiracResolventsToCompleteHilbertEigensystem

universe u

open Set Filter LinearMap Module Complex
open scoped _root_.Topology InnerProductSpace

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B469:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "ACTUAL_GRAPH_LEFT_INVERSE_START"

private theorem actual_shift_left_value
    {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : H →ₗ.[ℂ] H) (a : ℂ) (S : H →L[ℂ] D.graph) (R : H →L[ℂ] H) :
    let j : D.graph →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp D.graph.subtypeL
    let F : D.graph →L[ℂ] H := (ContinuousLinearMap.snd ℂ H H).comp D.graph.subtypeL
    R = j.comp S → (∀ w : D.graph, S (F w + a • j w) = w) →
    ∀ y t : H, (y, t) ∈ D.graph → R (t + a • y) = y := by
  intro j F hR hLeft y t hPair
  let w : D.graph := ⟨(y, t), hPair⟩
  calc
    R (t + a • y) = j (S (F w + a • j w)) :=
      congrArg (fun L : H →L[ℂ] H => L (t + a • y)) hR
    _ = j w := congrArg j (hLeft w)
    _ = y := rfl

run_cmd recordBoundary "ACTUAL_GRAPH_LEFT_INVERSE_END"
run_cmd recordBoundary "PUBLIC_SAME_RESOLVENT_EIGENSYSTEM_START"

theorem original_same_dirac_imaginary_inverses_give_full_hilbert_eigensystem :
∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : H →ₗ.[ℂ] H),
  Dense (D.domain : Set H) → D.adjoint = D →
  let G := D.graph;
  let j : G →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp G.subtypeL;
  let F : G →L[ℂ] H := (ContinuousLinearMap.snd ℂ H H).comp G.subtypeL;
  let Shift := fun (a : ℂ) (S : H →L[ℂ] G) (R : H →L[ℂ] H) =>
    (∀ x : H, F (S x) + a • j (S x) = x) ∧
    (∀ w : G, S (F w + a • j w) = w) ∧
    (∀ x : H, ‖S x‖ ≤ ‖x‖) ∧
    R = j.comp S ∧ IsCompactOperator R ∧
    (∀ x : H, (R x, x - a • R x) ∈ D.graph) ∧
    (∀ x : H, ‖R x‖ ≤ ‖x‖);
  (∀ a : ℂ, a = Complex.I ∨ a = -Complex.I →
    ∃ (S : H →L[ℂ] G) (R : H →L[ℂ] H), Shift a S R) →
  ∃ (SPlus SMinus : H →L[ℂ] G) (RPlus RMinus : H →L[ℂ] H),
    Shift Complex.I SPlus RPlus ∧ Shift (-Complex.I) SMinus RMinus ∧
    let K := RMinus.comp RPlus;
  RPlus.adjoint = RMinus ∧
  RPlus.comp RMinus = K ∧
  K.IsPositive ∧ IsSelfAdjoint K ∧ IsCompactOperator K ∧ Function.Injective K ∧
  (∀ x : H, inner ℂ x (K x) = inner ℂ (RPlus x) (RPlus x)) ∧
  (∀ x : H, ‖K x‖ ≤ ‖x‖) ∧
  (∀ x y : H, K x = y ↔
    ∃ z : H, (y, z) ∈ D.graph ∧ (z, x - y) ∈ D.graph) ∧
  (let E := fun t : ℝ => Module.End.eigenspace K.toLinearMap (t : ℂ);
  let T := {t : ℝ // 0 < t ∧ t ≤ 1 ∧ Module.End.HasEigenvalue K.toLinearMap (t : ℂ)};
  let I := Σ t : T, Fin (Module.finrank ℂ (E t.1));
  Countable I ∧
  (∀ ε : ℝ, 0 < ε → Set.Finite {t : ℝ | ε ≤ t ∧ Module.End.HasEigenvalue K.toLinearMap (t : ℂ)}) ∧
  ∃ (b : HilbertBasis I ℂ H) (ev : I → ℝ),
    ∀ j : I,
      K (b j) = (j.1.1 : ℂ) • b j ∧
      (b j, (ev j : ℂ) • b j) ∈ D.graph ∧
      (ev j) ^ 2 = (j.1.1)⁻¹ - 1) := by
  intro H _ _ _ D hDense hSelf G j F Shift hShifts
  obtain ⟨SPlus, RPlus, hPlus⟩ := hShifts Complex.I (Or.inl rfl)
  obtain ⟨SMinus, RMinus, hMinus⟩ := hShifts (-Complex.I) (Or.inr rfl)
  refine ⟨SPlus, SMinus, RPlus, RMinus, hPlus, hMinus, ?_⟩
  rcases hPlus with ⟨_, hLeftPlus, _, hValuePlus, hCompactPlus, hGraphPlus, hNormPlus⟩
  rcases hMinus with ⟨_, hLeftMinus, _, hValueMinus, hCompactMinus, hGraphMinus, hNormMinus⟩
  have hRight (x : H) :
      (RPlus x, x - Complex.I • RPlus x) ∈ D.graph ∧
      (RMinus x, x + Complex.I • RMinus x) ∈ D.graph :=
    ⟨hGraphPlus x, by simpa only [neg_smul, sub_neg_eq_add] using hGraphMinus x⟩
  have hLeft (y t : H) (hPair : (y, t) ∈ D.graph) :
      RPlus (t + Complex.I • y) = y ∧ RMinus (t - Complex.I • y) = y := by
    refine ⟨actual_shift_left_value D Complex.I SPlus RPlus hValuePlus hLeftPlus y t hPair, ?_⟩
    simpa only [neg_smul, ← sub_eq_add_neg] using
      actual_shift_left_value D (-Complex.I) SMinus RMinus hValueMinus hLeftMinus y t hPair
  obtain ⟨hAdj, hComm, hPositive, hSelfK, hCompactK, hInjK, hInner, hNormK, hGraphK⟩ :=
    PositiveCompactSquareResolventOfSameDirac.original_positive_compact_square_resolvent_of_same_dirac
      H D RPlus RMinus hDense hSelf hCompactPlus hCompactMinus hRight hLeft
      (fun x => ⟨hNormPlus x, hNormMinus x⟩)
  let K : H →L[ℂ] H := RMinus.comp RPlus
  exact ⟨hAdj, hComm, hPositive, hSelfK, hCompactK, hInjK, hInner, hNormK, hGraphK,
    SameDiracCompleteCountableHilbertEigenbasis.original_same_dirac_has_complete_countable_hilbert_eigenbasis
      H D K hDense hSelf hPositive hCompactK hInjK hNormK hGraphK⟩

run_cmd recordBoundary "PUBLIC_SAME_RESOLVENT_EIGENSYSTEM_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.SameDiracResolventsToCompleteHilbertEigensystem
