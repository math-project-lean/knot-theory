import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothOverlapTransportsEveryMatrixRowAndTheSameCoefficientSequence

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000

open Set Filter MeasureTheory
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace ContDiff Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)

local notation "X" => EuclideanSpace ℝ (Fin 4)
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalRawAndNormalizedMatricesShareTheSameSmoothOverlapTransport

open KnotHolonomy.ProofExecution20261113.OriginalOneSmoothOverlapTransportsEveryMatrixRowAndTheSameCoefficientSequence
open private matrix_pull_rows from KnotHolonomy.ProofExecution20261113.OriginalOneSmoothOverlapTransportsEveryMatrixRowAndTheSameCoefficientSequence

theorem raw_and_normalized_matrices_share_the_same_smooth_overlap_transport :
  ∀ (F : OpenPartialHomeomorph X X),
    ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    ∀ T : X → Matrix2 →L[ℝ] Matrix2, ContDiffOn ℝ ∞ T F.source →
    ∀ O : Set X, IsOpen O → O ⊆ F.source → O ⊆ Metric.ball (0 : X) 1 →
    ∀ b : Fin 4 → X → Matrix2, (∀ i, ContDiffOn ℝ ∞ (b i) F.source) →
    ∀ (g : ℕ → X → Matrix2) (a A c : Fin 4 → ℕ → X → Matrix2),
    (∀ n i, ContinuousOn (A i n) O) →
    (∀ n j, ContinuousOn (a j n) (F '' O)) →
    (∀ᵐ z ∂volume.restrict O, ∀ M N, T z (M*N) = T z M * T z N) →
    (∀ᵐ z ∂volume.restrict O, ∀ i M,
      fderiv ℝ T z (EuclideanSpace.single i (1 : ℝ)) M = T z M * b i z - b i z * T z M) →
    (∀ n, ∀ᵐ z ∂volume.restrict O, ∀ i,
      A i n z = T z (∑ j : Fin 4,
        (fderiv ℝ (fun w => F w) z (EuclideanSpace.single i (1 : ℝ))).ofLp j •
          a j n (F z)) + b i z) →
    (∀ n, ∀ y ∈ F '' O, StrongWithRowsAt 3 y (fun _ => g n)) →
    (∀ n, ∀ y ∈ F '' O, ∀ j,
      fderiv ℝ (g n) y (EuclideanSpace.single j (1 : ℝ)) +
        c j n y * g n y = g n y * a j n y) →
    (∀ y ∈ F '' O, ∀ j, StrongReadAt 3 y (c j)) →
    ∀ g₀ : X → Matrix2, (∀ y ∈ F '' O, StrongWithRowsAt 3 y (fun _ => g₀)) →
    let Z₀ := fun z => T z (g₀ (F z))
    let Z := fun n z => T z (g n (F z))
    let d := fun (i : Fin 4) n z => T z (∑ j : Fin 4,
      (fderiv ℝ (fun w => F w) z (EuclideanSpace.single i (1 : ℝ))).ofLp j •
        c j n (F z)) + b i z
    (∀ x ∈ O, StrongWithRowsAt 3 x (fun _ => Z₀)) ∧
    (∀ n, ∀ x ∈ O, StrongWithRowsAt 3 x (fun _ => Z n)) ∧
    (∀ x ∈ O, ∀ i, StrongReadAt 3 x (d i)) ∧
    ∀ n, ∀ x ∈ O, ∀ i, fderiv ℝ (Z n) x (EuclideanSpace.single i (1 : ℝ)) +
      d i n x * Z n x = Z n x * A i n x := by
  intro F hF hi T hT O ho hos hball b hb g a A c hA ha hm hd he hg heq hc g₀ hg₀ Z₀ Z d
  refine ⟨?_, one_smooth_overlap_transports_every_matrix_row_and_the_same_coefficient_sequence
    F hF hi T hT O ho hos hball b hb g a A c hA ha hm hd he hg heq hc⟩
  intro x hx
  exact matrix_pull_rows F hF hi x (hball hx) (hos hx) T hT g₀ (hg₀ (F x) ⟨x, hx, rfl⟩)

private theorem checkedExpected :
  ∀ (F : OpenPartialHomeomorph X X),
    ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    ∀ T : X → Matrix2 →L[ℝ] Matrix2, ContDiffOn ℝ ∞ T F.source →
    ∀ O : Set X, IsOpen O → O ⊆ F.source → O ⊆ Metric.ball (0 : X) 1 →
    ∀ b : Fin 4 → X → Matrix2, (∀ i, ContDiffOn ℝ ∞ (b i) F.source) →
    ∀ (g : ℕ → X → Matrix2) (a A c : Fin 4 → ℕ → X → Matrix2),
    (∀ n i, ContinuousOn (A i n) O) →
    (∀ n j, ContinuousOn (a j n) (F '' O)) →
    (∀ᵐ z ∂volume.restrict O, ∀ M N, T z (M*N) = T z M * T z N) →
    (∀ᵐ z ∂volume.restrict O, ∀ i M,
      fderiv ℝ T z (EuclideanSpace.single i (1 : ℝ)) M = T z M * b i z - b i z * T z M) →
    (∀ n, ∀ᵐ z ∂volume.restrict O, ∀ i,
      A i n z = T z (∑ j : Fin 4,
        (fderiv ℝ (fun w => F w) z (EuclideanSpace.single i (1 : ℝ))).ofLp j •
          a j n (F z)) + b i z) →
    (∀ n, ∀ y ∈ F '' O, StrongWithRowsAt 3 y (fun _ => g n)) →
    (∀ n, ∀ y ∈ F '' O, ∀ j,
      fderiv ℝ (g n) y (EuclideanSpace.single j (1 : ℝ)) +
        c j n y * g n y = g n y * a j n y) →
    (∀ y ∈ F '' O, ∀ j, StrongReadAt 3 y (c j)) →
    ∀ g₀ : X → Matrix2, (∀ y ∈ F '' O, StrongWithRowsAt 3 y (fun _ => g₀)) →
    let Z₀ := fun z => T z (g₀ (F z))
    let Z := fun n z => T z (g n (F z))
    let d := fun (i : Fin 4) n z => T z (∑ j : Fin 4,
      (fderiv ℝ (fun w => F w) z (EuclideanSpace.single i (1 : ℝ))).ofLp j •
        c j n (F z)) + b i z
    (∀ x ∈ O, StrongWithRowsAt 3 x (fun _ => Z₀)) ∧
    (∀ n, ∀ x ∈ O, StrongWithRowsAt 3 x (fun _ => Z n)) ∧
    (∀ x ∈ O, ∀ i, StrongReadAt 3 x (d i)) ∧
    ∀ n, ∀ x ∈ O, ∀ i, fderiv ℝ (Z n) x (EuclideanSpace.single i (1 : ℝ)) +
      d i n x * Z n x = Z n x * A i n x := raw_and_normalized_matrices_share_the_same_smooth_overlap_transport

end KnotHolonomy.ProofExecution20261113.OriginalRawAndNormalizedMatricesShareTheSameSmoothOverlapTransport
