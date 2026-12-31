import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalDelayedOverlapLimitsKeepTheirActualShiftedRepresentatives

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits (ExhaustedOverlapRowsOf)

def ExpectedActualDelayedOverlapLimitsKeepTheirSameShiftedRepresentatives : Prop :=
  ∀ (I : Type u) (W : I → Set E4) (K : I → ℕ → Set E4)
    (h : I → ℕ → E4 → Matrix2) (D : I → ℕ → Fin 4 → E4 → Matrix2)
    (L : ∀ i n, OverlapWindowLimit (K i n))
    (H : I → E4 → Matrix2) (DH : I → Fin 4 → E4 → Matrix2)
    (g : ℕ → ℕ) (start q : I → ℕ),
    (∀ i, start i ≤ q i) →
    ExhaustedOverlapRowsOf W K
      (fun i n => h i (g (start i + n))) (fun i n => D i (g (start i + n))) L H DH →
    let shifted := fun (i : I) (n : ℕ) => q i - start i + n
    let L' := fun (i : I) (j : ℕ) =>
      (⟨(L i j).rep ∘ shifted i, (L i j).firstRep ∘ shifted i, (L i j).value,
        (L i j).firstValue⟩ : OverlapWindowLimit (K i j))
    ExhaustedOverlapRowsOf W K
      (fun i n => h i (g (q i + n))) (fun i n => D i (g (q i + n))) L' H DH

open private overlapWindowLimit_subsequence from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence

theorem the_actual_delayed_overlap_limits_keep_their_same_shifted_representatives :
    ExpectedActualDelayedOverlapLimitsKeepTheirSameShiftedRepresentatives.{u} := by
  intro I W K h D L H DH g start q hLate hRows
  dsimp only
  rcases hRows with ⟨hLocal, hH, hDH, hValue, hFirstValue⟩
  refine ⟨?_, hH, hDH, hValue, hFirstValue⟩
  intro i j
  let shift (n : ℕ) : ℕ := q i - start i + n
  have hStrict : StrictMono shift := fun _ _ hlt => Nat.add_lt_add_left hlt _
  have hStage (n : ℕ) : start i + shift n = q i + n := by
    dsimp only [shift]
    rw [← Nat.add_assoc, Nat.add_sub_of_le (hLate i)]
  have hSource : (fun n => h i (g (start i + n))) ∘ shift = fun n => h i (g (q i + n)) :=
    funext fun n => congrArg (h i ∘ g) (hStage n)
  have hDerivative : (fun n => D i (g (start i + n))) ∘ shift = fun n => D i (g (q i + n)) :=
    funext fun n => congrArg (D i ∘ g) (hStage n)
  have hWindow := overlapWindowLimit_subsequence (hLocal i j) hStrict
  rw [hSource, hDerivative] at hWindow
  exact hWindow

end KnotHolonomy.ProofExecution20261113.OriginalDelayedOverlapLimitsKeepTheirActualShiftedRepresentatives
