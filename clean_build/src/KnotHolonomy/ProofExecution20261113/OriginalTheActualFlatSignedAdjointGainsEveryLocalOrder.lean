import KnotHolonomy.ProofExecution20261113.OriginalOneSupportedPhysicalAdjointGainsAllTheActualOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalOneCompactAdjointGainGivesTheSameLocalJetsWithoutSupport

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (V C End signedPrincipal)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open scoped Topology ContDiff InnerProductSpace BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open OriginalOneSupportedPhysicalAdjointGainsAllTheActualOrderedWeakJets
open OriginalOneCompactAdjointGainGivesTheSameLocalJetsWithoutSupport
open private bodyLattice from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualFlatSignedAdjointGainsEveryLocalOrder

/-- The adjoint equation on the physical window supplies jets of every
order on the inner compact set, with no support hypothesis on either input. -/
theorem flat_signed_adjoint_gains_every_local_order :
    ∀ (O K : Set V), IsOpen O → IsCompact (closure O) → IsCompact K → K ⊆ O →
      O ⊆ {x : V | ∀ j : Fin 4, x.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
    ∀ χ : V → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      K ⊆ interior {x | χ x = 1} →
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    ∀ (A : Fin 4 → V → End) (B : V → End) (_hA : ∀ j, ContDiff ℝ ∞ (A j)),
      (∀ j n x, A j (x + bodyLattice n) = A j x) →
    ∀ (_hB : ContDiff ℝ ∞ B),
      (∀ n x, B (x + bodyLattice n) = B x) →
      (∀ j x, ‖A j x - signedPrincipal 1 ε j‖ ≤ 1 / 16) →
    let μ := (volume : Measure V).restrict O
    let H := Lp C 2 μ
    let Adj := fun u g : H =>
      ∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
        (∫ z, ⟪(∑ j, A j z (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
          B z (v z), u z⟫_ℝ ∂μ) = ∫ z, ⟪v z, g z⟫_ℝ ∂μ
    ∀ L : Set V, IsCompact L → L ⊆ interior K →
      ∀ r : ℕ, ∃ D > (0 : ℝ), ∀ (y : H) (rhs : List (Fin 4) → H),
        OrderedWeakJets O r rhs → Adj y (rhs []) →
        ∃ jets : List (Fin 4) → H, OrderedWeakJets O (r+1) jets ∧
          ((fun x => jets [] x) =ᵐ[μ.restrict L] fun x => y x) ∧
          ∀ word : List (Fin 4), word.length ≤ r+1 →
            ‖jets word‖ ≤ D * (‖y‖ +
              ∑ a : (Σ k : Fin (r+1), Fin k.val → Fin 4), ‖rhs (List.ofFn a.2)‖) := by
  intro O K hO hOc hK hKO hBox χ hχ hc hs hone ε hSign A B hA hAp hB hBp hSmall
  exact compact_gain_gives_local_jets O hO hOc A B hA hB K hK hKO
    (supported_adjoint_gains_all_ordered_weak_jets O K hO hOc hK hKO hBox
      χ hχ hc hs hone ε hSign A B hA hAp hB hBp hSmall)

private theorem checkedExpected :
  ∀ (O K : Set V), IsOpen O → IsCompact (closure O) → IsCompact K → K ⊆ O →
      O ⊆ {x : V | ∀ j : Fin 4, x.ofLp j ∈ Ioo (-Real.pi) Real.pi} →
    ∀ χ : V → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      K ⊆ interior {x | χ x = 1} →
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    ∀ (A : Fin 4 → V → End) (B : V → End) (_hA : ∀ j, ContDiff ℝ ∞ (A j)),
      (∀ j n x, A j (x + bodyLattice n) = A j x) →
    ∀ (_hB : ContDiff ℝ ∞ B),
      (∀ n x, B (x + bodyLattice n) = B x) →
      (∀ j x, ‖A j x - signedPrincipal 1 ε j‖ ≤ 1 / 16) →
    let μ := (volume : Measure V).restrict O
    let H := Lp C 2 μ
    let Adj := fun u g : H =>
      ∀ v : V → C, (ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O) →
        (∫ z, ⟪(∑ j, A j z (fderiv ℝ v z (EuclideanSpace.single j (1 : ℝ)))) +
          B z (v z), u z⟫_ℝ ∂μ) = ∫ z, ⟪v z, g z⟫_ℝ ∂μ
    ∀ L : Set V, IsCompact L → L ⊆ interior K →
      ∀ r : ℕ, ∃ D > (0 : ℝ), ∀ (y : H) (rhs : List (Fin 4) → H),
        OrderedWeakJets O r rhs → Adj y (rhs []) →
        ∃ jets : List (Fin 4) → H, OrderedWeakJets O (r+1) jets ∧
          ((fun x => jets [] x) =ᵐ[μ.restrict L] fun x => y x) ∧
          ∀ word : List (Fin 4), word.length ≤ r+1 →
            ‖jets word‖ ≤ D * (‖y‖ +
              ∑ a : (Σ k : Fin (r+1), Fin k.val → Fin 4), ‖rhs (List.ofFn a.2)‖) := flat_signed_adjoint_gains_every_local_order

end KnotHolonomy.ProofExecution20261113.OriginalTheActualFlatSignedAdjointGainsEveryLocalOrder
