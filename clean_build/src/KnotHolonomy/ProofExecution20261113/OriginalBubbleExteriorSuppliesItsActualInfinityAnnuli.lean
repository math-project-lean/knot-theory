import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms
import KnotHolonomy.ProofExecution20261113.OriginalBubbleInfinityHasItsActualASDTailEnergy
import KnotHolonomy.ProofExecution20261113.OriginalPuncturedASDRescalesItsActualSmallAnnulus

noncomputable section
open Set MeasureTheory Matrix
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalBubbleExteriorSuppliesItsActualInfinityAnnuli

open RoundS4CyclicGeometry (E4)
open S4StereographicTransitionPositive (transition jacobian)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V coordinateTwoSquare)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)

def ExpectedActualBubbleExteriorSuppliesItsSameInfinityAnnuli : Prop :=
  ∀ (ρ a b : ℝ) (A : Fin 4 → E4 → Matrix2) (Fv : Fin 4 → Fin 4 → E4 → V),
    let exterior := fun t : ℝ => {x : E4 | t < ‖x‖}
    let punctured := fun t : ℝ => {x : E4 | x ≠ 0 ∧ ‖x‖ < t⁻¹}
    let annulus := {x : E4 | a < ‖x‖ ∧ ‖x‖ < b}
    let C := fun i x => ∑ j : Fin 4, jacobian x j i • A j (transition x)
    let F := nativeMatrixCurvature A (fun j i => derivativeRow (A i) j)
    let Gv := fun i j x =>
      ∑ a : Fin 4, ∑ b : Fin 4, (jacobian x a i * jacobian x b j) • Fv a b (transition x)
    let energyF := fun x => coordinateTwoSquare (fun i j => Fv i j x)
    let energyG := fun x => coordinateTwoSquare (fun i j => Gv i j x)
    let scale := fun (r : ℝ) (x : E4) => r • x
    let Cᵣ := fun (r : ℝ) i x => r • C i (scale r x)
    let Gᵣ := fun (r : ℝ) i j x => r ^ 2 • Gv i j (scale r x)
    let Fᵣ := fun r => nativeMatrixCurvature (Cᵣ r) (fun j i => derivativeRow (Cᵣ r i) j)
    let energyᵣ := fun r x => coordinateTwoSquare (fun i j => Gᵣ r i j x)
    let asd := fun (H : Fin 4 → Fin 4 → Matrix2) =>
      ∀ p : Fin 6, H (pairFirst p) (pairSecond p) +
        H (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) = 0
    0 < ρ → 0 < a → a < b →
    (∀ i, ContDiffOn ℝ ∞ (A i) (exterior ρ)) →
    (∀ x ∈ exterior ρ, (∀ i j, matrixRead (Fv i j x) = F i j x ∧ Fv i j x = -Fv j i x) ∧
      ∀ p : Fin 6, Fv (pairFirst p) (pairSecond p) x +
        Fv (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0) →
    IntegrableOn energyF (exterior ρ) (volume : Measure E4) →
    (∀ t : ℝ, ρ ≤ t →
      IntegrableOn energyG (punctured t) (volume : Measure E4) ∧
      (∫ x in punctured t, energyG x ∂(volume : Measure E4)) =
        ∫ x in exterior t, energyF x ∂(volume : Measure E4)) ∧
    (∀ r : ℝ, 0 < r → r * b < ρ⁻¹ →
      IsOpen annulus ∧ MapsTo (scale r) annulus (punctured ρ) ∧
      (∀ i, ContDiffOn ℝ ∞ (Cᵣ r i) annulus) ∧
      (∀ x ∈ annulus,
        (∀ i j, matrixRead (Gᵣ r i j x) = Fᵣ r i j x ∧
          Gᵣ r i j x = -Gᵣ r j i x) ∧ asd (fun i j => Fᵣ r i j x)) ∧
      (∀ Q : Set E4, MeasurableSet Q → Q ⊆ annulus →
        IntegrableOn (energyᵣ r) Q (volume : Measure E4) ∧
        (∫ x in Q, energyᵣ r x ∂(volume : Measure E4)) =
          ∫ y in (scale r '' Q), energyG y ∂(volume : Measure E4))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ * b ≤ ρ⁻¹ ∧
      ∀ r : ℝ, 0 < r → r < δ →
        ∀ Q : Set E4, MeasurableSet Q → Q ⊆ annulus →
          0 ≤ (∫ x in Q, energyᵣ r x ∂(volume : Measure E4)) ∧
          (∫ x in Q, energyᵣ r x ∂(volume : Measure E4)) < ε


theorem the_actual_bubble_exterior_supplies_its_same_infinity_annuli :
    ExpectedActualBubbleExteriorSuppliesItsSameInfinityAnnuli := by
  intro ρ a b A Fv exterior punctured annulus C F Gv energyF energyG scale Cᵣ Gᵣ Fᵣ energyᵣ asd
    hρ ha hab hA hFv hEnergyF
  obtain ⟨hC, hGv, hTail⟩ :=
    OriginalBubbleInfinityHasItsActualASDTailEnergy.the_actual_bubble_infinity_has_its_same_asd_tail_energy
      ρ A Fv hρ hA hFv hEnergyF
  have hEnergyG : IntegrableOn energyG (punctured ρ) (volume : Measure E4) :=
    (hTail ρ le_rfl).1
  obtain ⟨hAnnuli, hSmall⟩ :=
    OriginalPuncturedASDRescalesItsActualSmallAnnulus.the_actual_punctured_asd_rescales_its_same_small_annulus
      (ρ⁻¹) a b C Gv (inv_pos.mpr hρ) ha hab hC hGv hEnergyG
  exact ⟨hTail, hAnnuli, hSmall⟩

end KnotHolonomy.ProofExecution20261113.OriginalBubbleExteriorSuppliesItsActualInfinityAnnuli
