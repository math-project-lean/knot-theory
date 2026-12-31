import KnotHolonomy.ProofExecution20261113.OriginalRoughPhysicalGaugeHasItsActualDifferential
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeCompositionPreservesItsActualRows

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open scoped KnotHolonomy.ProofExecution20261113.OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement
open scoped KnotHolonomy.ProofExecution20261113.OriginalRoughPhysicalGaugeHasItsActualDifferential
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000

namespace KnotHolonomy.ProofExecution20261113.OriginalRoughGaugeRetainsTheSuppliedPhysicalExponential

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ Jet weakJet)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)
open OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement (V σ)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows bracket matrixRead)
open OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications (FirstJet)
open OriginalRoughPhysicalGaugeHasItsActualDifferential (RoughGaugeOperations transform)
open OriginalWeakGaugeCompositionPreservesItsActualRows (RealizesGaugeAction)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

def ExpectedActualRoughGaugeRetainsItsSuppliedPhysicalExponential : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet V)) (Y : Submodule ℝ (Jet Matrix2)) [CompleteSpace Y]
    (Z : Submodule ℝ (FirstJet V)) (tr : Z →L[ℝ] Lp V 3 σ),
    (X : Set (Jet V)) = {a | weakJet a} →
    (Y : Set (Jet Matrix2)) = {a | weakJet a} →
    actualTraceGraph Z tr →
    ∀ (I : X →L[ℝ] Y) (G : X → Y) (U : X → E4 → SU2),
      (∀ ξ : X, (fun x : E4 => (I ξ).val.1 x) =ᵐ[μ] fun x => matrixRead (ξ.val.1 x)) →
      ContDiff ℝ ∞ G → HasFDerivAt G (-I) 0 → (∀ᵐ x ∂μ, (G 0).val.1 x = (1 : Matrix2)) →
      (∀ ξ, ((fun x : E4 => (G ξ).val.1 x) =ᵐ[μ] fun x => (U ξ x : Matrix2))) →
      ∃ (M : Submodule ℝ (FirstJet Matrix2)) (B : RoughGaugeOperations Y Z M),
        ContDiff ℝ ∞ (fun p : (Fin 4 → Z) × Y => transform B p.1 p.2) ∧
        RealizesGaugeAction Y Z (transform B) ∧
        let action := fun (a : Fin 4 → Z) (ξ : X) => transform B a (G ξ)
        ContDiff ℝ ∞ (fun p : (Fin 4 → Z) × X => action p.1 p.2) ∧
        (∀ (a : Fin 4 → Z) (ξ : X), ∀ᵐ x ∂μ,
          actualGaugeRows (U ξ x) (fun i => (a i).val.1 x) (fun k i => (a i).val.2 k x)
            (fun i => (G ξ).val.2.1 i x) (fun k i => (G ξ).val.2.2 i k x)
            (fun i => (action a ξ i).val.1 x) (fun k i => (action a ξ i).val.2 k x)) ∧
        ∀ a : Fin 4 → Z, action a 0 = a ∧
          ∃ H : X →L[ℝ] (Fin 4 → Z), HasFDerivAt (action a) H 0 ∧
            ∀ (ξ : X) (i : Fin 4),
              ((fun x : E4 => (H ξ i).val.1 x) =ᵐ[μ]
                fun x => ξ.val.2.1 i x + bracket ((a i).val.1 x) (ξ.val.1 x)) ∧
              ∀ k, (fun x : E4 => (H ξ i).val.2 k x) =ᵐ[μ]
                fun x => ξ.val.2.2 i k x + bracket ((a i).val.2 k x) (ξ.val.1 x) +
                  bracket ((a i).val.1 x) (ξ.val.2.1 k x)


set_option Elab.async false
set_option maxRecDepth 4096

open private actualAdjointMaps matrixFirstGraph firstPhysicalGraph buildOperations
  smooth_transform smooth_physical_action transform_rows action_at_zero gaugeVariation
  increment_mixed_rows variation_reads from
  KnotHolonomy.ProofExecution20261113.OriginalRoughPhysicalGaugeHasItsActualDifferential

set_option backward.isDefEq.respectTransparency true in
theorem the_same_rough_gauge_retains_its_supplied_physical_exponential :
    ExpectedActualRoughGaugeRetainsItsSuppliedPhysicalExponential := by
  intro X Y _ Z tr hX hY hZ I G U hI hG hDerivative hUnit hU
  obtain ⟨A⟩ := actualAdjointMaps
  obtain ⟨M, hM, _⟩ := matrixFirstGraph
  have hZ' := firstPhysicalGraph hZ
  obtain ⟨B, hB⟩ := buildOperations A hY hZ' hM
  have hReal : RealizesGaugeAction Y Z (transform B) := transform_rows A hB hY hM
  have hSmooth := smooth_physical_action B G hG
  refine ⟨M, B, smooth_transform B, hReal, hSmooth, ?_, ?_⟩
  · intro a ξ
    exact hReal (G ξ) (U ξ) (hU ξ) a
  · intro a
    obtain ⟨hAtZero, hActionDerivative⟩ := action_at_zero A hB hY hZ' hM I G a hI hDerivative hUnit
    refine ⟨hAtZero, gaugeVariation B I a, hActionDerivative, ?_⟩
    intro ξ i
    have hRows := increment_mixed_rows A hX hY I hI ξ
    exact variation_reads A hB I ξ (a i) i (hI ξ) hRows.1 hRows.2

#print axioms the_same_rough_gauge_retains_its_supplied_physical_exponential

end KnotHolonomy.ProofExecution20261113.OriginalRoughGaugeRetainsTheSuppliedPhysicalExponential

