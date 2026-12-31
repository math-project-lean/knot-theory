import KnotHolonomy.ProofExecution20261113.OriginalCoulombBracketHasItsActualTraceAndLinearizedRows
import KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 205000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombVariationUsesItsActualSignedNeumannInverse

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Sphere μ σ MetricField)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (Jet weakJet)
open OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications (FirstJet)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows (BoundaryValue Value TraceJet SameTraceGraph derivative)
open OriginalSignedCoulombRowsAreClosedUnderTheirActualStrongValues (ResidualRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

def ExpectedActualSignedRoughDerivativeUsesItsSameNeumannInverse : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (FirstJet V)) (tr : X →L[ℝ] BoundaryValue)
    (W : Submodule ℝ (Jet V)) (avg : W →L[ℝ] V),
    actualTraceGraph X tr → (W : Set (Jet V)) = {d | weakJet d} →
    ∀ (Tr : Submodule ℝ TraceJet) (defect : (Value × Tr) →L[ℝ] V)
      (G : MetricField) (R : ℝ → (Fin 4 → X) →L[ℝ] LinearMap.ker defect.toLinearMap),
      SameTraceGraph Tr → ResidualRows X tr Tr defect G R →
      let W₀ := LinearMap.ker avg.toLinearMap
      let Y₀ := LinearMap.ker defect.toLinearMap
      ∀ (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
        let Gᵣ : MetricField := fun x => G (r • x)
        ∀ (a : Fin 4 → X) (grad H : W₀ →L[ℝ] (Fin 4 → X))
          (c : Fin 4 → Lp V 4 μ) (L : W₀ →L[ℝ] Y₀) (K : Y₀ →L[ℝ] W₀),
          R r a = 0 →
          (∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => ∑ j : Fin 4, Gᵣ x i j • (a j).val.1 x) →
          (∀ (u : W₀) i, (grad u i).val = (u.val.val.2.1 i, u.val.val.2.2 i)) →
          (∀ (u : W₀) i,
            ((fun x : E4 => (H u i).val.1 x) =ᵐ[μ]
              fun x => u.val.val.2.1 i x + bracket ((a i).val.1 x) (u.val.val.1 x)) ∧
            ∀ k, (fun x : E4 => (H u i).val.2 k x) =ᵐ[μ] fun x =>
              u.val.val.2.2 i k x + bracket ((a i).val.2 k x) (u.val.val.1 x) +
                bracket ((a i).val.1 x) (u.val.val.2.1 k x)) →
          (∀ u : W₀,
            ((fun x : E4 => (L u).val.1 x) =ᵐ[μ] fun x =>
              (∑ i : Fin 4, ∑ j : Fin 4,
                (derivative (fun y : E4 => Gᵣ y i j) i x • u.val.val.2.1 j x +
                  Gᵣ x i j • u.val.val.2.2 j i x)) +
                ∑ i : Fin 4, bracket (c i x) (u.val.val.2.1 i x)) ∧
            ((fun θ : Sphere => (L u).val.2.val.1 θ) =ᵐ[σ] fun θ =>
              -(∑ i : Fin 4, ∑ j : Fin 4,
                ((θ : E4) i * Gᵣ (θ : E4) i j) • tr (grad u j) θ))) →
          L.comp K = ContinuousLinearMap.id ℝ Y₀ →
          K.comp L = ContinuousLinearMap.id ℝ W₀ →
          (R r).comp H = L ∧
          ((R r).comp H).comp K = ContinuousLinearMap.id ℝ Y₀ ∧
          K.comp ((R r).comp H) = ContinuousLinearMap.id ℝ W₀


open OriginalUnitBallGaugeResidualHasItsActualSignedRows (bulkRead signedBoundaryRead metricConormal)
open OriginalCoulombBracketHasItsActualTraceAndLinearizedRows
  (the_same_actual_coulomb_linearization_has_its_same_signed_rows)

open private trace_ext from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallGaugeResidualHasItsActualSignedRows

set_option Elab.async false
set_option maxRecDepth 8192

private theorem signed_boundary_as_double_sum (G : MetricField) (b : Fin 4 → BoundaryValue)
    (θ : Sphere) :
    signedBoundaryRead G b θ =
      -(∑ i : Fin 4, ∑ j : Fin 4, ((θ : E4) i * G (θ : E4) i j) • b j θ) := by
  unfold signedBoundaryRead metricConormal
  simp only [Finset.sum_smul]
  exact congrArg Neg.neg (Finset.sum_comm (f := fun j i => ((θ : E4) i * G (θ : E4) i j) • b j θ))

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_signed_rough_derivative_uses_its_actual_neumann_inverse :
    ExpectedActualSignedRoughDerivativeUsesItsSameNeumannInverse := by
  intro X tr W avg hTrace hW Tr defect G R hTr hRows
  dsimp only
  intro r hr a grad H c L K hZero hC hGrad hH hL hLeft hRight
  let Gᵣ : MetricField := fun x => G (r • x)
  obtain ⟨hValue, hBoundary⟩ := hRows r hr a
  have hZeroValue : (fun x : E4 => (R r a).val.1 x) =ᵐ[μ] (0 : E4 → V) := by
    rw [hZero]
    exact Lp.coeFn_zero V 3 μ
  have hZeroTrace : (fun θ : Sphere => (R r a).val.2.val.1 θ) =ᵐ[σ] (0 : Sphere → V) := by
    rw [hZero]
    exact Lp.coeFn_zero V 3 σ
  have hBulkZero : bulkRead Gᵣ (fun j => (a j).val) =ᵐ[μ] (0 : E4 → V) :=
    hValue.symm.trans hZeroValue
  have hBoundaryZero : signedBoundaryRead Gᵣ (fun j => tr (a j)) =ᵐ[σ] (0 : Sphere → V) :=
    hBoundary.symm.trans hZeroTrace
  have hEq : (R r).comp H = L := by
    apply ContinuousLinearMap.ext
    intro u
    change R r (H u) = L u
    obtain ⟨hReadValue, hReadTrace⟩ := hRows r hr (H u)
    obtain ⟨hLinearValue, hLinearTrace⟩ :=
      the_same_actual_coulomb_linearization_has_its_same_signed_rows X tr W hTrace hW
        Gᵣ a (grad u) (H u) u.val c hC hBulkZero hBoundaryZero (hGrad u)
        (fun i => (hH u i).1) (fun i k => (hH u i).2 k)
    have hExpand :
        signedBoundaryRead Gᵣ (fun j => tr (grad u j)) =ᵐ[σ] fun θ : Sphere =>
          -(∑ i : Fin 4, ∑ j : Fin 4, ((θ : E4) i * Gᵣ (θ : E4) i j) • tr (grad u j) θ) :=
      Eventually.of_forall (signed_boundary_as_double_sum Gᵣ (fun j => tr (grad u j)))
    apply Subtype.ext
    apply Prod.ext
    · exact Lp.ext (hReadValue.trans (hLinearValue.trans (hL u).1.symm))
    · exact trace_ext hTr (Lp.ext (hReadTrace.trans
        (hLinearTrace.trans (hExpand.trans (hL u).2.symm))))
  exact ⟨hEq, hEq.symm ▸ hLeft, hEq.symm ▸ hRight⟩

end KnotHolonomy.ProofExecution20261113.OriginalCoulombVariationUsesItsActualSignedNeumannInverse
