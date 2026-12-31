import KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalExteriorCoulombGaugeHasItsActualL2Rows

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ weakJet)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open OriginalH1GaugeHasItsActualWeakSecondJet (MatrixThirdJet GaugeSecondJet weakMatrixSecond)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualGaugeRows)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (ReverseGaugeRows)

def ExpectedWholeB2587 : Prop :=
  ∀ (v : MatrixThirdJet) (U : E4 → SU2) (before after : Fin 4 → E4 → V)
    (beforeJet afterJet : Fin 4 → Fin 4 → E4 → V),
    weakJet v →
    ((fun x : E4 => v.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
    (∀ᵐ x ∂μ, actualGaugeRows (U x)
      (fun i => before i x) (fun k i => beforeJet k i x)
      (fun i => v.2.1 i x) (fun k i => v.2.2 i k x)
      (fun i => after i x) (fun k i => afterJet k i x)) →
    ∃ G : GaugeSecondJet,
      weakMatrixSecond G ∧
      ((fun x : E4 => G.1 x) =ᵐ[μ] fun x => v.1 x) ∧
      ((fun x : E4 => G.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) ∧
      (∀ i, (fun x : E4 => G.2.1 i x) =ᵐ[μ] fun x => v.2.1 i x) ∧
      (∀ i j, (fun x : E4 => G.2.2 i j x) =ᵐ[μ] fun x => v.2.2 i j x) ∧
      (∀ᵐ x ∂μ, ReverseGaugeRows (U x)
        (fun i => before i x) (fun k i => beforeJet k i x)
        (fun i => G.2.1 i x) (fun k i => G.2.2 i k x)
        (fun i => after i x) (fun k i => afterJet k i x))

open Filter
open scoped ENNReal

open private descendMatrixJet same_weak_matrix_tests from
  KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet
open private finiteP3P2_read from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace

set_option maxHeartbeats 1200000 in
theorem the_same_exterior_coulomb_gauge_has_its_actual_l2_rows : ExpectedWholeB2587 := by
  intro v U before after beforeJet afterJet hWeak hU hGauge
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let G := descendMatrixJet v
  have hValue : (fun x : E4 => G.1 x) =ᵐ[μ] fun x => v.1 x := finiteP3P2_read μ v.1
  have hFirst (i : Fin 4) : (fun x : E4 => G.2.1 i x) =ᵐ[μ] fun x => v.2.1 i x :=
    finiteP3P2_read μ (v.2.1 i)
  have hSecond (i j : Fin 4) : (fun x : E4 => G.2.2 i j x) =ᵐ[μ] fun x => v.2.2 i j x :=
    finiteP3P2_read μ (v.2.2 i j)
  refine ⟨G, same_weak_matrix_tests v hWeak, hValue, hValue.trans hU, hFirst, hSecond, ?_⟩
  have hAllFirst : ∀ᵐ x ∂μ, ∀ i : Fin 4, G.2.1 i x = v.2.1 i x := ae_all_iff.mpr hFirst
  have hAllSecond : ∀ᵐ x ∂μ, ∀ i j : Fin 4, G.2.2 i j x = v.2.2 i j x :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hSecond i)
  filter_upwards [hGauge, hAllFirst, hAllSecond] with x hx hf hs
  have hFirstRead : (fun i => G.2.1 i x) = fun i => v.2.1 i x := funext hf
  have hSecondRead : (fun k i => G.2.2 i k x) = fun k i => v.2.2 i k x :=
    funext fun k => funext fun i => hs i k
  rw [hFirstRead, hSecondRead]
  exact OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.the_same_gauge_rows_recover_their_actual_derivatives
    (U x) (fun i => before i x) (fun k i => beforeJet k i x)
    (fun i => v.2.1 i x) (fun k i => v.2.2 i k x)
    (fun i => after i x) (fun k i => afterJet k i x) hx

end KnotHolonomy.ProofExecution20261113.OriginalExteriorCoulombGaugeHasItsActualL2Rows
