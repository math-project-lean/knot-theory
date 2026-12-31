import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative
import KnotHolonomy.ProofExecution20261113.OriginalChangedGaugeFramesKeepTheSameActualRelativeEquation
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open ASDSectors (SU2Model)
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup
open OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative
open OriginalChangedGaugeFramesKeepTheSameActualRelativeEquation
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothPhysicalAdjointFramesInduceOneActualRelativeGaugeLaw

private theorem conjugate_product (D : Matrix2) (hd : star D * D = 1)
    (P Q : Matrix2) :
    D * (P * Q) * star D = (D * P * star D) * (D * Q * star D) := by
  rw [← mul_assoc (D * P * star D) (D * Q) (star D),
    ← mul_assoc (D * P * star D) D Q, mul_assoc (D * P) (star D) D,
    hd, mul_one, mul_assoc D P Q]

private theorem conjugate_special (D : Matrix2)
    (hd : star D * D = 1) (he : D * star D = 1) (u : SU2) :
    D * (u : Matrix2) * star D ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  obtain ⟨hu, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp u.property
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · apply Matrix.mem_unitaryGroup_iff.mpr
    have hs : star (D * (u : Matrix2) * star D) = D * star (u : Matrix2) * star D := by
      rw [star_mul, star_star, star_mul, mul_assoc]
    rw [hs, ← conjugate_product D hd, Matrix.mem_unitaryGroup_iff.mp hu, mul_one, he]
  · rw [Matrix.det_mul, Matrix.det_mul, hdet, mul_one, ← Matrix.det_mul, he, Matrix.det_one]

private def specialValue (P : Matrix2) : SU2 := by
  classical
  exact if hp : P ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ then ⟨P, hp⟩ else 1

private theorem transport_conjugation (T : Matrix2 →L[ℝ] Matrix2)
    (σ : V ≃ₗᵢ[ℝ] V) (D : Matrix2) (he : D * star D = 1)
    (hσ : ∀ a : V, matrixRead (σ a) = D * matrixRead a * star D)
    (hspan : ∀ P : Matrix2, ∃ (c : ℂ) (a b : V),
      P = c • (1 : Matrix2) + matrixRead a + Complex.I • matrixRead b)
    (hpack : ∀ (c : ℂ) (a b : V),
      T (c • (1 : Matrix2) + matrixRead a + Complex.I • matrixRead b) =
        c • (1 : Matrix2) + matrixRead (σ a) + Complex.I • matrixRead (σ b)) :
    ∀ P : Matrix2, T P = D * P * star D := by
  intro P
  obtain ⟨c, a, b, rfl⟩ := hspan P
  rw [hpack, hσ, hσ]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, he]

private theorem transport_special (T : Matrix2 →L[ℝ] Matrix2)
    (D : Matrix2) (hd : star D * D = 1) (he : D * star D = 1)
    (hT : ∀ P : Matrix2, T P = D * P * star D) (u : SU2) :
    T (u : Matrix2) = (specialValue (T (u : Matrix2)) : Matrix2) := by
  rw [hT]
  unfold specialValue
  rw [dite_eq_left (conjugate_special D hd he u)]


theorem the_same_smooth_adjoint_transport_supplies_every_relative_gauge_and_its_actual_ordered_weak_rows :
  ∀ (O W : Set E4) (τ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V),
    let ν := (volume : Measure E4).restrict O
    let F := fun x => (τ x).toContinuousLinearEquiv.toContinuousLinearMap
    IsOpen O → O ⊆ Ball → IsOpen W → closure O ⊆ W → ContDiffOn ℝ ∞ F W →
    (∀ᵐ x ∂ν, ∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
      ∀ a : V, matrixRead (τ x a) = D * matrixRead a * star D) →
    (∀ᵐ x ∂ν, ∀ (i : Fin 4) (a : V),
      (fderiv ℝ F x (S4StereographicMetric.basis i)) a = bracket (τ x a) (r i x)) →
    ∃ (T : E4 → Matrix2 →L[ℝ] Matrix2) (Ψ : E4 → SU2 → SU2),
      ContDiffOn ℝ ∞ T W ∧
      (∀ x (v : V), T x (matrixRead v) = matrixRead (τ x v)) ∧
      (∀ᵐ x ∂ν, (∀ u : SU2, T x (u : Matrix2) = (Ψ x u : Matrix2)) ∧
        (∀ D E : Matrix2, T x (D * E) = T x D * T x E) ∧
        (∀ (i : Fin 4) (D : Matrix2), (fderiv ℝ T x (S4StereographicMetric.basis i)) D =
          T x D * matrixRead (r i x) - matrixRead (r i x) * T x D)) ∧
      ∀ (G : GaugeSecondJet) (U Z : E4 → SU2) (Q : Fin 4 → E4 → Matrix2)
        (A B a b : Fin 4 → E4 → V),
        let Z' := fun x => Ψ x (Z x)
        let y := fun (i : Fin 4) x => τ x (b i x) + r i x
        let h := overlapGaugeValue U Z'
        let R := fun i x => (fderiv ℝ T x (S4StereographicMetric.basis i)) (Z x : Matrix2) + T x (Q i x)
        (∀ᵐ x ∂ν, ∀ i, A i x = τ x (B i x) + r i x) →
        weakMatrixSecond G → ((fun x => G.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
        (∀ᵐ x ∂μ, ∀ i, G.2.1 i x =
          (U x : Matrix2) * matrixRead (A i x) - matrixRead (a i x) * (U x : Matrix2)) →
        MemLp (fun x => (Z x : Matrix2)) ⊤ ν →
        (∀ i, MemLp (Q i) 2 ν ∧ overlapWeakDerivative O (fun x => (Z x : Matrix2)) (Q i) i) →
        (∀ᵐ x ∂ν, ∀ i, Q i x =
          (Z x : Matrix2) * matrixRead (B i x) - matrixRead (b i x) * (Z x : Matrix2)) →
        (∀ i, MemLp (a i) ⊤ ν ∧ MemLp (y i) ⊤ ν) →
        (∀ i, MemLp (R i) 2 ν ∧ overlapWeakDerivative O (fun x => (Z' x : Matrix2)) (R i) i) ∧
        (∀ᵐ x ∂ν, ∀ i, R i x = (Z' x : Matrix2) * matrixRead (A i x) -
          matrixRead (y i x) * (Z' x : Matrix2)) ∧
        MemLp h ⊤ ν ∧
        (∀ i, MemLp (overlapRelativeRow h a y i) ⊤ ν ∧
          overlapWeakDerivative O h (overlapRelativeRow h a y i) i) ∧
        ∀ (J K : Fin 4 → Fin 4 → E4 → V),
          (∀ j i, MemLp (J j i) 6 ν ∧ MemLp (K j i) 6 ν ∧
            overlapWeakDerivative O (fun x => matrixRead (a i x)) (fun x => matrixRead (J j i x)) j ∧
            overlapWeakDerivative O (fun x => matrixRead (y i x)) (fun x => matrixRead (K j i x)) j) →
          overlapRelativeW26 O h a y J K := by
  intro O W τ r ν F hO hBall hW hcl hF hunit hder
  obtain ⟨hspan, T, hT, hread, hpack, hdT⟩ :=
    a_smooth_adjoint_frame_extends_to_all_complex_matrices_with_the_same_differentiated_commutator
      W τ hW hF
  let Ψ : E4 → SU2 → SU2 := fun x u => specialValue (T x (u : Matrix2))
  have hOae : ∀ᵐ x ∂ν, x ∈ O := ae_restrict_mem hO.measurableSet
  have hall : ∀ᵐ x ∂ν, (∀ u : SU2, T x (u : Matrix2) = (Ψ x u : Matrix2)) ∧
      (∀ D E : Matrix2, T x (D * E) = T x D * T x E) ∧
      (∀ (i : Fin 4) (D : Matrix2), (fderiv ℝ T x (S4StereographicMetric.basis i)) D =
        T x D * matrixRead (r i x) - matrixRead (r i x) * T x D) := by
    filter_upwards [hOae, hunit, hder] with x hx hu hd
    obtain ⟨D, hleft, hright, hσ⟩ := hu
    have hc := transport_conjugation (T x) (τ x) D hright hσ hspan (hpack x)
    refine ⟨transport_special (T x) D hleft hright hc, ?_, ?_⟩
    · intro P Q
      rw [hc, hc, hc]
      exact conjugate_product D hleft P Q
    · intro i
      exact hdT x (hcl (subset_closure hx)) (S4StereographicMetric.basis i) (r i x) (hd i)
  refine ⟨T, Ψ, hT, hread, hall, ?_⟩
  intro G U Z Q A B a b Z' y h R hA hG hU hrow hZ hQ hrel hLp
  refine the_transported_gauge_cancels_the_same_original_connection_and_gives_its_relative_first_and_second_rows
    O W T τ r G U Z Z' Q A B a b hO hBall hW hcl hT hG hU hrow hZ hQ hrel ?_ hLp
  filter_upwards [hall, hA] with x hx ha
  exact ⟨hx.1 (Z x), hx.2.1, hread x, ha, hx.2.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalSmoothPhysicalAdjointFramesInduceOneActualRelativeGaugeLaw
