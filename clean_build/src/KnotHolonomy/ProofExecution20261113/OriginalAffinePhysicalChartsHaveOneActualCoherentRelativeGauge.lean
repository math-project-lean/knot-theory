import KnotHolonomy.ProofExecution20261113.OriginalAdjointTransportDeterminesTheActualSpecialUnitaryCocycle
import KnotHolonomy.ProofExecution20261113.OriginalSmoothPhysicalAdjointFramesInduceOneActualRelativeGaugeLaw
import KnotHolonomy.ProofExecution20261113.OriginalOverlappingCoordinatesTransferEveryActualWeakGaugeRow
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
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalAdjointTransportDeterminesTheActualSpecialUnitaryCocycle
open OriginalSmoothPhysicalAdjointFramesInduceOneActualRelativeGaugeLaw
open OriginalOverlappingCoordinatesTransferEveryActualWeakGaugeRow

namespace KnotHolonomy.ProofExecution20261113.OriginalAffinePhysicalChartsHaveOneActualCoherentRelativeGauge

theorem one_actual_transport_cancels_on_triples_and_gives_every_ordered_relative_equation_in_the_changed_coordinates :
  ∀ (H : OpenPartialHomeomorph E4 E4) (O : Set E4)
    (τ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V),
    let ν := (volume : Measure E4).restrict O
    let F := fun x => (τ x).toContinuousLinearEquiv.toContinuousLinearMap
    let P := fun (i j : Fin 4) (x : E4) =>
      (fderiv ℝ (fun z => H z) x (S4StereographicMetric.basis i)).ofLp j
    let Y := fun (b : Fin 4 → E4 → V) (i : Fin 4) (x : E4) =>
      τ x (∑ j : Fin 4, P i j x • b j (H x)) + r i x
    ContDiffOn ℝ ∞ H H.source → ContDiffOn ℝ ∞ H.symm H.target →
    IsOpen O → O ⊆ Ball → closure O ⊆ H.source → H '' closure O ⊆ Ball →
    ContDiffOn ℝ ∞ F H.source →
    (∀ᵐ x ∂ν, ∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
      ∀ a : V, matrixRead (τ x a) = D * matrixRead a * star D) →
    (∀ᵐ x ∂ν, ∀ (i : Fin 4) (a : V),
      (fderiv ℝ F x (S4StereographicMetric.basis i)) a = bracket (τ x a) (r i x)) →
    ∃ (T : E4 → Matrix2 →L[ℝ] Matrix2) (Ψ : E4 → SU2 → SU2),
      ContDiffOn ℝ ∞ T H.source ∧
      (∀ x (a : V), T x (matrixRead a) = matrixRead (τ x a)) ∧
      (∀ᵐ x ∂ν, (∀ u : SU2, T x (u : Matrix2) = (Ψ x u : Matrix2)) ∧
        (∀ D E : Matrix2, T x (D * E) = T x D * T x E) ∧
        ((∀ u v : SU2, (Ψ x) (u * v⁻¹) = (Ψ x) u * ((Ψ x) v)⁻¹) ∧
        (∀ D : Matrix2, D * star D = 1 →
          (∀ a : V, matrixRead ((τ x) a) = D * matrixRead a * star D) →
          ∀ u : SU2, ((Ψ x) u : Matrix2) = D * (u : Matrix2) * star D) ∧
        ∀ (σ : V ≃ₗᵢ[ℝ] V) (P Q : Matrix2 →L[ℝ] Matrix2) (Φ Χ : SU2 → SU2),
          (∀ a : V, P (matrixRead a) = matrixRead (σ a)) →
          (∀ a : V, Q (matrixRead a) = matrixRead ((τ x) (σ a))) →
          (∀ u : SU2, P (u : Matrix2) = (Φ u : Matrix2)) →
          (∀ u : SU2, Q (u : Matrix2) = (Χ u : Matrix2)) →
          (∀ D E : Matrix2, P (D * E) = P D * P E) →
          (∀ D E : Matrix2, Q (D * E) = Q D * Q E) →
          (∀ u, (Ψ x) (Φ u) = Χ u) ∧
          ∀ u v z : SU2, (u * ((Ψ x) v)⁻¹) * (Ψ x) (v * (Φ z)⁻¹) = u * (Χ z)⁻¹)) ∧
      ∀ (G G' : GaugeSecondJet) (U Z : E4 → SU2) (A B a b : Fin 4 → E4 → V),
        let h := overlapGaugeValue U (fun x => Ψ x (Z (H x)))
        (∀ᵐ x ∂ν, ∀ i, A i x = Y B i x) →
        weakMatrixSecond G → ((fun x => G.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
        (∀ᵐ x ∂μ, ∀ i, G.2.1 i x =
          (U x : Matrix2) * matrixRead (A i x) - matrixRead (a i x) * (U x : Matrix2)) →
        weakMatrixSecond G' → ((fun x => G'.1 x) =ᵐ[μ] fun x => (Z x : Matrix2)) →
        (∀ᵐ x ∂μ, ∀ i, G'.2.1 i x =
          (Z x : Matrix2) * matrixRead (B i x) - matrixRead (b i x) * (Z x : Matrix2)) →
        (∀ i, MemLp (a i) ⊤ ν ∧ MemLp (Y b i) ⊤ ν) →
        (∀ x, h x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧ MemLp h ⊤ ν ∧
        ∀ i, MemLp (overlapRelativeRow h a (Y b) i) ⊤ ν ∧
          overlapWeakDerivative O h (overlapRelativeRow h a (Y b) i) i := by
  intro H O τ r ν F P Y hH hInv hO hBall hsource himage hF hphys hbracket
  -- Choose the transport once, before introducing either gauge.
  obtain ⟨T, Ψ, hsmooth, hread, hlaws, hrelative⟩ :=
    the_same_smooth_adjoint_transport_supplies_every_relative_gauge_and_its_actual_ordered_weak_rows
      O H.source τ r hO hBall H.open_source hsource hF hphys hbracket
  refine ⟨T, Ψ, hsmooth, hread, ?_, ?_⟩
  · filter_upwards [hlaws] with x hx
    obtain ⟨hgroup, hmul, _⟩ := hx
    refine ⟨hgroup, hmul, ?_⟩
    exact the_same_adjoint_transport_agrees_with_every_actual_frame_and_cancels_on_triple_overlaps
      (τ x) (T x) (Ψ x) (hread x) hgroup hmul
  -- The coordinate change transports the two connection rows with the
  -- same Jacobian as the weak derivative of the second gauge.
  have hpull :=
    (a_genuine_smooth_change_transfers_the_original_matrix_rows_and_the_same_weak_gauge_equation
      H O hH hInv hO hBall hsource).2
  intro G G' U Z A B a b h hA hG hU hrow hG' hZ hrow' hLp
  let W : E4 → SU2 := fun x => Z (H x)
  let Q : Fin 4 → E4 → Matrix2 :=
    fun i x => ∑ j : Fin 4, P i j x • G'.2.1 j (H x)
  let pull : (Fin 4 → E4 → V) → Fin 4 → E4 → V :=
    fun C i x => ∑ j : Fin 4, P i j x • C j (H x)
  obtain ⟨hW, hQ, htransformed⟩ :=
    hpull G' Z B b himage hG' hZ hrow'
  have hQrow : ∀ᵐ x ∂ν, ∀ i, Q i x =
      (W x : Matrix2) * matrixRead (pull B i x) -
        matrixRead (pull b i x) * (W x : Matrix2) :=
    htransformed
  -- The affine correction is added after pulling back, for both B and b.
  have hbase : ∀ᵐ x ∂ν, ∀ i, A i x = τ x (pull B i x) + r i x := hA
  have hbound : ∀ i, MemLp (a i) ⊤ ν ∧
      MemLp (fun x => τ x (pull b i x) + r i x) ⊤ ν := hLp
  obtain ⟨_, _, htop, hweak, _⟩ :=
    hrelative G U W Q A (pull B) a (pull b)
      hbase hG hU hrow hW hQ hQrow hbound
  refine ⟨?_, htop, hweak⟩
  intro x
  exact (U x * (Ψ x (W x))⁻¹ : SU2).property

end KnotHolonomy.ProofExecution20261113.OriginalAffinePhysicalChartsHaveOneActualCoherentRelativeGauge
