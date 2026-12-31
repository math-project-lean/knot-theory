import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsTransferThroughTheirSmoothPhysicalFrame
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
open OriginalWeakGaugeRowsTransferThroughTheirSmoothPhysicalFrame
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
private abbrev secondMatrixOpGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] secondMatrixOpGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalChangedGaugeFramesKeepTheSameActualRelativeEquation

private lemma replace_weak_value {O : Set E4} {f g D : E4 → Matrix2}
    {i : Fin 4} (hf : overlapWeakDerivative O f D i)
    (he : f =ᵐ[volume.restrict O] g) :
    overlapWeakDerivative O g D i := by
  intro φ hφ hc hs
  obtain ⟨hD, hF, hI⟩ := hf φ hφ hc hs
  have hd : (fun x => direction φ i x • f x) =ᵐ[volume.restrict O]
      fun x => direction φ i x • g x :=
    he.mono fun x hx => congrArg (fun M : Matrix2 => direction φ i x • M) hx
  have hn : (fun x => ‖direction φ i x • f x‖) =ᵐ[volume.restrict O]
      fun x => ‖direction φ i x • g x‖ :=
    hd.mono fun _ hx => congrArg (fun M : Matrix2 => ‖M‖) hx
  exact ⟨hD, hF.congr hn, hI.trans (congrArg Neg.neg (integral_congr_ae hd))⟩

private lemma changed_row_identity
    (T L : Matrix2 →L[ℝ] Matrix2) (τ : V ≃ₗᵢ[ℝ] V)
    (Z Z' Q : Matrix2) (A B b r : V)
    (hQ : Q = Z * matrixRead B - matrixRead b * Z)
    (hZ : T Z = Z')
    (hm : ∀ D E : Matrix2, T (D * E) = T D * T E)
    (hv : ∀ v : V, T (matrixRead v) = matrixRead (τ v))
    (hA : A = τ B + r)
    (hL : ∀ D : Matrix2, L D = T D * matrixRead r - matrixRead r * T D) :
    L Z + T Q = Z' * matrixRead A - matrixRead (τ b + r) * Z' := by
  obtain ⟨_, _, hplus, _, _⟩ :=
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  have hTQ : T Q = Z' * matrixRead (τ B) - matrixRead (τ b) * Z' := by
    rw [hQ, map_sub, hm, hm, hZ, hv, hv]
  have hLZ : L Z = Z' * matrixRead r - matrixRead r * Z' := by
    rw [hL, hZ]
  rw [hTQ, hLZ, hA, hplus, hplus, mul_add, add_mul]
  abel

private lemma star_memLp {ν : Measure E4} {f : E4 → Matrix2} {p : ℝ≥0∞}
    (hf : MemLp f p ν) :
    MemLp (fun x => star (f x)) p ν := by
  obtain ⟨_, S, _, _, hS, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have he : (fun x => star (f x)) = fun x => S (f x) :=
    funext fun x => (hS (f x)).symm
  rw [he]
  have hm : AEStronglyMeasurable (fun x => S (f x)) ν :=
    S.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  exact hf.of_le_mul (c := ‖S‖) hm
    (Eventually.of_forall fun x => S.le_opNorm (f x))

private lemma inverse_value (U : SU2) :
    (↑(U⁻¹ : SU2) : Matrix2) = star (U : Matrix2) := by
  have hleft : (↑(U⁻¹ : SU2) : Matrix2) * (U : Matrix2) = 1 := by
    change ((U⁻¹ * U : SU2) : Matrix2) = 1
    simp
  calc
    (↑(U⁻¹ : SU2) : Matrix2) =
        (↑(U⁻¹ : SU2) : Matrix2) * 1 := (mul_one _).symm
    _ = (↑(U⁻¹ : SU2) : Matrix2) * ((U : Matrix2) * star (U : Matrix2)) := by
      rw [Unitary.mul_star_self_of_mem U.property.1]
    _ = star (U : Matrix2) := by rw [← mul_assoc, hleft, one_mul]

private lemma relative_product_with_local_rows
    (O : Set E4) (U Z' : E4 → SU2) (P R : Fin 4 → E4 → Matrix2)
    (hO : IsOpen O) (hOB : O ⊆ Ball) :
    let ν := (volume : Measure E4).restrict O
    MemLp (fun x => (U x : Matrix2)) ⊤ ν →
    MemLp (fun x => (Z' x : Matrix2)) ⊤ ν →
    (∀ i, MemLp (P i) 2 ν ∧
      overlapWeakDerivative O (fun x => (U x : Matrix2)) (P i) i) →
    (∀ i, MemLp (R i) 2 ν ∧
      overlapWeakDerivative O (fun x => (Z' x : Matrix2)) (R i) i) →
    MemLp (overlapGaugeValue U Z') ⊤ ν ∧
      ∀ i, overlapWeakDerivative O (overlapGaugeValue U Z')
        (overlapGaugeProductRow U Z' P R i) i := by
  intro ν hU hZ hP hR
  let F := fun x => (U x : Matrix2)
  let H := fun x => (↑((Z' x)⁻¹ : SU2) : Matrix2)
  let S := fun i x => star (R i x)
  have hH : H = fun x => star (Z' x : Matrix2) :=
    funext fun x => inverse_value (Z' x)
  have hHtop : MemLp H ⊤ ν := by
    rw [hH]
    exact star_memLp hZ
  have hS (i : Fin 4) : MemLp (S i) 2 ν :=
    star_memLp (hR i).1
  have hHw (i : Fin 4) : overlapWeakDerivative O H (S i) i := by
    rw [hH]
    exact the_actual_weak_matrix_star_keeps_its_transposed_derivative
      O (fun x => (Z' x : Matrix2)) (R i) i (hR i).2
  have hprod (i : Fin 4) :
      MemLp (fun x => F x * H x) ⊤ ν ∧
      MemLp (fun x => P i x * H x + F x * S i x) 2 ν ∧
      overlapWeakDerivative O (fun x => F x * H x)
        (fun x => P i x * H x + F x * S i x) i :=
    the_actual_bounded_weak_matrix_product_keeps_its_ordered_derivative
      O 2 F H (P i) (S i) i hO hOB (Or.inl rfl)
      hU hHtop (hP i).1 (hS i) (hP i).2 (hHw i)
  exact ⟨(hprod 0).1, fun i => (hprod i).2.2⟩

theorem the_transported_gauge_cancels_the_same_original_connection_and_gives_its_relative_first_and_second_rows :
  ∀ (O W : Set E4) (T : E4 → Matrix2 →L[ℝ] Matrix2)
    (τ : E4 → V ≃ₗᵢ[ℝ] V) (r : Fin 4 → E4 → V)
    (G : GaugeSecondJet) (U Z Z' : E4 → SU2) (Q : Fin 4 → E4 → Matrix2)
    (A B a b : Fin 4 → E4 → V),
    let ν := (volume : Measure E4).restrict O
    let y := fun (i : Fin 4) x => τ x (b i x) + r i x
    let h := overlapGaugeValue U Z'
    let R := fun i x => (fderiv ℝ T x (S4StereographicMetric.basis i)) (Z x : Matrix2) + T x (Q i x)
    IsOpen O → O ⊆ Ball → IsOpen W → closure O ⊆ W → ContDiffOn ℝ ∞ T W →
    weakMatrixSecond G → ((fun x => G.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
    (∀ᵐ x ∂μ, ∀ i, G.2.1 i x =
      (U x : Matrix2) * matrixRead (A i x) - matrixRead (a i x) * (U x : Matrix2)) →
    MemLp (fun x => (Z x : Matrix2)) ⊤ ν →
    (∀ i, MemLp (Q i) 2 ν ∧ overlapWeakDerivative O (fun x => (Z x : Matrix2)) (Q i) i) →
    (∀ᵐ x ∂ν, ∀ i, Q i x =
      (Z x : Matrix2) * matrixRead (B i x) - matrixRead (b i x) * (Z x : Matrix2)) →
    (∀ᵐ x ∂ν, T x (Z x : Matrix2) = (Z' x : Matrix2) ∧
      (∀ D E : Matrix2, T x (D * E) = T x D * T x E) ∧
      (∀ v : V, T x (matrixRead v) = matrixRead (τ x v)) ∧
      (∀ i, A i x = τ x (B i x) + r i x) ∧
      (∀ (i : Fin 4) (D : Matrix2), (fderiv ℝ T x (S4StereographicMetric.basis i)) D =
        T x D * matrixRead (r i x) - matrixRead (r i x) * T x D)) →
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
  intro O W T τ r G U Z Z' Q A B a b ν y h R
    hO hOB hW hcl hT hG hU hGP hZ hQ hQB hframe hay
  let z := fun x => (Z x : Matrix2)
  let z' := fun x => (Z' x : Matrix2)
  let zT := fun x => T x (z x)
  have htransport :
      MemLp zT ⊤ ν ∧
      ∀ i, MemLp (R i) 2 ν ∧ overlapWeakDerivative O zT (R i) i :=
    a_smooth_physical_change_of_frame_transfers_the_matrix_gauge_and_its_actual_weak_first_rows
      O W T z Q hO hOB hW hcl hT hZ hQ
  have hvalue : zT =ᵐ[ν] z' :=
    hframe.mono fun _ hx => hx.1
  have hZ'top : MemLp z' ⊤ ν := htransport.1.ae_eq hvalue
  have hR (i : Fin 4) :
      MemLp (R i) 2 ν ∧ overlapWeakDerivative O z' (R i) i := by
    obtain ⟨hi, hw⟩ := htransport.2 i
    exact ⟨hi, replace_weak_value hw hvalue⟩
  have hRA : ∀ᵐ x ∂ν, ∀ i,
      R i x = (Z' x : Matrix2) * matrixRead (A i x) -
        matrixRead (y i x) * (Z' x : Matrix2) := by
    filter_upwards [hQB, hframe] with x hQx hFx
    obtain ⟨hZx, hm, hv, hAB, hdT⟩ := hFx
    intro i
    exact changed_row_identity
      (T x) (fderiv ℝ T x (S4StereographicMetric.basis i)) (τ x)
      (Z x : Matrix2) (Z' x : Matrix2) (Q i x)
      (A i x) (B i x) (b i x) (r i x)
      (hQx i) hZx hm hv (hAB i) (hdT i)
  refine ⟨hR, hRA, ?_⟩
  let P := fun (i : Fin 4) (x : E4) => G.2.1 i x
  let D := overlapGaugeProductRow U Z' P R
  obtain ⟨hUtop, hP⟩ :=
    the_actual_weak_gauges_restrict_to_their_original_overlap
      O G U hO hOB hG hU
  have hlocal :
      MemLp h ⊤ ν ∧ ∀ i, overlapWeakDerivative O h (D i) i :=
    relative_product_with_local_rows O U Z' P R hO hOB
      hUtop hZ'top hP hR
  have hle : ν ≤ μ := Measure.restrict_mono hOB le_rfl
  have hPA : ∀ᵐ x ∂ν, ∀ i,
      P i x = (U x : Matrix2) * matrixRead (A i x) -
        matrixRead (a i x) * (U x : Matrix2) :=
    ae_mono hle hGP
  have hcancel : ∀ᵐ x ∂ν, ∀ i, D i x = overlapRelativeRow h a y i x :=
    the_actual_two_gauge_rows_cancel_the_same_original_connection
      O U Z' A a y P R hPA hRA
  have hrows (i : Fin 4) :
      overlapWeakDerivative O h (D i) i ∧ D i =ᵐ[ν] overlapRelativeRow h a y i :=
    ⟨hlocal.2 i, hcancel.mono fun _ hx => hx i⟩
  obtain ⟨_, hfirst⟩ :=
    the_actual_relative_rows_are_its_bounded_weak_first_jet
      O h a y D hO hOB hlocal.1 hay hrows
  refine ⟨hlocal.1, fun i => ⟨(hfirst i).1, (hfirst i).2.2⟩, ?_⟩
  intro J K hJK
  exact the_actual_relative_first_row_differentiates_to_its_ordered_second_row
    O h a y J K hO hOB hlocal.1 hay (fun i => (hfirst i).2) hJK

end KnotHolonomy.ProofExecution20261113.OriginalChangedGaugeFramesKeepTheSameActualRelativeEquation
