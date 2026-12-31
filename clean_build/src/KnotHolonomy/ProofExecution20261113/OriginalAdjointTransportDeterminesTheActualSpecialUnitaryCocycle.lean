import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.EndFrameCutStabilizerPrimitive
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

namespace KnotHolonomy.ProofExecution20261113.OriginalAdjointTransportDeterminesTheActualSpecialUnitaryCocycle

open KnotHolonomy.Analysis.SU2AngularConnection (su2 mem_su2)
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- The scalar removed here is real. Consequently the extension can be
evaluated on the remaining matrix using only its real adjoint values. -/
private theorem split_actual_special_unitary (u : SU2) :
    ∃ (c : ℝ) (a : V), (u : Matrix2) = c • (1 : Matrix2) + matrixRead a := by
  let z : ℂ := (u : Matrix2) 0 0
  let w : ℂ := (u : Matrix2) 0 1
  let c : ℝ := z.re
  let J : Matrix2 := (u : Matrix2) - c • (1 : Matrix2)
  have hshape : (u : Matrix2) = !![z, w; -star w, star z] :=
    KnotHolonomy.Family.SU2NormalForm.matrix_shape u
  have h00 : J 0 0 = z - (c : ℂ) := by
    change ((u : Matrix2) - c • (1 : Matrix2)) 0 0 = _
    rw [hshape]
    simp [Complex.real_smul]
  have h01 : J 0 1 = w := by
    change ((u : Matrix2) - c • (1 : Matrix2)) 0 1 = _
    rw [hshape]
    simp
  have h10 : J 1 0 = -star w := by
    change ((u : Matrix2) - c • (1 : Matrix2)) 1 0 = _
    rw [hshape]
    simp
  have h11 : J 1 1 = star z - (c : ℂ) := by
    change ((u : Matrix2) - c • (1 : Matrix2)) 1 1 = _
    rw [hshape]
    simp [Complex.real_smul]
  have hdiag : star z - (c : ℂ) = -(z - (c : ℂ)) := by
    apply Complex.ext
    · simp [c]
    · simp [c]
  have hskew : Jᴴ = -J := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · change star (J 0 0) = -J 0 0
      rw [h00, star_sub]
      simpa [Complex.star_def] using hdiag
    · change star (J 1 0) = -J 0 1
      rw [h10, h01, star_neg, star_star]
    · change star (J 0 1) = -J 1 0
      rw [h01, h10, neg_neg]
    · change star (J 1 1) = -J 1 1
      rw [h11, star_sub, star_star, hdiag, neg_neg]
      simp
  have htrace : Matrix.trace J = 0 := by
    change (∑ i : Fin 2, J i i) = 0
    rw [Fin.sum_univ_two, h00, h11, hdiag, add_neg_cancel]
  let A : su2 := ⟨J, (mem_su2 J).mpr ⟨hskew, htrace⟩⟩
  let x := SU2HilbertTrace.toActual.symm A
  let a : V := _root_.KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelLinearEquiv.symm x
  have ha : _root_.KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelLinearEquiv a = x :=
    _root_.KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelLinearEquiv.apply_symm_apply x
  have hread : matrixRead a = J := by
    calc
      matrixRead a = SU2HilbertTrace.toMatrix (_root_.KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelLinearEquiv a) :=
        (_root_.KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelLinearEquiv_full_value a).symm
      _ = SU2HilbertTrace.toMatrix x := congrArg SU2HilbertTrace.toMatrix ha
      _ = J := SU2HilbertTrace.toMatrix_symm A
  refine ⟨c, a, ?_⟩
  calc
    (u : Matrix2) = J + c • (1 : Matrix2) :=
      (sub_add_cancel (u : Matrix2) (c • (1 : Matrix2))).symm
    _ = c • (1 : Matrix2) + J := add_comm _ _
    _ = c • (1 : Matrix2) + matrixRead a := by rw [hread]

/-- Multiplication on matrices restricts to multiplication on the specified
group values. Cancellation takes place in SU2, including at the identity. -/
private theorem restriction_laws
    (T : Matrix2 →L[ℝ] Matrix2) (Ψ : SU2 → SU2)
    (hgroup : ∀ u : SU2, T (u : Matrix2) = (Ψ u : Matrix2))
    (hmul : ∀ D E : Matrix2, T (D * E) = T D * T E) :
    T 1 = 1 ∧
    ∀ u v : SU2, Ψ (u * v⁻¹) = Ψ u * (Ψ v)⁻¹ := by
  have hprod (u v : SU2) : Ψ (u * v) = Ψ u * Ψ v := by
    apply Subtype.ext
    calc
      (Ψ (u * v) : Matrix2) = T ((u * v : SU2) : Matrix2) :=
        (hgroup (u * v)).symm
      _ = T ((u : Matrix2) * (v : Matrix2)) := rfl
      _ = T (u : Matrix2) * T (v : Matrix2) := hmul _ _
      _ = (Ψ u : Matrix2) * (Ψ v : Matrix2) := by
        rw [hgroup u, hgroup v]
      _ = ((Ψ u * Ψ v : SU2) : Matrix2) := rfl
  have hone : Ψ 1 = 1 := by
    apply mul_left_cancel (a := Ψ 1)
    calc
      Ψ 1 * Ψ 1 = Ψ (1 * 1) := (hprod 1 1).symm
      _ = Ψ 1 := by rw [one_mul]
      _ = Ψ 1 * 1 := (mul_one _).symm
  have hunit : T 1 = 1 := by
    calc
      T 1 = (Ψ 1 : Matrix2) := hgroup 1
      _ = ((1 : SU2) : Matrix2) := by rw [hone]
      _ = 1 := rfl
  have hinv (v : SU2) : Ψ (v⁻¹) = (Ψ v)⁻¹ := by
    have hright : Ψ v * Ψ (v⁻¹) = 1 := by
      calc
        Ψ v * Ψ (v⁻¹) = Ψ (v * v⁻¹) := (hprod v _).symm
        _ = Ψ 1 := by rw [mul_inv_cancel]
        _ = 1 := hone
    exact (inv_eq_of_mul_eq_one_right hright).symm
  refine ⟨hunit, ?_⟩
  intro u v
  calc
    Ψ (u * v⁻¹) = Ψ u * Ψ (v⁻¹) := hprod u (v⁻¹)
    _ = Ψ u * (Ψ v)⁻¹ := by rw [hinv v]

/-- An evaluation rule with an arbitrary output function on the adjoint
part, so that the same statement also handles a composite change. -/
private theorem evaluate_real_split
    (T : Matrix2 →L[ℝ] Matrix2) (f : V → V)
    (hone : T 1 = 1)
    (hadj : ∀ a : V, T (matrixRead a) = matrixRead (f a))
    (c : ℝ) (a : V) :
    T (c • (1 : Matrix2) + matrixRead a) =
      c • (1 : Matrix2) + matrixRead (f a) := by
  have hscalar : T (c • (1 : Matrix2)) = c • (1 : Matrix2) := by
    calc
      T (c • (1 : Matrix2)) = c • T (1 : Matrix2) := map_smul T c 1
      _ = c • (1 : Matrix2) := by rw [hone]
  calc
    T (c • (1 : Matrix2) + matrixRead a) =
        T (c • (1 : Matrix2)) + T (matrixRead a) := map_add T _ _
    _ = c • (1 : Matrix2) + matrixRead (f a) := by
      rw [hscalar, hadj a]

/-- The physical frame needs only the stated right inverse. Its effect
on the scalar part is fixed even when the frame is supplied separately. -/
private theorem evaluate_in_frame
    (τ : V ≃ₗᵢ[ℝ] V) (T : Matrix2 →L[ℝ] Matrix2) (Ψ : SU2 → SU2)
    (hadj : ∀ a : V, T (matrixRead a) = matrixRead (τ a))
    (hgroup : ∀ u : SU2, T (u : Matrix2) = (Ψ u : Matrix2))
    (hone : T 1 = 1)
    (D : Matrix2) (hD : D * star D = 1)
    (hframe : ∀ a : V, matrixRead (τ a) = D * matrixRead a * star D)
    (u : SU2) :
    (Ψ u : Matrix2) = D * (u : Matrix2) * star D := by
  obtain ⟨c, a, hu⟩ := split_actual_special_unitary u
  have hscalar : D * (c • (1 : Matrix2)) * star D = c • (1 : Matrix2) := by
    calc
      D * (c • (1 : Matrix2)) * star D =
          (c • (D * 1)) * star D := by rw [Matrix.mul_smul]
      _ = (c • D) * star D := by rw [mul_one]
      _ = c • (D * star D) := by rw [Matrix.smul_mul]
      _ = c • (1 : Matrix2) := by rw [hD]
  have hsum :
      D * (u : Matrix2) * star D =
        c • (1 : Matrix2) + matrixRead (τ a) := by
    calc
      D * (u : Matrix2) * star D =
          D * (c • (1 : Matrix2) + matrixRead a) * star D := by rw [hu]
      _ = (D * (c • (1 : Matrix2)) + D * matrixRead a) * star D := by
        rw [mul_add]
      _ = D * (c • (1 : Matrix2)) * star D + D * matrixRead a * star D :=
        add_mul _ _ _
      _ = c • (1 : Matrix2) + matrixRead (τ a) := by
        rw [hscalar, hframe a]
  calc
    (Ψ u : Matrix2) = T (u : Matrix2) := (hgroup u).symm
    _ = T (c • (1 : Matrix2) + matrixRead a) := congrArg T hu
    _ = c • (1 : Matrix2) + matrixRead (τ a) :=
      evaluate_real_split T τ hone hadj c a
    _ = D * (u : Matrix2) * star D := hsum.symm

/-- Compare both routes at the original element, using a single real
decomposition. This avoids any choice of lift on the intermediate chart. -/
private theorem compare_two_routes
    (τ σ : V ≃ₗᵢ[ℝ] V)
    (T P Q : Matrix2 →L[ℝ] Matrix2) (Ψ Φ Χ : SU2 → SU2)
    (hT : ∀ a : V, T (matrixRead a) = matrixRead (τ a))
    (hP : ∀ a : V, P (matrixRead a) = matrixRead (σ a))
    (hQ : ∀ a : V, Q (matrixRead a) = matrixRead (τ (σ a)))
    (hΨ : ∀ u : SU2, T (u : Matrix2) = (Ψ u : Matrix2))
    (hΦ : ∀ u : SU2, P (u : Matrix2) = (Φ u : Matrix2))
    (hΧ : ∀ u : SU2, Q (u : Matrix2) = (Χ u : Matrix2))
    (ht : T 1 = 1) (hp : P 1 = 1) (hq : Q 1 = 1)
    (u : SU2) :
    Ψ (Φ u) = Χ u := by
  obtain ⟨c, a, hu⟩ := split_actual_special_unitary u
  have hfirst : P (u : Matrix2) = c • (1 : Matrix2) + matrixRead (σ a) := by
    calc
      P (u : Matrix2) = P (c • (1 : Matrix2) + matrixRead a) := congrArg P hu
      _ = c • (1 : Matrix2) + matrixRead (σ a) :=
        evaluate_real_split P σ hp hP c a
  have hdirect : Q (u : Matrix2) =
      c • (1 : Matrix2) + matrixRead (τ (σ a)) := by
    calc
      Q (u : Matrix2) = Q (c • (1 : Matrix2) + matrixRead a) := congrArg Q hu
      _ = c • (1 : Matrix2) + matrixRead (τ (σ a)) :=
        evaluate_real_split Q (fun b => τ (σ b)) hq hQ c a
  have hroute : T (P (u : Matrix2)) = Q (u : Matrix2) := by
    calc
      T (P (u : Matrix2)) = T (c • (1 : Matrix2) + matrixRead (σ a)) :=
        congrArg T hfirst
      _ = c • (1 : Matrix2) + matrixRead (τ (σ a)) :=
        evaluate_real_split T τ ht hT c (σ a)
      _ = Q (u : Matrix2) := hdirect.symm
  apply Subtype.ext
  calc
    (Ψ (Φ u) : Matrix2) = T (Φ u : Matrix2) := (hΨ (Φ u)).symm
    _ = T (P (u : Matrix2)) := congrArg T (hΦ u).symm
    _ = Q (u : Matrix2) := hroute
    _ = (Χ u : Matrix2) := hΧ u

theorem the_same_adjoint_transport_agrees_with_every_actual_frame_and_cancels_on_triple_overlaps :
  ∀ (τ : V ≃ₗᵢ[ℝ] V) (T : Matrix2 →L[ℝ] Matrix2) (Ψ : SU2 → SU2),
    (∀ a : V, T (matrixRead a) = matrixRead (τ a)) →
    (∀ u : SU2, T (u : Matrix2) = (Ψ u : Matrix2)) →
    (∀ D E : Matrix2, T (D * E) = T D * T E) →
    (∀ u v : SU2, Ψ (u * v⁻¹) = Ψ u * (Ψ v)⁻¹) ∧
    (∀ D : Matrix2, D * star D = 1 →
      (∀ a : V, matrixRead (τ a) = D * matrixRead a * star D) →
      ∀ u : SU2, (Ψ u : Matrix2) = D * (u : Matrix2) * star D) ∧
    ∀ (σ : V ≃ₗᵢ[ℝ] V) (P Q : Matrix2 →L[ℝ] Matrix2) (Φ Χ : SU2 → SU2),
      (∀ a : V, P (matrixRead a) = matrixRead (σ a)) →
      (∀ a : V, Q (matrixRead a) = matrixRead (τ (σ a))) →
      (∀ u : SU2, P (u : Matrix2) = (Φ u : Matrix2)) →
      (∀ u : SU2, Q (u : Matrix2) = (Χ u : Matrix2)) →
      (∀ D E : Matrix2, P (D * E) = P D * P E) →
      (∀ D E : Matrix2, Q (D * E) = Q D * Q E) →
      (∀ u, Ψ (Φ u) = Χ u) ∧
      ∀ u v z : SU2, (u * (Ψ v)⁻¹) * Ψ (v * (Φ z)⁻¹) = u * (Χ z)⁻¹ := by
  intro τ T Ψ hT hΨ hmulT
  obtain ⟨ht, hquot⟩ := restriction_laws T Ψ hΨ hmulT
  refine ⟨hquot, ?_, ?_⟩
  · intro D hD hframe u
    exact evaluate_in_frame τ T Ψ hT hΨ ht D hD hframe u
  intro σ P Q Φ Χ hP hQ hΦ hΧ hmulP hmulQ
  have hp : P 1 = 1 := (restriction_laws P Φ hΦ hmulP).1
  have hq : Q 1 = 1 := (restriction_laws Q Χ hΧ hmulQ).1
  have hcomp : ∀ u : SU2, Ψ (Φ u) = Χ u :=
    compare_two_routes τ σ T P Q Ψ Φ Χ hT hP hQ hΨ hΦ hΧ ht hp hq
  refine ⟨hcomp, ?_⟩
  intro u v z
  have hnext : Ψ (v * (Φ z)⁻¹) = Ψ v * (Χ z)⁻¹ := by
    calc
      Ψ (v * (Φ z)⁻¹) = Ψ v * (Ψ (Φ z))⁻¹ := hquot v (Φ z)
      _ = Ψ v * (Χ z)⁻¹ := by rw [hcomp z]
  calc
    (u * (Ψ v)⁻¹) * Ψ (v * (Φ z)⁻¹) =
        (u * (Ψ v)⁻¹) * (Ψ v * (Χ z)⁻¹) := by rw [hnext]
    _ = ((u * (Ψ v)⁻¹) * Ψ v) * (Χ z)⁻¹ := (mul_assoc _ _ _).symm
    _ = (u * ((Ψ v)⁻¹ * Ψ v)) * (Χ z)⁻¹ := by rw [mul_assoc u]
    _ = (u * 1) * (Χ z)⁻¹ := by rw [inv_mul_cancel]
    _ = u * (Χ z)⁻¹ := by rw [mul_one]

end KnotHolonomy.ProofExecution20261113.OriginalAdjointTransportDeterminesTheActualSpecialUnitaryCocycle
