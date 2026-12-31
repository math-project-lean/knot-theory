import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms
import Mathlib.MeasureTheory.Function.Jacobian
import KnotHolonomy.ProofExecution20261113.OriginalInfinityTransitionHasItsActualConformalJacobian
import KnotHolonomy.ProofExecution20261113.OriginalInfinityJacobianKeepsItsActualASDEnergy
import KnotHolonomy.ProofExecution20261113.OriginalInfinityPullbackKeepsItsActualClassicalCurvature

noncomputable section
open Set MeasureTheory Matrix
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalBubbleInfinityHasItsActualASDTailEnergy

open RoundS4CyclicGeometry (E4)
open S4StereographicTransitionPositive (transition jacobian)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013.ASDGeometry (pairFirst pairSecond complementaryPair)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V coordinateTwoSquare)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeMatrixCurvature)

def ExpectedActualBubbleInfinityHasItsSameASDTailEnergy : Prop :=
  ∀ (ρ : ℝ) (A : Fin 4 → E4 → Matrix2) (Fv : Fin 4 → Fin 4 → E4 → V),
    let exterior := fun t : ℝ => {x : E4 | t < ‖x‖}
    let punctured := fun t : ℝ => {x : E4 | x ≠ 0 ∧ ‖x‖ < t⁻¹}
    let C := fun i x => ∑ a : Fin 4, jacobian x a i • A a (transition x)
    let F := nativeMatrixCurvature A (fun j i => derivativeRow (A i) j)
    let G := nativeMatrixCurvature C (fun j i => derivativeRow (C i) j)
    let Gv := fun i j x =>
      ∑ a : Fin 4, ∑ b : Fin 4, (jacobian x a i * jacobian x b j) • Fv a b (transition x)
    let energyF := fun x => coordinateTwoSquare (fun i j => Fv i j x)
    let energyG := fun x => coordinateTwoSquare (fun i j => Gv i j x)
    0 < ρ → (∀ a, ContDiffOn ℝ ∞ (A a) (exterior ρ)) →
    (∀ x ∈ exterior ρ, (∀ i j, matrixRead (Fv i j x) = F i j x ∧ Fv i j x = -Fv j i x) ∧
      ∀ p : Fin 6, Fv (pairFirst p) (pairSecond p) x +
        Fv (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0) →
    IntegrableOn energyF (exterior ρ) (volume : Measure E4) →
    (∀ i, ContDiffOn ℝ ∞ (C i) (punctured ρ)) ∧
    (∀ x ∈ punctured ρ, (∀ i j, matrixRead (Gv i j x) = G i j x ∧ Gv i j x = -Gv j i x) ∧
      ∀ p : Fin 6, G (pairFirst p) (pairSecond p) x +
        G (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0) ∧
    ∀ t : ℝ, ρ ≤ t →
      IntegrableOn energyG (punctured t) (volume : Measure E4) ∧
      (∫ x in punctured t, energyG x ∂(volume : Measure E4)) =
        ∫ x in exterior t, energyF x ∂(volume : Measure E4)

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalInfinityTransitionHasItsActualConformalJacobian
  (ExpectedActualInfinityTransitionHasItsSameConformalJacobian)
open OriginalInfinityJacobianKeepsItsActualASDEnergy
  (ExpectedActualInfinityJacobianKeepsItsSameASDEnergy)
open OriginalInfinityPullbackKeepsItsActualClassicalCurvature
  (ExpectedActualInfinityPullbackKeepsItsSameClassicalCurvature)

private def matrixReadLinear : V →ₗ[ℝ] Matrix2 where
  toFun := matrixRead
  map_add' := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
  map_smul' r v := by
    ext i j
    rfl

set_option maxHeartbeats 600000 in
private theorem coordinateTwoSquare_eq_six (H : Fin 4 → Fin 4 → V)
    (hSkew : ∀ i j, H i j = -H j i) :
    coordinateTwoSquare H = ∑ p : Fin 6, ‖H (pairFirst p) (pairSecond p)‖ ^ 2 := by
  have hDiag (i : Fin 4) : H i i = 0 := by
    have hDouble : (2 : ℝ) • H i i = 0 := by
      calc
        (2 : ℝ) • H i i = H i i + H i i := two_smul ℝ (H i i)
        _ = -H i i + H i i := congrArg (fun v => v + H i i) (hSkew i i)
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp hDouble).resolve_left (by norm_num)
  have hNorm (i j : Fin 4) : ‖H i j‖ = ‖H j i‖ :=
    (congrArg norm (hSkew i j)).trans (norm_neg _)
  simp only [coordinateTwoSquare, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    pairFirst, pairSecond, Matrix.cons_val_zero, Matrix.cons_val_succ]
  change (1 / 2 : ℝ) *
    ((‖H 0 0‖ ^ 2 + (‖H 0 1‖ ^ 2 + (‖H 0 2‖ ^ 2 + ‖H 0 3‖ ^ 2))) +
    ((‖H 1 0‖ ^ 2 + (‖H 1 1‖ ^ 2 + (‖H 1 2‖ ^ 2 + ‖H 1 3‖ ^ 2))) +
    ((‖H 2 0‖ ^ 2 + (‖H 2 1‖ ^ 2 + (‖H 2 2‖ ^ 2 + ‖H 2 3‖ ^ 2))) +
    (‖H 3 0‖ ^ 2 + (‖H 3 1‖ ^ 2 + (‖H 3 2‖ ^ 2 + ‖H 3 3‖ ^ 2)))))) =
    ‖H 0 1‖ ^ 2 + (‖H 0 2‖ ^ 2 + (‖H 0 3‖ ^ 2 +
      (‖H 2 3‖ ^ 2 + (‖H 3 1‖ ^ 2 + ‖H 1 2‖ ^ 2))))
  rw [hDiag 0, hDiag 1, hDiag 2, hDiag 3, hNorm 1 0, hNorm 2 0, hNorm 3 0,
    hNorm 2 1, hNorm 1 3, hNorm 3 2]
  simp only [norm_zero]
  ring

set_option backward.isDefEq.respectTransparency false in
private theorem actual_asd_tail_from_infinity_geometry
    (hTransition : ExpectedActualInfinityTransitionHasItsSameConformalJacobian)
    (hJacobian : ExpectedActualInfinityJacobianKeepsItsSameASDEnergy.{0})
    (hCurvature : ExpectedActualInfinityPullbackKeepsItsSameClassicalCurvature) :
    ExpectedActualBubbleInfinityHasItsSameASDTailEnergy := by
  intro ρ A Fv exterior punctured C F G Gv energyF energyG hρ hA hFv hIntegrableF
  obtain ⟨hInv, hSmooth, _, hRegular, hExteriorImage⟩ := hTransition
  have hExteriorOpen (t : ℝ) : IsOpen (exterior t) :=
    isOpen_lt continuous_const continuous_norm
  have hPuncturedOpen (t : ℝ) : IsOpen (punctured t) :=
    isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have hPuncturedImage (t : ℝ) (ht : 0 < t) :
      transition '' punctured t = exterior t := by
    have hOtherImage : transition '' exterior t = punctured t := hExteriorImage t ht
    rw [← hOtherImage]
    exact (show Set.LeftInvOn transition transition (exterior t) from
      fun x _ => hInv x).image_image
  have hExteriorSubset (t : ℝ) (ht : ρ ≤ t) : exterior t ⊆ exterior ρ :=
    fun _ hx => lt_of_le_of_lt ht hx
  have hMaps (t : ℝ) (ht : ρ ≤ t) : MapsTo transition (punctured t) (exterior ρ) := by
    intro x hx
    apply hExteriorSubset t ht
    rw [← hPuncturedImage t (hρ.trans_le ht)]
    exact ⟨x, hx, rfl⟩
  obtain ⟨hC, hGMatrix⟩ := hCurvature (exterior ρ) (punctured ρ) A
    (hExteriorOpen ρ) (hPuncturedOpen ρ) (fun _ hx => hx.1) (hMaps ρ le_rfl) hSmooth hA
  have hRead (x : E4) (hx : x ∈ punctured ρ) (i j : Fin 4) :
      matrixRead (Gv i j x) = G i j x := by
    change matrixReadLinear (∑ a : Fin 4, ∑ b : Fin 4,
      (jacobian x a i * jacobian x b j) • Fv a b (transition x)) = G i j x
    have hMatrix : G i j x = ∑ a : Fin 4, ∑ b : Fin 4,
        (jacobian x a i * jacobian x b j) • F a b (transition x) := hGMatrix x hx i j
    rw [hMatrix]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change (jacobian x a i * jacobian x b j) • matrixRead (Fv a b (transition x)) =
      (jacobian x a i * jacobian x b j) • F a b (transition x)
    rw [((hFv (transition x) (hMaps ρ le_rfl hx)).1 a b).1]
  have hFiber (x : E4) (hx : x ≠ 0) (hy : transition x ∈ exterior ρ) :
      (∀ i j, Gv i j x = -Gv j i x) ∧
      energyG x = ((‖x‖ ^ 2)⁻¹) ^ 4 * energyF (transition x) ∧
      ∀ p : Fin 6, Gv (pairFirst p) (pairSecond p) x +
        Gv (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x = 0 := by
    obtain ⟨_, _, _, _, hMetric, _, _⟩ := hRegular x hx
    obtain ⟨hSkew, hNorm, hAsd⟩ := hJacobian V x (fun i j => Fv i j (transition x)) hx
      hMetric (fun i j => ((hFv (transition x) hy).1 i j).2)
    change (∀ i j, Gv i j x = -Gv j i x) at hSkew
    refine ⟨hSkew, ?_, hAsd (hFv (transition x) hy).2⟩
    change coordinateTwoSquare (fun i j => Gv i j x) =
      ((‖x‖ ^ 2)⁻¹) ^ 4 * coordinateTwoSquare (fun i j => Fv i j (transition x))
    rw [coordinateTwoSquare_eq_six _ hSkew, coordinateTwoSquare_eq_six _
      (fun i j => ((hFv (transition x) hy).1 i j).2)]
    exact hNorm
  refine ⟨hC, ?_, ?_⟩
  · intro x hx
    obtain ⟨hSkew, _, hAsd⟩ := hFiber x hx.1 (hMaps ρ le_rfl hx)
    refine ⟨fun i j => ⟨hRead x hx i j, hSkew i j⟩, ?_⟩
    intro p
    rw [← hRead x hx (pairFirst p) (pairSecond p),
      ← hRead x hx (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p))]
    change matrixReadLinear (Gv (pairFirst p) (pairSecond p) x) +
      matrixReadLinear (Gv (pairFirst (complementaryPair p)) (pairSecond (complementaryPair p)) x) = 0
    rw [← map_add, hAsd p, map_zero]
  · intro t ht
    have hMeas := (hPuncturedOpen t).measurableSet
    have hDeriv (x : E4) (hx : x ∈ punctured t) :
        HasFDerivWithinAt transition (fderiv ℝ transition x) (punctured t) x :=
      (hRegular x hx.1).2.2.1.hasFDerivWithinAt
    have hEq : EqOn
        (fun x => |(fderiv ℝ transition x).toLinearMap.det| • energyF (transition x))
        energyG (punctured t) := by
      intro x hx
      obtain ⟨_, _, _, _, _, _, hDet⟩ := hRegular x hx.1
      have hScale : 0 ≤ (‖x‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg ‖x‖)
      change |(fderiv ℝ transition x).toLinearMap.det| • energyF (transition x) = energyG x
      rw [hDet, abs_of_nonneg (pow_nonneg hScale _), smul_eq_mul]
      exact (hFiber x hx.1 (hMaps t ht hx)).2.1.symm
    have hImage := hPuncturedImage t (hρ.trans_le ht)
    have hIntegrableImage : IntegrableOn energyF (transition '' punctured t) (volume : Measure E4) := by
      rw [hImage]
      exact hIntegrableF.mono_set (hExteriorSubset t ht)
    have hChangeIntegrable :=
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
        (volume : Measure E4) hMeas hDeriv hInv.injective.injOn energyF
    refine ⟨(hChangeIntegrable.mp hIntegrableImage).congr_fun hEq hMeas, ?_⟩
    calc
      (∫ x in punctured t, energyG x ∂(volume : Measure E4)) =
          ∫ x in punctured t, |(fderiv ℝ transition x).toLinearMap.det| •
            energyF (transition x) ∂(volume : Measure E4) :=
        setIntegral_congr_fun hMeas hEq.symm
      _ = ∫ x in transition '' punctured t, energyF x ∂(volume : Measure E4) :=
        (integral_image_eq_integral_abs_det_fderiv_smul
          (volume : Measure E4) hMeas hDeriv hInv.injective.injOn energyF).symm
      _ = ∫ x in exterior t, energyF x ∂(volume : Measure E4) := by rw [hImage]

theorem the_actual_bubble_infinity_has_its_same_asd_tail_energy :
    ExpectedActualBubbleInfinityHasItsSameASDTailEnergy :=
  actual_asd_tail_from_infinity_geometry
    OriginalInfinityTransitionHasItsActualConformalJacobian.the_actual_infinity_transition_has_its_same_conformal_jacobian
    OriginalInfinityJacobianKeepsItsActualASDEnergy.the_actual_infinity_jacobian_keeps_its_same_asd_energy.{0}
    OriginalInfinityPullbackKeepsItsActualClassicalCurvature.the_actual_infinity_pullback_keeps_its_same_classical_curvature

end KnotHolonomy.ProofExecution20261113.OriginalBubbleInfinityHasItsActualASDTailEnergy
