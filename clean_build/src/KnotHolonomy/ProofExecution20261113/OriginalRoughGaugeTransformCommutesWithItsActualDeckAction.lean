import KnotHolonomy.ProofExecution20261113.OriginalOrthogonalPullbackKeepsItsActualWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeCompositionPreservesItsActualRows

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option Elab.async false
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 210000

namespace KnotHolonomy.ProofExecution20261113.OriginalRoughGaugeTransformCommutesWithItsActualDeckAction

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ Jet weakJet)
open OriginalUnitBallWeakGaugeSuppliesItsActualMatrixRows (V FirstJet)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall Sphere σ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalWeakGaugeCompositionPreservesItsActualRows (RealizesGaugeAction)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy (dilatedConnection)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

def ExpectedActualRoughGaugeTransformCommutesWithItsDeckAction : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (Y : Submodule ℝ (Jet Matrix2)) (X : Submodule ℝ FirstJet) (tr : X →L[ℝ] Lp V 3 σ),
    (Y : Set (Jet Matrix2)) = {a | weakJet a} → actualTraceGraph X tr →
    ∀ (O : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2),
      ∃ (P : (Fin 4 → X) →L[ℝ] (Fin 4 → X)) (Q : Y →L[ℝ] Y),
        (∀ (a : Fin 4 → X) i, (fun x : E4 => (P a i).val.1 x) =ᵐ[μ] fun x =>
          ∑ j : Fin 4, rotationEntry O j i • actualAd τ ((a j).val.1 (O x))) ∧
        (∀ (a : Fin 4 → E4 → V) (r : Icc (0 : ℝ) 1) (w : Fin 4 → X),
          (∀ x ∈ ClosedBall, ∀ i, a i x =
            ∑ j : Fin 4, rotationEntry O j i • actualAd τ (a j (O x))) →
          (∀ i, (fun x : E4 => (w i).val.1 x) =ᵐ[μ] dilatedConnection r a i) → P w = w) ∧
        (∀ (v : Y) (U : E4 → SU2),
          ((fun x : E4 => v.val.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
          ((fun x : E4 => (Q v).val.1 x) =ᵐ[μ] fun x => ((τ * U (O x) * τ⁻¹ : SU2) : Matrix2)) ∧
          (((fun x : E4 => τ * U (O x) * τ⁻¹) =ᵐ[μ] U) → Q v = v)) ∧
        ∀ (act : (Fin 4 → X) → Y → Fin 4 → X), RealizesGaugeAction Y X act →
          ∀ (a : Fin 4 → X) (v : Y) (U : E4 → SU2),
            ((fun x : E4 => v.val.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
            act (P a) (Q v) = P (act a v)

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
  (L3 TestDerivative the_same_bounded_weak_test_is_an_actual_continuous_linear_map
    the_same_actual_second_weak_graph_is_closed_and_complete)
open OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications (firstRows)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets
  (the_same_orthogonal_pullback_acts_on_its_actual_first_and_second_weak_graphs)
open OriginalCompactGaugeLimitKeepsItsActualDeckAction
  (matrixConjugate the_actual_orthogonal_unit_ball_preserves_its_restricted_volume)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead transformedValue the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_su2_matrix_algebra_has_its_real_continuous_maps
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection)

open private SmoothTest compact_test_bound test_derivative_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
open private matrix_inverse_left from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open private rotateRows rotateRows_apply weighted_read from
  KnotHolonomy.ProofExecution20261113.OriginalOrthogonalPullbackKeepsItsActualWeakJets
open private first_graph_value_unique from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeCompositionPreservesItsActualRows
open private dilation_maps_unitClosed from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallConnectionDilationKeepsItsActualCurvatureAndEnergy

set_option backward.isDefEq.respectTransparency false

private abbrev MatrixFirstJet :=
  OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications.FirstJet Matrix2

private theorem matrix_first_graph : ∃ M : Submodule ℝ MatrixFirstJet,
    (M : Set MatrixFirstJet) = {a | firstRows a} := by
  classical
  obtain ⟨_, _, hTest⟩ := the_same_bounded_weak_test_is_an_actual_continuous_linear_map Matrix2
  have hOperator (ψ : E4 → ℝ) (hs : Continuous ψ) (hk : HasCompactSupport ψ) :
      ∃ T : L3 Matrix2 →L[ℝ] Matrix2, ∀ f : L3 Matrix2, T f = ∫ x : E4, ψ x • f x ∂μ := by
    obtain ⟨N, hN, hBound⟩ := compact_test_bound ψ hs hk
    obtain ⟨T, hT, _⟩ := hTest ψ N hs.aestronglyMeasurable hN (Eventually.of_forall hBound)
    exact ⟨T, hT⟩
  choose T hT using fun ψ : SmoothTest => hOperator ψ.val ψ.property.1.continuous ψ.property.2.1
  choose D hD using fun (ψ : SmoothTest) (i : Fin 4) =>
    hOperator (TestDerivative ψ.val i) (test_derivative_smooth ψ.property.1 i).continuous
      (ψ.property.2.1.fderiv_apply ℝ _)
  let val : MatrixFirstJet →L[ℝ] L3 Matrix2 := ContinuousLinearMap.fst ℝ _ _
  let row (i : Fin 4) : MatrixFirstJet →L[ℝ] L3 Matrix2 :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let test (i : Fin 4) (ψ : SmoothTest) : MatrixFirstJet →L[ℝ] Matrix2 :=
    (T ψ).comp (row i) + (D ψ i).comp val
  let M : Submodule ℝ MatrixFirstJet := ⨅ i : Fin 4, ⨅ ψ : SmoothTest, (test i ψ).ker
  have hEval (a : MatrixFirstJet) (i : Fin 4) (ψ : SmoothTest) : test i ψ a =
      (∫ x : E4, ψ.val x • a.2 i x ∂μ) + ∫ x : E4, TestDerivative ψ.val i x • a.1 x ∂μ := by
    change T ψ (a.2 i) + D ψ i a.1 = _
    rw [hT, hD]
  refine ⟨M, Set.ext fun a => ?_⟩
  simp only [M, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, hEval]
  exact ⟨fun h i ψ hs hk hb => eq_neg_of_add_eq_zero_left (h i ⟨ψ, hs, hk, hb⟩),
    fun h i ψ => by rw [h i ψ.val ψ.property.1 ψ.property.2.1 ψ.property.2.2, neg_add_cancel]⟩

private theorem second_graph_value_unique
    (Y : Submodule ℝ (Jet Matrix2)) (hY : (Y : Set (Jet Matrix2)) = {a | weakJet a}) :
    ∀ a b : Y, a.val.1 = b.val.1 → a = b := by
  obtain ⟨Z, hZ, _, _, hUnique, _, _⟩ :=
    the_same_actual_second_weak_graph_is_closed_and_complete Matrix2
  have hEq : Z = Y := SetLike.coe_injective (hZ.trans hY.symm)
  subst Z
  exact hUnique

private theorem matrixConjugate_mul (τ : SU2) (A B : Matrix2) :
    matrixConjugate τ A * matrixConjugate τ B = matrixConjugate τ (A * B) := by
  let T : Matrix2 := τ
  let Ti : Matrix2 := (τ⁻¹ : SU2)
  have hUnit : Ti * T = 1 := matrix_inverse_left τ
  change (T * A * Ti) * (T * B * Ti) = T * (A * B) * Ti
  calc
    _ = T * A * (Ti * T) * B * Ti := by noncomm_ring
    _ = _ := by rw [hUnit, mul_one, mul_assoc T A B]

private theorem matrixConjugate_sub (τ : SU2) (A B : Matrix2) :
    matrixConjugate τ (A - B) = matrixConjugate τ A - matrixConjugate τ B := by
  simp only [matrixConjugate, mul_sub, sub_mul]

private theorem transformedValue_conjugate (τ U : SU2) (A : V) (D : Matrix2) :
    transformedValue (τ * U * τ⁻¹) (actualAd τ A) (matrixConjugate τ D) =
      matrixConjugate τ (transformedValue U A D) := by
  have hInv : (τ * U * τ⁻¹)⁻¹ = τ * U⁻¹ * τ⁻¹ := by
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
  have hAd := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2 τ A
  rw [transformedValue, hInv, hAd]
  change matrixConjugate τ (U : Matrix2) * matrixConjugate τ (matrixRead A) *
      matrixConjugate τ ((U⁻¹ : SU2) : Matrix2) -
      matrixConjugate τ D * matrixConjugate τ ((U⁻¹ : SU2) : Matrix2) = _
  simp only [matrixConjugate_mul, ← matrixConjugate_sub, transformedValue]

private theorem transformedValue_weighted_sum
    (read : V →L[ℝ] Matrix2) (hRead : ∀ z, read z = matrixRead z)
    (U : SU2) (c : Fin 4 → ℝ) (A : Fin 4 → V) (D : Fin 4 → Matrix2) :
    transformedValue U (∑ j : Fin 4, c j • A j) (∑ j : Fin 4, c j • D j) =
      ∑ j : Fin 4, c j • transformedValue U (A j) (D j) := by
  simp only [transformedValue, ← hRead, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, smul_sub, Finset.sum_sub_distrib]

private theorem dilated_fixed_read (O : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (a : Fin 4 → E4 → V) (r : Icc (0 : ℝ) 1)
    (h : ∀ x ∈ ClosedBall, ∀ i, a i x =
      ∑ j : Fin 4, rotationEntry O j i • actualAd τ (a j (O x))) :
    ∀ x ∈ ClosedBall, ∀ i, dilatedConnection r a i x =
      ∑ j : Fin 4, rotationEntry O j i • actualAd τ (dilatedConnection r a j (O x)) := by
  intro x hx i
  change (r : ℝ) • a i ((r : ℝ) • x) =
    ∑ j : Fin 4, rotationEntry O j i • actualAd τ ((r : ℝ) • a j ((r : ℝ) • O x))
  rw [h _ (dilation_maps_unitClosed r.property hx) i, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul O, map_smul (actualAd τ)]
  exact smul_comm _ _ _

theorem the_same_rough_gauge_transform_commutes_with_its_actual_deck_action :
    ExpectedActualRoughGaugeTransformCommutesWithItsDeckAction := by
  intro Y X tr hY hX O τ
  have hFirst : (X : Set FirstJet) = {a | firstRows a} :=
    hX.1.trans (Set.ext fun _ =>
      ⟨fun h i ψ hψ hC hS => h ψ hψ hC hS i, fun h ψ hψ hC hS i => h i ψ hψ hC hS⟩)
  obtain ⟨Z, hZ, _, _, _, _, _⟩ := the_same_actual_second_weak_graph_is_closed_and_complete V
  let Ad : V →L[ℝ] V := (actualAd τ).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨P₁, _, hP₁, _, _⟩ :=
    the_same_orthogonal_pullback_acts_on_its_actual_first_and_second_weak_graphs
      V X Z hFirst hZ O Ad
  obtain ⟨M, hM⟩ := matrix_first_graph
  obtain ⟨mul, _, _, hMul, _, _, _⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  let C : Matrix2 →L[ℝ] Matrix2 := (mul.flip ((τ⁻¹ : SU2) : Matrix2)).comp (mul (τ : Matrix2))
  have hC (A : Matrix2) : C A = matrixConjugate τ A := by
    change mul (mul (τ : Matrix2) A) ((τ⁻¹ : SU2) : Matrix2) = matrixConjugate τ A
    rw [hMul, hMul]
    rfl
  obtain ⟨_, Q, _, hQ, _⟩ :=
    the_same_orthogonal_pullback_acts_on_its_actual_first_and_second_weak_graphs
      Matrix2 M Y hM hY O C
  let P : (Fin 4 → X) →L[ℝ] (Fin 4 → X) := rotateRows O P₁
  let E : X →L[ℝ] L3 V := (ContinuousLinearMap.fst ℝ _ _).comp X.subtypeL
  have hReadP (a : Fin 4 → X) (i : Fin 4) :
      (fun x : E4 => (P a i).val.1 x) =ᵐ[μ] fun x =>
        ∑ j : Fin 4, rotationEntry O j i • actualAd τ ((a j).val.1 (O x)) := by
    have hSum : (P a i).val.1 =
        ∑ j : Fin 4, rotationEntry O j i • (P₁ (a j)).val.1 := by
      change E (P a i) = ∑ j : Fin 4, rotationEntry O j i • E (P₁ (a j))
      rw [rotateRows_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ => E.map_smul _ _
    rw [hSum]
    exact weighted_read (fun j => rotationEntry O j i) (fun j => (P₁ (a j)).val.1)
      (fun j x => actualAd τ ((a j).val.1 (O x))) (fun j => (hP₁ (a j)).1)
  have hPreserve := (the_actual_orthogonal_unit_ball_preserves_its_restricted_volume O).quasiMeasurePreserving
  have hGauge (v : Y) (U : E4 → SU2) (hU : (fun x : E4 => v.val.1 x) =ᵐ[μ] fun x =>
      (U x : Matrix2)) :
      (fun x : E4 => (Q v).val.1 x) =ᵐ[μ]
        fun x => ((τ * U (O x) * τ⁻¹ : SU2) : Matrix2) := by
    have hPull : (fun x : E4 => v.val.1 (O x)) =ᵐ[μ] fun x => (U (O x) : Matrix2) :=
      hPreserve.ae_eq_comp hU
    filter_upwards [(hQ v).1, hPull] with x h₁ h₂
    change (Q v).val.1 x = C (v.val.1 (O x)) at h₁
    change v.val.1 (O x) = (U (O x) : Matrix2) at h₂
    rw [h₁, h₂, hC]
    rfl
  refine ⟨P, Q, hReadP, ?_, ?_, ?_⟩
  · intro a r w hFixed hw
    funext i
    apply first_graph_value_unique hX
    apply Lp.ext
    have hPulled : ∀ᵐ x ∂μ, ∀ j, (w j).val.1 (O x) = dilatedConnection r a j (O x) :=
      eventually_all.2 fun j => hPreserve.ae_eq_comp (hw j)
    have hClosed : ∀ᵐ x ∂μ, x ∈ ClosedBall := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E4))
        (Metric.isOpen_ball (x := (0 : E4)) (ε := 1)).measurableSet] with x hx
      exact Metric.ball_subset_closedBall hx
    filter_upwards [hReadP w i, hw i, hPulled, hClosed] with x h₁ h₂ hAt hx
    change (P w i).val.1 x = _ at h₁
    change (w i).val.1 x = _ at h₂
    rw [h₁, h₂]
    simp only [hAt]
    exact (dilated_fixed_read O τ a r hFixed x hx i).symm
  · intro v U hU
    refine ⟨hGauge v U hU, fun hDeck => ?_⟩
    apply second_graph_value_unique Y hY
    apply Lp.ext
    filter_upwards [hGauge v U hU, hDeck, hU] with x hx hd hu
    change (Q v).val.1 x = ((τ * U (O x) * τ⁻¹ : SU2) : Matrix2) at hx
    change v.val.1 x = (U x : Matrix2) at hu
    exact hx.trans ((congrArg (fun W : SU2 => (W : Matrix2)) hd).trans hu.symm)
  · intro act hAct a v U hU
    obtain ⟨read, _, hRead, _, _, _⟩ := the_actual_adjoint_matrix_read_has_its_skew_trace_projection
    let U' : E4 → SU2 := fun x => τ * U (O x) * τ⁻¹
    have hInner := hPreserve.ae (hAct v U hU a)
    have hOuter := hAct (Q v) U' (hGauge v U hU) (P a)
    funext i
    apply first_graph_value_unique hX
    apply Lp.ext
    filter_upwards [hInner, hOuter, hReadP a i, (hQ v).2.1 i, hReadP (act a v) i]
      with x hi ho hai hqi hr
    apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
    rw [ho.2.1 i]
    change transformedValue (U' x) ((P a i).val.1 x) ((Q v).val.2.1 i x) =
      matrixRead ((P (act a v) i).val.1 x)
    change (P a i).val.1 x = _ at hai
    change (Q v).val.2.1 i x = _ at hqi
    change (P (act a v) i).val.1 x = _ at hr
    rw [hai, hqi, hr, transformedValue_weighted_sum read hRead]
    simp only [U', hC, transformedValue_conjugate, ← hRead, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg (fun K => rotationEntry O j i • K) ?_
    rw [hRead]
    have hj := congrArg (matrixConjugate τ) (hi.2.1 j)
    have hAd := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2 τ
      ((act a v j).val.1 (O x))
    exact hj.symm.trans hAd.symm

end KnotHolonomy.ProofExecution20261113.OriginalRoughGaugeTransformCommutesWithItsActualDeckAction

#print axioms KnotHolonomy.ProofExecution20261113.OriginalRoughGaugeTransformCommutesWithItsActualDeckAction.the_same_rough_gauge_transform_commutes_with_its_actual_deck_action
