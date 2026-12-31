import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
import KnotHolonomy.ProofExecution20261113.OriginalProjectionFramesCarryTheirActualNativeConnection
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.NormedSpace

noncomputable section
open Set Filter MeasureTheory Matrix Manifold Bundle TopologicalSpace
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Manifold Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows

universe u v
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (AmbientMatrix FrameColumn ActualCocycle)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison (quaternionicConj)
open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames (NativeProjectionFrame)
open OriginalProjectionFramesCarryTheirActualNativeConnection
  (ChartForms chartForm matrixDerivative SmoothRows SmoothGaugeOn GaugeEquation
    gaugeTransportRow nativeRealizedConnection)

section LocalTransition

open scoped Matrix.Norms.Elementwise

def actualTransitionDerivative (row : Fin 4 → Matrix2) : E4 →L[ℝ] Matrix2 :=
  ∑ k, (innerSL ℝ (S4StereographicMetric.basis k)).smulRight (row k)

private def ExpectedActualFourMatrixRowsRebuildTheirRealContinuousDerivative : Prop :=
  (∀ (row : Fin 4 → Matrix2) (k : Fin 4),
    actualTransitionDerivative row (S4StereographicMetric.basis k) = row k) ∧
  (∀ L : E4 →L[ℝ] Matrix2,
    actualTransitionDerivative (fun k => L (S4StereographicMetric.basis k)) = L) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (row : Fin 4 → Matrix2) (x : E4),
    ‖actualTransitionDerivative row x‖ ≤ (C * (∑ k, ‖row k‖)) * ‖x‖

private def ExpectedActualFourDirectionalLimitsRebuildTheirUniformDerivative : Prop :=
  ∀ (K : Set E4) (d : ℕ → Fin 4 → E4 → Matrix2) (D₀ : Fin 4 → E4 → Matrix2),
    (∀ k, TendstoUniformlyOn (fun n => d n k) (D₀ k) atTop K) →
    TendstoUniformlyOn
      (fun n x => actualTransitionDerivative (fun k => d n k x))
      (fun x => actualTransitionDerivative (fun k => D₀ k x)) atTop K

private def ExpectedActualCompactUniformJetReturnsTheSamePointwiseDerivative : Prop :=
  ∀ (W K : Set E4) (f : ℕ → E4 → Matrix2) (H : E4 → Matrix2)
    (D₀ : Fin 4 → E4 → Matrix2),
    IsOpen W → W ⊆ K → (∀ n, ContDiff ℝ 1 (f n)) →
    TendstoUniformlyOn f H atTop K →
    (∀ k, TendstoUniformlyOn (fun n => D (f n) k) (D₀ k) atTop K) →
    (∀ x ∈ W, HasFDerivAt H (actualTransitionDerivative (fun k => D₀ k x)) x) ∧
    (∀ k x, x ∈ W → D H k x = D₀ k x) ∧ ContDiffOn ℝ 1 H W

private def ExpectedActualWeakMatrixOverlapHasItsSameContinuousClassicalFirstJet : Prop :=
  ∀ (O : Set E4) (H : E4 → Matrix2)
    (D₀ : Fin 4 → E4 → Matrix2) (Q : Fin 4 → Fin 4 → E4 → Matrix2),
    IsOpen O → O ⊆ Ball → ContinuousOn H O →
    (∀ k, ContinuousOn (D₀ k) O) → MatrixOverlapJet O H D₀ Q →
    (∀ x ∈ O, HasFDerivAt H (actualTransitionDerivative (fun k => D₀ k x)) x) ∧
    (∀ k x, x ∈ O → D H k x = D₀ k x) ∧ ContDiffOn ℝ 1 H O

private def ExpectedActualRelativeGaugeRowsMakeTheSameTransitionSmooth : Prop :=
  ∀ (O : Set E4) (h : E4 → SU2) (A B : Fin 4 → E4 → Matrix2),
    let H := fun x => (h x : Matrix2)
    let R := fun k x => H x * B k x - A k x * H x
    IsOpen O → (∀ k, ContDiffOn ℝ ∞ (A k) O ∧ ContDiffOn ℝ ∞ (B k) O) →
    (∀ x ∈ O, HasFDerivAt H (actualTransitionDerivative (fun k => R k x)) x) →
    ContDiffOn ℝ ∞ H O ∧ (∀ k, ContDiffOn ℝ ∞ (R k) O) ∧
    ∀ x ∈ O, ∀ k, D H k x = R k x

private def ExpectedActualSmoothRelativeInverseKeepsItsReversedFirstRow : Prop :=
  ∀ (O : Set E4) (h : E4 → SU2) (A B : Fin 4 → E4 → Matrix2),
    let H := fun x => (h x : Matrix2)
    let G := fun x => (↑((h x)⁻¹) : Matrix2)
    IsOpen O → ContDiffOn ℝ ∞ H O →
    (∀ k x, x ∈ O → D H k x = H x * B k x - A k x * H x) →
    ContDiffOn ℝ ∞ G O ∧
    ∀ k x, x ∈ O → D G k x = G x * A k x - B k x * G x

private def ExpectedActualEuclideanRowsGiveTheirManifoldGaugeEquation : Prop :=
  ∀ (Ω : Opens E4) (J : Type v) (O : J → Set E4) (h : J → J → E4 → SU2)
    (a : ChartForms Ω J),
    let U := fun i => Subtype.val ⁻¹' O i
    (∀ i, IsOpen (O i)) →
    (∀ i j (x : Ω), x ∈ U i → x ∈ U j →
      HasFDerivAt (fun y => (h i j y : Matrix2))
        (actualTransitionDerivative (fun k =>
          (h i j x : Matrix2) * chartForm a j x (S4StereographicMetric.basis k) -
            chartForm a i x (S4StereographicMetric.basis k) * (h i j x : Matrix2))) (x : E4)) →
    GaugeEquation U (fun i j x => (h i j x : Matrix2)) a

end LocalTransition

open scoped Matrix.Norms.L2Operator in
private def ExpectedActualGaugeBasisEquationSuppliesTheSameNativeConnection : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [DecidableEq I]
    (Ω : Opens E4) (O : J → Set E4) (P Q V : E4 → AmbientMatrix I)
    (F G : J → E4 → FrameColumn I) (h h' : J → J → E4 → SU2)
    (indexAt : Ω → J) (a : ChartForms Ω J),
    let U := fun i => Subtype.val ⁻¹' O i
    (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (F i) (O i) ∧ ContDiffOn ℝ ∞ (G i) (O i) ∧
      ContDiffOn ℝ ∞ V (O i)) → (∀ x : Ω, (x : E4) ∈ O (indexAt x)) →
    (∀ i x, x ∈ O i → NativeProjectionFrame (P x) (F i x) ∧ NativeProjectionFrame (Q x) (G i x)) →
    (∀ i x, x ∈ O i → (V x)ᴴ * V x = P x ∧ V x * (V x)ᴴ = Q x ∧
      Q x * V x = V x ∧ V x * P x = V x ∧ quaternionicConj (V x) = V x) →
    ActualCocycle O h → ActualCocycle O h' →
    (∀ i j x, x ∈ O i → x ∈ O j →
      (h i j x : Matrix2) = (F i x)ᴴ * F j x ∧ (h' i j x : Matrix2) = (G i x)ᴴ * G j x) →
    SmoothRows U a →
    (∀ i j (x : Ω), x ∈ U i → x ∈ U j → ∀ k,
      matrixDerivative (fun y : Ω => (h i j y : Matrix2)) x (S4StereographicMetric.basis k) =
        (h i j x : Matrix2) * chartForm a j x (S4StereographicMetric.basis k) -
          chartForm a i x (S4StereographicMetric.basis k) * (h i j x : Matrix2)) →
    ∃ (k : J → E4 → SU2) (b : ChartForms Ω J),
      (∀ i x, x ∈ O i → (k i x : Matrix2) = (G i x)ᴴ * (V x * F i x)) ∧
      (∀ i j x, x ∈ O i → x ∈ O j → h' i j x = k i x * h i j x * (k j x)⁻¹) ∧
      (∀ i x, x ∈ U i → ∀ w : TangentSpace (𝓡 4) x,
        chartForm b i x w = gaugeTransportRow (fun y : Ω => k i y) x w (chartForm a i x w)) ∧
      nativeRealizedConnection Ω O Q G h' indexAt b



section LocalProofs

open scoped Matrix.Norms.Elementwise

private theorem inner_basis_coordinate (k : Fin 4) (x : E4) :
    innerSL ℝ (S4StereographicMetric.basis k) x = x k := by
  simp [S4StereographicMetric.basis, innerSL_apply_apply, EuclideanSpace.inner_single_left]

private theorem basis_sum (x : E4) :
    ∑ k, x k • S4StereographicMetric.basis k = x := by
  simpa only [S4StereographicMetric.basis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x

private theorem continuous_linear_eq_on_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L M : E4 →L[ℝ] F) (h : ∀ k, L (S4StereographicMetric.basis k) = M (S4StereographicMetric.basis k)) :
    L = M := by
  ext x
  rw [← basis_sum x]
  simp only [map_sum, map_smul, h]

private theorem derivative_reads_basis (row : Fin 4 → Matrix2) (k : Fin 4) :
    actualTransitionDerivative row (S4StereographicMetric.basis k) = row k := by
  classical
  simp only [actualTransitionDerivative, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    inner_basis_coordinate]
  simp [S4StereographicMetric.basis, EuclideanSpace.single, PiLp.single_apply]

private theorem derivative_rebuild (L : E4 →L[ℝ] Matrix2) :
    actualTransitionDerivative (fun k => L (S4StereographicMetric.basis k)) = L :=
  continuous_linear_eq_on_basis _ _ (derivative_reads_basis _)

theorem the_actual_four_matrix_rows_rebuild_their_real_continuous_derivative :
    ExpectedActualFourMatrixRowsRebuildTheirRealContinuousDerivative := by
  refine ⟨derivative_reads_basis, derivative_rebuild, ?_⟩
  let c (k : Fin 4) := ‖innerSL ℝ (S4StereographicMetric.basis k)‖
  let C := ∑ k, c k
  have hC (k : Fin 4) : c k ≤ C :=
    Finset.single_le_sum (f := c) (fun i _ => norm_nonneg _) (Finset.mem_univ k)
  refine ⟨C, Finset.sum_nonneg (fun i _ => norm_nonneg _), fun row x => ?_⟩
  simp only [actualTransitionDerivative, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  calc
    _ ≤ ∑ k, ‖(innerSL ℝ (S4StereographicMetric.basis k) x) • row k‖ := norm_sum_le _ _
    _ ≤ ∑ k, (C * ‖row k‖) * ‖x‖ := Finset.sum_le_sum (fun k _ => by
      rw [norm_smul]
      have hc := ((innerSL ℝ (S4StereographicMetric.basis k)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))
      convert mul_le_mul_of_nonneg_right hc (norm_nonneg (row k)) using 1
      ring)
    _ = (∑ k, C * ‖row k‖) * ‖x‖ := (Finset.sum_mul ..).symm
    _ = _ := by rw [← Finset.mul_sum]

theorem the_actual_four_directional_limits_rebuild_their_uniform_derivative :
    ExpectedActualFourDirectionalLimitsRebuildTheirUniformDerivative := by
  intro K d D₀ h
  let T (k : Fin 4) := ContinuousLinearMap.smulRightL ℝ E4 Matrix2
    (innerSL ℝ (S4StereographicMetric.basis k))
  have hTerm (k : Fin 4) :
      TendstoUniformlyOn (fun n x => T k (d n k x)) (fun x => T k (D₀ k x)) atTop K :=
    (T k).uniformContinuous.comp_tendstoUniformlyOn (h k)
  unfold actualTransitionDerivative
  simp only [Fin.sum_univ_four]
  exact (((hTerm 0).add (hTerm 1)).add (hTerm 2)).add (hTerm 3)

theorem the_actual_compact_uniform_jet_returns_the_same_pointwise_derivative :
    ExpectedActualCompactUniformJetReturnsTheSamePointwiseDerivative := by
  intro W K f H D₀ hW hWK hf hVal hRow
  let L (x : E4) := actualTransitionDerivative (fun k => D₀ k x)
  have hDerivU : TendstoUniformlyOn (fun n => fderiv ℝ (f n)) L atTop W := by
    refine ((the_actual_four_directional_limits_rebuild_their_uniform_derivative K
      (fun n k => D (f n) k) D₀ hRow).mono hWK).congr (Eventually.of_forall ?_)
    intro n x _hx
    exact derivative_rebuild (fderiv ℝ (f n) x)
  have hAt (x : E4) (hx : x ∈ W) : HasFDerivAt H (L x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hW hDerivU
      (fun n y _ => ((hf n).differentiable (by norm_num) y).hasFDerivAt)
      (fun y hy => hVal.tendsto_at (hWK hy)) hx
  have hCL : ContinuousOn L W :=
    hDerivU.continuousOn (Frequently.of_forall fun n => ((hf n).continuous_fderiv (by norm_num)).continuousOn)
  refine ⟨hAt, ?_, ?_⟩
  · intro k x hx
    change fderiv ℝ H x (S4StereographicMetric.basis k) = D₀ k x
    rw [(hAt x hx).fderiv]
    exact derivative_reads_basis _ _
  · apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hW).mpr
    refine ⟨fun x hx => (hAt x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    apply contDiffOn_zero.mpr
    exact hCL.congr (fun x hx => (hAt x hx).fderiv)

open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation
  (the_actual_local_weak_six_jets_have_their_same_compact_window_approximation)

theorem the_actual_weak_matrix_overlap_has_its_same_continuous_classical_first_jet :
    ExpectedActualWeakMatrixOverlapHasItsSameContinuousClassicalFirstJet := by
  intro O H D₀ Q hO hBall hH hD hJet
  have hLocal (x : E4) (hx : x ∈ O) :
      HasFDerivAt H (actualTransitionDerivative (fun k => D₀ k x)) x ∧
        ContDiffAt ℝ 1 H x := by
    obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hx)
    let K := Metric.closedBall x (r / 2)
    let W := Metric.ball x (r / 2)
    have hKO : K ⊆ O := (Metric.closedBall_subset_ball (by linarith)).trans hrO
    have hWK : W ⊆ K := Metric.ball_subset_closedBall
    have hOpen : IsOpen W := Metric.isOpen_ball
    have hxW : x ∈ W := Metric.mem_ball_self (by positivity)
    have hApprox := the_actual_local_weak_six_jets_have_their_same_compact_window_approximation
      Matrix2 O K W H D₀ Q hO hBall (isCompact_closedBall _ _) hKO hOpen.measurableSet hWK
      hH hD hJet.1
      (fun i => ⟨(hJet.2.1 i).1, fun φ hφ hφc hφO => ((hJet.2.1 i).2 φ hφ hφc hφO).2.2⟩)
      (fun j i => ⟨(hJet.2.2 j i).1, fun φ hφ hφc hφO => ((hJet.2.2 j i).2 φ hφ hφc hφO).2.2⟩)
    let f := hApprox.choose
    have hF := hApprox.choose_spec
    have hJetAt := the_actual_compact_uniform_jet_returns_the_same_pointwise_derivative W K f H D₀
      hOpen hWK (fun n => ((hF.1 n).1).of_le (by simp)) hF.2.1 hF.2.2.1
    exact ⟨hJetAt.1 x hxW, hJetAt.2.2.contDiffAt (hOpen.mem_nhds hxW)⟩
  refine ⟨fun x hx => (hLocal x hx).1, ?_, fun x hx => (hLocal x hx).2.contDiffWithinAt⟩
  intro k x hx
  change fderiv ℝ H x (S4StereographicMetric.basis k) = D₀ k x
  rw [(hLocal x hx).1.fderiv]
  exact derivative_reads_basis _ _


/-! Recover smooth transitions from the actual first-order relative equation. -/

local instance transitionDerivativeNorm : NormedAddCommGroup (E4 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := E4) (F := Matrix2) (σ₁₂ := RingHom.id ℝ)

local instance transitionDerivativeNormedSpace : NormedSpace ℝ (E4 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedSpace (E := E4) (F := Matrix2) (σ₁₂ := RingHom.id ℝ)

local instance transitionEndomorphismNorm : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := Matrix2) (F := Matrix2) (σ₁₂ := RingHom.id ℝ)

local instance transitionEndomorphismNormedSpace : NormedSpace ℝ (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedSpace (E := Matrix2) (F := Matrix2) (σ₁₂ := RingHom.id ℝ)

private def transition_multiplication : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  (LinearMap.mul ℝ Matrix2).toContinuousBilinearMap

private theorem transition_mul_smooth {O : Set E4} {n : ℕ∞ω} {H G : E4 → Matrix2}
    (hH : ContDiffOn ℝ n H O) (hG : ContDiffOn ℝ n G O) :
    ContDiffOn ℝ n (fun x => H x * G x) O := by
  have hL : ContDiffOn ℝ n (fun x => transition_multiplication (H x)) O :=
    transition_multiplication.contDiff.comp_contDiffOn hH
  exact hL.clm_apply hG

private theorem transition_derivative_smooth {O : Set E4} {n : ℕ∞ω}
    {R : Fin 4 → E4 → Matrix2} (hR : ∀ k, ContDiffOn ℝ n (R k) O) :
    ContDiffOn ℝ n (fun x => actualTransitionDerivative (fun k => R k x)) O := by
  unfold actualTransitionDerivative
  refine ContDiffOn.sum fun k _ => ?_
  let T := ContinuousLinearMap.smulRightL ℝ E4 Matrix2
    (innerSL ℝ (S4StereographicMetric.basis k))
  exact T.contDiff.comp_contDiffOn (hR k)

theorem the_actual_relative_gauge_rows_make_the_same_transition_smooth :
    ExpectedActualRelativeGaugeRowsMakeTheSameTransitionSmooth := by
  intro O h A B H R hO hAB hDeriv
  have hDiff : DifferentiableOn ℝ H O :=
    fun x hx => (hDeriv x hx).differentiableAt.differentiableWithinAt
  have hH : ContDiffOn ℝ ∞ H O := by
    apply contDiffOn_infty.mpr
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr hDiff.continuousOn
    | succ n ih =>
      have hn : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
      have hR (k : Fin 4) : ContDiffOn ℝ n (R k) O :=
        (transition_mul_smooth ih ((hAB k).2.of_le hn)).sub
          (transition_mul_smooth ((hAB k).1.of_le hn) ih)
      have hClass := (transition_derivative_smooth hR).congr
        (fun x hx => (hDeriv x hx).fderiv)
      exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := n) hO).mpr
        ⟨hDiff, by simp, hClass⟩
  refine ⟨hH, fun k => (transition_mul_smooth hH (hAB k).2).sub
    (transition_mul_smooth (hAB k).1 hH), ?_⟩
  intro x hx k
  change fderiv ℝ H x (S4StereographicMetric.basis k) = R k x
  rw [(hDeriv x hx).fderiv]
  exact derivative_reads_basis _ _

private theorem transition_product_row {H G : E4 → Matrix2} {x : E4}
    (hH : DifferentiableAt ℝ H x) (hG : DifferentiableAt ℝ G x) (k : Fin 4) :
    D (fun y => H y * G y) k x = D H k x * G x + H x * D G k x := by
  have hL : HasFDerivAt (fun y => transition_multiplication (H y))
      (transition_multiplication.comp (fderiv ℝ H x)) x :=
    transition_multiplication.hasFDerivAt.comp x hH.hasFDerivAt
  have hD := (hL.clm_apply hG.hasFDerivAt).fderiv
  calc
    _ = H x * D G k x + D H k x * G x := congrArg
      (fun L : E4 →L[ℝ] Matrix2 => L (S4StereographicMetric.basis k)) hD
    _ = _ := add_comm _ _

private def transition_adjoint : Matrix2 →L[ℝ] Matrix2 :=
  (show Matrix2 →ₗ[ℝ] Matrix2 from
    ⟨⟨Matrix.conjTranspose, Matrix.conjTranspose_add⟩, fun c A => by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.smul_apply]⟩).toContinuousLinearMap

private theorem matrix_mul_inverse (g : SU2) :
    (g : Matrix2) * (↑((g)⁻¹ : SU2) : Matrix2) = 1 :=
  congrArg (fun z : SU2 => (z : Matrix2)) (mul_inv_cancel g)

private theorem matrix_inverse_mul (g : SU2) :
    (↑((g)⁻¹ : SU2) : Matrix2) * (g : Matrix2) = 1 :=
  congrArg (fun z : SU2 => (z : Matrix2)) (inv_mul_cancel g)

private theorem matrix_inverse_adjoint (g : SU2) :
    (↑((g)⁻¹ : SU2) : Matrix2) = (g : Matrix2)ᴴ := by
  have h : (g : Matrix2) * (g : Matrix2)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  calc
    _ = (↑((g)⁻¹ : SU2) : Matrix2) * ((g : Matrix2) * (g : Matrix2)ᴴ) := by rw [h, mul_one]
    _ = _ := by rw [← mul_assoc, matrix_inverse_mul, one_mul]

theorem the_actual_smooth_relative_inverse_keeps_its_reversed_first_row :
    ExpectedActualSmoothRelativeInverseKeepsItsReversedFirstRow := by
  intro O h A B H G hO hH hEq
  have hG : ContDiffOn ℝ ∞ G O := (transition_adjoint.contDiff.comp_contDiffOn hH).congr
    (fun x _ => matrix_inverse_adjoint (h x))
  refine ⟨hG, ?_⟩
  intro k x hx
  have hOne : (fun y => H y * G y) = (fun _ : E4 => (1 : Matrix2)) :=
    funext (fun y => matrix_mul_inverse (h y))
  have h0 : D (fun y => H y * G y) k x = 0 := by
    rw [hOne]
    change fderiv ℝ (fun _ : E4 => (1 : Matrix2)) x (S4StereographicMetric.basis k) = 0
    simp
  rw [transition_product_row ((hH.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
    ((hG.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)) k, hEq k x hx] at h0
  have hHG : H x * G x = 1 := matrix_mul_inverse (h x)
  have hGH : G x * H x = 1 := matrix_inverse_mul (h x)
  have hLinear : G x * ((H x * B k x - A k x * H x) * G x + H x * D G k x) = 0 := by rw [h0, mul_zero]
  have hReduce :
      G x * ((H x * B k x - A k x * H x) * G x + H x * D G k x) =
        (G x * H x) * B k x * G x - G x * A k x * (H x * G x) +
          (G x * H x) * D G k x := by
    noncomm_ring
  rw [hReduce, hGH, hHG, one_mul, mul_one, one_mul] at hLinear
  calc
    D G k x = -(B k x * G x - G x * A k x) := by
      apply eq_neg_of_add_eq_zero_left
      rw [add_comm]
      exact hLinear
    _ = _ := by rw [neg_sub]

end LocalProofs


section ManifoldRows

open scoped Matrix.Norms.Elementwise

private theorem open_subtype_derivative {Ω : Opens E4} (x : Ω) :
    HasMFDerivAt (𝓡 4) (𝓡 4) (Subtype.val : Ω → E4) x (ContinuousLinearMap.id ℝ E4) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hv : (fun z : E4 => (((extChartAt (𝓡 4) x).symm z : Ω) : E4)) =ᶠ[𝓝 (x : E4)] id := by
    filter_upwards [Ω.isOpen.mem_nhds x.property] with y hy
    let z : Ω := ⟨y, hy⟩
    have hSource : z ∈ (extChartAt (𝓡 4) x).source := by
      rw [extChartAt_source]
      exact ⟨Set.mem_univ z, by trivial⟩
    have he := (extChartAt (𝓡 4) x).left_inv hSource
    have hz : extChartAt (𝓡 4) x z = y := rfl
    rw [hz] at he
    exact congrArg (fun a : Ω => (a : E4)) he
  change HasFDerivWithinAt (fun z : E4 => (((extChartAt (𝓡 4) x).symm z : Ω) : E4))
    (ContinuousLinearMap.id ℝ E4) (Set.range (𝓡 4 : E4 → E4)) (x : E4)
  exact ((hasFDerivAt_id (x : E4)).congr_of_eventuallyEq hv).hasFDerivWithinAt

private def read_matrix_entry (p q : Fin 2) : Matrix2 →L[ℝ] ℂ :=
  (show Matrix2 →ₗ[ℝ] ℂ from ⟨⟨fun M => M p q, fun _ _ => rfl⟩, fun _ _ => rfl⟩).toContinuousLinearMap

private theorem matrix_derivative_on_open_subtype {Ω : Opens E4} {H : E4 → Matrix2}
    {x : Ω} {L : E4 →L[ℝ] Matrix2} (h : HasFDerivAt H L (x : E4))
    (w : TangentSpace (𝓡 4) x) :
    matrixDerivative (fun y : Ω => H y) x w = L w := by
  ext p q
  let E := read_matrix_entry p q
  have hF := (E.hasFDerivAt.comp (x : E4) h).hasMFDerivAt
  have hSub := hF.comp x (open_subtype_derivative x)
  change mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y : Ω => H y p q) x w = L w p q
  exact congrArg (fun T : E4 →L[ℝ] ℂ => T w) hSub.mfderiv

private def matrix_of_linear_rows (f : Fin 2 → Fin 2 → E4 →L[ℝ] ℂ) : E4 →L[ℝ] Matrix2 :=
  (show E4 →ₗ[ℝ] Matrix2 from
    ⟨⟨fun w => Matrix.of (fun p q => f p q w), fun v w => by
      ext p q
      exact (f p q).map_add v w⟩, fun c w => by
      ext p q
      exact (f p q).map_smul c w⟩).toContinuousLinearMap

private theorem gauge_equation_from_basis {Ω : Opens E4} {J : Type v} (U : J → Set Ω)
    (h : J → J → Ω → Matrix2) (a : ChartForms Ω J)
    (hRow : ∀ i j x, x ∈ U i → x ∈ U j → ∀ k,
      matrixDerivative (h i j) x (S4StereographicMetric.basis k) =
        h i j x * chartForm a j x (S4StereographicMetric.basis k) -
          chartForm a i x (S4StereographicMetric.basis k) * h i j x) :
    GaugeEquation U h a := by
  intro i j x hi hj w
  let d := matrix_of_linear_rows
    (fun p q => mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => h i j y p q) x)
  let A (i : J) := matrix_of_linear_rows (fun p q => a i p q x)
  let c : Matrix2 := h i j x
  let Lj : E4 →L[ℝ] Matrix2 := (transition_multiplication c).comp (A j)
  let Li : E4 →L[ℝ] Matrix2 := (transition_multiplication.flip c).comp (A i)
  let L : E4 →L[ℝ] Matrix2 := Lj - Li
  have hEqual : d = L := continuous_linear_eq_on_basis _ _ (fun k => hRow i j x hi hj k)
  exact congrArg (fun K : E4 →L[ℝ] Matrix2 => K w) hEqual

theorem the_actual_euclidean_rows_give_their_manifold_gauge_equation :
    ExpectedActualEuclideanRowsGiveTheirManifoldGaugeEquation.{v} := by
  intro Ω J O h a U _hO hDiff
  apply gauge_equation_from_basis U (fun i j x => (h i j x : Matrix2)) a
  intro i j x hi hj k
  exact (matrix_derivative_on_open_subtype (hDiff i j x hi hj) (S4StereographicMetric.basis k)).trans
    (derivative_reads_basis _ k)

end ManifoldRows

open scoped Matrix.Norms.L2Operator in
theorem the_actual_gauge_basis_equation_supplies_the_same_native_connection :
    ExpectedActualGaugeBasisEquationSuppliesTheSameNativeConnection.{u,v} := by
  intro I J _ _ Ω O P Q V F G h h' indexAt a U hSmooth hIndex hFrame hV hC hC' hOverlap ha hBasis
  have hEq := gauge_equation_from_basis U (fun i j (x : Ω) => (h i j x : Matrix2)) a hBasis
  exact OriginalProjectionFramesCarryTheirActualNativeConnection.the_actual_smooth_polar_gauge_carries_the_same_chart_connection_into_native_realization
    I J Ω O P Q V F G h h' indexAt a hSmooth hIndex hFrame hV hC hC' hOverlap ha hEq

end KnotHolonomy.ProofExecution20261113.OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows

