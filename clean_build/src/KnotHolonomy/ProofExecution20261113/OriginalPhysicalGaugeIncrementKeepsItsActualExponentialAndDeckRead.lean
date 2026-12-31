import KnotHolonomy.ProofExecution20261113.OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement
import KnotHolonomy.ProofExecution20261113.OriginalCompactGaugeLimitKeepsItsActualDeckAction

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open scoped KnotHolonomy.ProofExecution20261113.OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 220000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeIncrementKeepsItsActualExponentialAndDeckRead

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ Jet weakJet)
open OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualAd)
open OriginalPhysicalTracelessSkewMatrixHasItsActualSU2Exponential (expTerms)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

def HasActualPhysicalExponentialRead (X : Submodule ℝ (Jet V))
    (Y : Submodule ℝ (Jet Matrix2)) (I : X →L[ℝ] Y) (G : X → Y) (U : X → E4 → SU2) : Prop :=
  (∀ ξ : X, (fun x : E4 => (I ξ).val.1 x) =ᵐ[μ] fun x => matrixRead (ξ.val.1 x)) ∧
  ContDiff ℝ ∞ G ∧ HasFDerivAt G (-I) 0 ∧
  (∀ᵐ x ∂μ, (G 0).val.1 x = (1 : Matrix2)) ∧
  ∀ ξ : X, Measurable (U ξ) ∧
    ((fun x : E4 => (G ξ).val.1 x) =ᵐ[μ] fun x => (U ξ x : Matrix2)) ∧
    (∀ᵐ x ∂μ, HasSum (expTerms (matrixRead (ξ.val.1 x))) (((U ξ x)⁻¹ : SU2) : Matrix2))

def ExpectedActualPhysicalExponentialIsItsLiteralSeriesAndHasItsDeckRead : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (Jet V)) (Y : Submodule ℝ (Jet Matrix2)) [CompleteSpace Y],
    (X : Set (Jet V)) = {a | weakJet a} → (Y : Set (Jet Matrix2)) = {a | weakJet a} →
    ∃ (I : X →L[ℝ] Y) (G : X → Y) (U : X → E4 → SU2),
      HasActualPhysicalExponentialRead X Y I G U ∧
      ∀ (ξ ξ' : X) (O : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2),
        ((fun x : E4 => ξ'.val.1 x) =ᵐ[μ] fun x => actualAd τ (ξ.val.1 (O x))) →
        (fun x : E4 => U ξ' x) =ᵐ[μ] fun x => τ * U ξ (O x) * τ⁻¹

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (Ball)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative (Closed)
open OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement
  (the_same_physical_weak_jet_has_its_actual_matrix_embedding
    the_same_negative_matrix_exponential_has_its_actual_gauge_reads)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalCompactGaugeLimitKeepsItsActualDeckAction
  (matrixConjugate the_actual_orthogonal_unit_ball_preserves_its_restricted_volume)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_su2_matrix_algebra_has_its_real_continuous_maps)
open private matrix_inverse_left matrix_inverse_right from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open private readClosed_at_ball from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalAdjointJetSuppliesItsActualGaugeIncrement

private theorem matrixConjugate_mul (τ : SU2) (A B : Matrix2) :
    matrixConjugate τ (A * B) = matrixConjugate τ A * matrixConjugate τ B := by
  let u : Matrix2 := τ
  let q : Matrix2 := (τ⁻¹ : SU2)
  change u * (A * B) * q = (u * A * q) * (u * B * q)
  have hqu : q * u = 1 := matrix_inverse_left τ
  calc
    _ = u * A * (1 : Matrix2) * B * q := by simp only [mul_one, mul_assoc]
    _ = u * A * (q * u) * B * q := by rw [hqu]
    _ = _ := by simp only [mul_assoc]

private theorem matrixConjugate_pow (τ : SU2) (A : Matrix2) (n : ℕ) :
    matrixConjugate τ (A ^ n) = matrixConjugate τ A ^ n := by
  induction n with
  | zero => simp only [pow_zero, matrixConjugate, mul_one, matrix_inverse_right]
  | succ n ih => simp only [pow_succ, matrixConjugate_mul, ih]

private theorem matrixConjugate_expTerms_hasSum (τ : SU2) {A L : Matrix2}
    (h : HasSum (expTerms A) L) :
    HasSum (expTerms (matrixConjugate τ A)) (matrixConjugate τ L) := by
  obtain ⟨mulR, _, _, hMul, _, _, _⟩ := the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  let C : Matrix2 →L[ℝ] Matrix2 :=
    (mulR.flip (↑(τ⁻¹ : SU2) : Matrix2)).comp (mulR (τ : Matrix2))
  have hC (M : Matrix2) : C M = matrixConjugate τ M := by
    change mulR (mulR (τ : Matrix2) M) (↑(τ⁻¹ : SU2) : Matrix2) = _
    rw [hMul, hMul]
    rfl
  have hTerm (n : ℕ) : C (expTerms A n) = expTerms (matrixConjugate τ A) n := by
    change C (((n.factorial : ℝ)⁻¹) • A ^ n) =
      ((n.factorial : ℝ)⁻¹) • matrixConjugate τ A ^ n
    rw [map_smul, hC, matrixConjugate_pow]
  simpa only [hTerm, hC] using C.hasSum h

private theorem su2_eq_of_conjugate_inverse_series (τ U U' : SU2) (A : Matrix2)
    (h : HasSum (expTerms A) (↑(U⁻¹ : SU2) : Matrix2))
    (h' : HasSum (expTerms (matrixConjugate τ A)) (↑(U'⁻¹ : SU2) : Matrix2)) :
    U' = τ * U * τ⁻¹ := by
  have hInv : U'⁻¹ = τ * U⁻¹ * τ⁻¹ := by
    apply Subtype.ext
    change (↑(U'⁻¹ : SU2) : Matrix2) = matrixConjugate τ (↑(U⁻¹ : SU2) : Matrix2)
    exact h'.unique (matrixConjugate_expTerms_hasSum τ h)
  have hEq := congrArg (fun v : SU2 => v⁻¹) hInv
  simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using hEq

theorem the_same_actual_physical_exponential_is_its_literal_series_and_has_its_deck_read :
    ExpectedActualPhysicalExponentialIsItsLiteralSeriesAndHasItsDeckRead := by
  intro X Y _ hX hY
  obtain ⟨_, I, _, _, hEmbedded⟩ :=
    the_same_physical_weak_jet_has_its_actual_matrix_embedding X Y hX hY
  obtain ⟨B, F, _, _, _, _, hSmooth, hZero, hDeriv, _, hGauge⟩ :=
    the_same_negative_matrix_exponential_has_its_actual_gauge_reads Y hY
  let G : X → Y := F ∘ I
  have hValue (ξ : X) :
      (fun x : E4 => (I ξ).val.1 x) =ᵐ[μ] fun x => matrixRead (ξ.val.1 x) :=
    (hEmbedded ξ).mono fun _ hx => hx.1
  have hSmoothG : ContDiff ℝ ∞ G := hSmooth.comp I.contDiff
  have hI0 : I (0 : X) = 0 := I.map_zero
  have hDerivG : HasFDerivAt G (-I) 0 := by
    have hAt : HasFDerivAt F (-(ContinuousLinearMap.id ℝ Y)) (I (0 : X)) := by
      rw [hI0]
      exact hDeriv
    have hComp : (-(ContinuousLinearMap.id ℝ Y)).comp I = -I := by
      apply ContinuousLinearMap.ext
      intro ξ
      rfl
    have h := hAt.comp (0 : X) I.hasFDerivAt
    rw [hComp] at h
    exact h
  have hZeroG : G 0 = B.one := by
    change F (I 0) = B.one
    rw [hI0, hZero]
  have hOne : ∀ᵐ x ∂μ, (G 0).val.1 x = (1 : Matrix2) := by
    rw [hZeroG]
    have hBall : ∀ᵐ x ∂μ, x ∈ Ball := ae_restrict_mem Metric.isOpen_ball.measurableSet
    filter_upwards [hBall, B.evalActual B.one] with x hx hr
    exact (hr.symm.trans (readClosed_at_ball (B.eval B.one) x hx)).trans
      (B.evalOne ⟨x, Metric.ball_subset_closedBall hx⟩)
  have hSkewTrace (ξ : X) : ∀ᵐ x ∂μ,
      star ((I ξ).val.1 x) = -((I ξ).val.1 x) ∧ Matrix.trace ((I ξ).val.1 x) = 0 :=
    (hEmbedded ξ).mono fun _ hx => hx.2
  choose U₀ hMeas hRead₀ hSeries₀ using fun ξ : X => hGauge (I ξ) (hSkewTrace ξ)
  let U (ξ : X) : E4 → SU2 := (hMeas ξ).mk (U₀ ξ)
  have hEq (ξ : X) : U₀ ξ =ᵐ[μ] U ξ := (hMeas ξ).ae_eq_mk
  have hRead (ξ : X) :
      (fun x : E4 => (G ξ).val.1 x) =ᵐ[μ] fun x => (U ξ x : Matrix2) :=
    (hRead₀ ξ).trans ((hEq ξ).mono fun _ hx => congrArg (fun v : SU2 => (v : Matrix2)) hx)
  have hSeries (ξ : X) : ∀ᵐ x ∂μ,
      HasSum (expTerms (matrixRead (ξ.val.1 x))) (↑((U ξ x)⁻¹ : SU2) : Matrix2) := by
    filter_upwards [hValue ξ, hSeries₀ ξ, hEq ξ] with x hx hh hU
    simpa only [hx, hU] using hh
  refine ⟨I, G, U, ⟨hValue, hSmoothG, hDerivG, hOne, fun ξ =>
    ⟨(hMeas ξ).measurable_mk, hRead ξ, hSeries ξ⟩⟩, ?_⟩
  intro ξ ξ' O τ hDeck
  have hO := the_actual_orthogonal_unit_ball_preserves_its_restricted_volume O
  have hPull : ∀ᵐ x ∂μ,
      HasSum (expTerms (matrixRead (ξ.val.1 (O x)))) (↑((U ξ (O x))⁻¹ : SU2) : Matrix2) :=
    hO.quasiMeasurePreserving.ae (hSeries ξ)
  obtain ⟨_, _, _, _, hAd⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  filter_upwards [hDeck, hSeries ξ', hPull] with x hx hNew hOld
  have hMatrix : matrixRead (ξ'.val.1 x) = matrixConjugate τ (matrixRead (ξ.val.1 (O x))) :=
    (congrArg matrixRead hx).trans (hAd τ (ξ.val.1 (O x)))
  rw [hMatrix] at hNew
  exact su2_eq_of_conjugate_inverse_series τ (U ξ (O x)) (U ξ' x) _ hOld hNew

#print axioms the_same_actual_physical_exponential_is_its_literal_series_and_has_its_deck_read

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalGaugeIncrementKeepsItsActualExponentialAndDeckRead
