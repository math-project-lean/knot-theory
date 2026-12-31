import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

noncomputable section
open Set Matrix
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra

open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead transformedValue)

abbrev V := ASDAdjoint.AdjointModel

def skewPart (M : Matrix2) : Matrix2 := (1 / 2 : ℂ) • (M - star M)

def skewTracePart (M : Matrix2) : Matrix2 :=
  skewPart M - (Matrix.trace (skewPart M) / 2) • (1 : Matrix2)

def firstDet (G P : Matrix2) : ℂ :=
  G 0 0 * P 1 1 + P 0 0 * G 1 1 - G 0 1 * P 1 0 - P 0 1 * G 1 0

def actualSpecialUnitaryVelocity (U : SU2) (P : Matrix2) : Prop :=
  P * star (U : Matrix2) + (U : Matrix2) * star P = 0 ∧ firstDet (U : Matrix2) P = 0

def ExpectedActualMatrixAlgebraMaps : Prop :=
  ∃ (mulR : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2)
    (starR : Matrix2 →L[ℝ] Matrix2) (detPairR : Matrix2 →L[ℝ] Matrix2 →L[ℝ] ℂ),
    (∀ A B, mulR A B = A * B) ∧
    (∀ A, starR A = star A) ∧
    (∀ A B, detPairR A B = firstDet A B) ∧
    ∀ A : Matrix2, detPairR A A = 2 * A.det

def ExpectedActualAdjointMatrixProjection : Prop :=
  ∃ (read : V →L[ℝ] Matrix2) (project : Matrix2 →L[ℝ] V),
    (∀ A, read A = matrixRead A) ∧
    (∀ M, read (project M) = skewTracePart M) ∧
    project.comp read = ContinuousLinearMap.id ℝ V ∧
    Set.range read = {M | star M = -M ∧ Matrix.trace M = 0}

def ExpectedActualSpecialUnitaryVelocityRows : Prop :=
  ∀ (U : SU2) (P : Matrix2), actualSpecialUnitaryVelocity U P →
    let Q := ((U⁻¹ : SU2) : Matrix2)
    Q = star (U : Matrix2) ∧ star P = -(Q * P * Q) ∧
    star (P * Q) = -(P * Q) ∧ Matrix.trace (P * Q) = 0 ∧
    ∃! A : V, matrixRead A = P * Q

def ExpectedActualSpecialUnitaryTransformedAdjoint : Prop :=
  ∀ (U : SU2) (A : V) (P : Matrix2), actualSpecialUnitaryVelocity U P →
    ∃! a : V, matrixRead a = transformedValue U A P


open ASDSectors (SU2Model)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (actualAd the_original_adjoint_rows_read_the_same_unitary_matrix)
open private matrixOperator_read matrix_inverse_left matrix_inverse_right from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

private def realContinuousBilinear {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : Matrix2 →ₗ[ℝ] Matrix2 →ₗ[ℝ] W) : Matrix2 →L[ℝ] Matrix2 →L[ℝ] W :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp b).toContinuousLinearMap

private def realStar : Matrix2 →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun r M => by simp [star_smul, star_trivial] }

private def detPairLinear : Matrix2 →ₗ[ℝ] Matrix2 →ₗ[ℝ] ℂ := by
  refine LinearMap.mk₂ ℝ firstDet ?_ ?_ ?_ ?_
  · intro A B C
    simp only [firstDet, Matrix.add_apply]
    ring
  · intro r A B
    simp only [firstDet, Matrix.smul_apply, Complex.real_smul]
    ring
  · intro A B C
    simp only [firstDet, Matrix.add_apply]
    ring
  · intro r A B
    simp only [firstDet, Matrix.smul_apply, Complex.real_smul]
    ring

theorem the_actual_su2_matrix_algebra_has_its_real_continuous_maps :
    ExpectedActualMatrixAlgebraMaps := by
  refine ⟨realContinuousBilinear (LinearMap.mul ℝ Matrix2), realStar,
    realContinuousBilinear detPairLinear, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro A
  change firstDet A A = 2 * A.det
  rw [Matrix.det_fin_two, firstDet]
  ring

private def skewLinear : Matrix2 →ₗ[ℝ] Matrix2 :=
  (1 / 2 : ℝ) • (LinearMap.id - realStar.toLinearMap)

private lemma skewLinear_apply (M : Matrix2) : skewLinear M = skewPart M := by
  ext i j
  change ((1 / 2 : ℝ) • (M - star M)) i j = ((1 / 2 : ℂ) • (M - star M)) i j
  simp [Complex.real_smul]

private def removeScalarTrace : Matrix2 →ₗ[ℂ] Matrix2 :=
  LinearMap.id -
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (1 : Matrix2)).comp
      ((1 / 2 : ℂ) • Matrix.traceLinearMap (Fin 2) ℂ ℂ)

private def skewTraceLinear : Matrix2 →ₗ[ℝ] Matrix2 :=
  (removeScalarTrace.restrictScalars ℝ).comp skewLinear

private lemma skewTraceLinear_apply (M : Matrix2) : skewTraceLinear M = skewTracePart M := by
  change removeScalarTrace (skewLinear M) = skewTracePart M
  rw [skewLinear_apply]
  change skewPart M - ((1 / 2 : ℂ) * Matrix.trace (skewPart M)) • (1 : Matrix2) =
    skewPart M - (Matrix.trace (skewPart M) / 2) • (1 : Matrix2)
  rw [mul_comm, ← div_eq_mul_one_div]

private lemma skewTracePart_spec (M : Matrix2) :
    star (skewTracePart M) = -(skewTracePart M) ∧ Matrix.trace (skewTracePart M) = 0 := by
  have hHalf : star (1 / 2 : ℂ) = 1 / 2 := by rw [star_div₀, star_one, star_ofNat]
  have hSkew : star (skewPart M) = -(skewPart M) := by
    rw [skewPart, star_smul, hHalf, star_sub, star_star, ← smul_neg, neg_sub]
  have hTrace : star (Matrix.trace (skewPart M)) = -Matrix.trace (skewPart M) := by
    rw [← Matrix.trace_conjTranspose]
    change Matrix.trace (star (skewPart M)) = _
    rw [hSkew, Matrix.trace_neg]
  have hScale : star (Matrix.trace (skewPart M) / 2) = -(Matrix.trace (skewPart M) / 2) := by
    rw [star_div₀, hTrace, star_ofNat, neg_div]
  constructor
  · rw [skewTracePart, star_sub, star_smul, hSkew, hScale, star_one, neg_smul]
    abel
  · rw [skewTracePart, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    ring

private lemma skewTracePart_fixed (M : Matrix2)
    (h : star M = -M ∧ Matrix.trace M = 0) : skewTracePart M = M := by
  have hSkew : skewPart M = M := by
    rw [skewPart, h.1, sub_neg_eq_add, ← two_smul ℂ M, smul_smul]
    norm_num
  rw [skewTracePart, hSkew, h.2, zero_div, zero_smul, sub_zero]

private abbrev asOperator : Matrix2 ≃⋆ₐ[ℂ] ASDAdjoint.EndModel := Matrix.toEuclideanCLM

private lemma asOperator_injective : Function.Injective (fun M : Matrix2 => asOperator M) :=
  asOperator.injective

private lemma operator_read (A : V) :
    asOperator (matrixRead A) = ASDAdjoint.AdjointFiber.toEnd SU2Model A :=
  matrixOperator_read A

private lemma operator_trace (M : Matrix2) :
    LinearMap.trace ℂ SU2Model (asOperator M).toLinearMap = Matrix.trace M := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_toLin]

private lemma matrixRead_spec (A : V) : star (matrixRead A) = -matrixRead A ∧
    Matrix.trace (matrixRead A) = 0 := by
  constructor
  · apply asOperator_injective
    change asOperator (star (matrixRead A)) = asOperator (-(matrixRead A))
    rw [map_star asOperator, map_neg asOperator, operator_read]
    exact skewAdjoint.mem_iff.mp A.property.1
  · rw [← operator_trace, operator_read]
    exact A.property.2

private def ofSkewTrace (M : Matrix2) (h : star M = -M ∧ Matrix.trace M = 0) : V := by
  refine ⟨(ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm (asOperator M), ?_⟩
  constructor
  · change star (asOperator M) = -(asOperator M)
    rw [← map_star, h.1, map_neg]
  · change LinearMap.trace ℂ SU2Model (asOperator M).toLinearMap = 0
    rw [operator_trace, h.2]

private lemma matrixRead_ofSkewTrace (M : Matrix2)
    (h : star M = -M ∧ Matrix.trace M = 0) : matrixRead (ofSkewTrace M h) = M := by
  apply asOperator_injective
  exact operator_read (ofSkewTrace M h)

private def actualRead : V →L[ℝ] Matrix2 :=
  ((asOperator.symm.toAlgEquiv.toLinearMap.restrictScalars ℝ).toContinuousLinearMap).comp
    (ASDAdjoint.AdjointFiber.endInclusion SU2Model)

private lemma actualRead_eq (A : V) : actualRead A = matrixRead A := by
  apply asOperator_injective
  change asOperator (asOperator.symm (ASDAdjoint.AdjointFiber.endInclusion SU2Model A)) =
    asOperator (matrixRead A)
  rw [asOperator.apply_symm_apply, operator_read]
  rfl

private lemma actualRead_injective : Function.Injective actualRead := by
  intro A B h
  apply the_original_adjoint_rows_read_the_same_unitary_matrix.1
  simpa only [actualRead_eq] using h

private def projectValue (M : Matrix2) : V := ofSkewTrace (skewTracePart M) (skewTracePart_spec M)

private lemma read_projectValue (M : Matrix2) : actualRead (projectValue M) = skewTraceLinear M := by
  rw [actualRead_eq, skewTraceLinear_apply]
  exact matrixRead_ofSkewTrace _ _

private def actualProject : Matrix2 →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := projectValue
      map_add' := fun M N => actualRead_injective (by simp only [map_add, read_projectValue])
      map_smul' := fun r M => actualRead_injective (by simp only [map_smul, read_projectValue, RingHom.id_apply]) }

private lemma read_actualProject (M : Matrix2) : actualRead (actualProject M) = skewTracePart M := by
  change actualRead (projectValue M) = skewTracePart M
  rw [read_projectValue, skewTraceLinear_apply]

theorem the_actual_adjoint_matrix_read_has_its_skew_trace_projection :
    ExpectedActualAdjointMatrixProjection := by
  refine ⟨actualRead, actualProject, actualRead_eq, read_actualProject, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro A
    change actualProject (actualRead A) = A
    apply actualRead_injective
    rw [read_actualProject, actualRead_eq]
    exact skewTracePart_fixed _ (matrixRead_spec A)
  · ext M
    constructor
    · rintro ⟨A, rfl⟩
      rw [actualRead_eq]
      exact matrixRead_spec A
    · intro h
      exact ⟨actualProject M, (read_actualProject M).trans (skewTracePart_fixed M h)⟩

private lemma unique_matrixRead (M : Matrix2) (h : star M = -M ∧ Matrix.trace M = 0) :
    ∃! A : V, matrixRead A = M := by
  refine ⟨ofSkewTrace M h, matrixRead_ofSkewTrace M h, fun A hA => ?_⟩
  exact the_original_adjoint_rows_read_the_same_unitary_matrix.1
    (hA.trans (matrixRead_ofSkewTrace M h).symm)

private lemma inverse_eq_adjugate (U : SU2) :
    ((U⁻¹ : SU2) : Matrix2) = Matrix.adjugate (U : Matrix2) := by
  have hdet : (U : Matrix2).det = 1 := U.property.2
  have hAdj : (U : Matrix2) * Matrix.adjugate (U : Matrix2) = 1 := by
    rw [Matrix.mul_adjugate, hdet, one_smul]
  calc
    ((U⁻¹ : SU2) : Matrix2) = ((U⁻¹ : SU2) : Matrix2) * 1 := (mul_one _).symm
    _ = ((U⁻¹ : SU2) : Matrix2) * ((U : Matrix2) * Matrix.adjugate (U : Matrix2)) := by
      rw [hAdj]
    _ = Matrix.adjugate (U : Matrix2) := by rw [← mul_assoc, matrix_inverse_left, one_mul]

private lemma trace_times_inverse (U : SU2) (P : Matrix2) :
    Matrix.trace (P * ((U⁻¹ : SU2) : Matrix2)) = firstDet (U : Matrix2) P := by
  rw [inverse_eq_adjugate, Matrix.adjugate_fin_two]
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, firstDet]
  ring

theorem the_same_special_unitary_velocity_has_its_actual_inverse_and_adjoint_rows :
    ExpectedActualSpecialUnitaryVelocityRows := by
  intro U P hP
  dsimp only
  let G := (U : Matrix2)
  let Q := ((U⁻¹ : SU2) : Matrix2)
  change Q = star G ∧ star P = -(Q * P * Q) ∧
    star (P * Q) = -(P * Q) ∧ Matrix.trace (P * Q) = 0 ∧ ∃! A : V, matrixRead A = P * Q
  have hQ : Q = star G := rfl
  have hLeft : Q * G = 1 := matrix_inverse_left U
  have hRight : G * Q = 1 := matrix_inverse_right U
  have hUnit : P * Q + G * star P = 0 := hP.1
  have hInvRow : star P = -(Q * P * Q) := by
    have h := congrArg (fun M : Matrix2 => Q * M) hUnit
    change Q * (P * Q + G * star P) = Q * 0 at h
    rw [mul_add, ← mul_assoc Q P Q, ← mul_assoc Q G (star P), hLeft, one_mul, mul_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hSkew : star (P * Q) = -(P * Q) := by
    have hStarQ : star Q = G := by rw [hQ, star_star]
    rw [star_mul, hStarQ, hInvRow, mul_neg, ← mul_assoc G (Q * P) Q,
      ← mul_assoc G Q P, hRight, one_mul]
  have hTrace : Matrix.trace (P * Q) = 0 := (trace_times_inverse U P).trans hP.2
  exact ⟨hQ, hInvRow, hSkew, hTrace, unique_matrixRead (P * Q) ⟨hSkew, hTrace⟩⟩

theorem the_same_special_unitary_transformed_matrix_has_its_actual_adjoint_value :
    ExpectedActualSpecialUnitaryTransformedAdjoint := by
  intro U A P hP
  obtain ⟨Z, hZ, _⟩ :=
    (the_same_special_unitary_velocity_has_its_actual_inverse_and_adjoint_rows U P hP).2.2.2.2
  let a := actualAd U A - Z
  have hRead := the_original_adjoint_rows_read_the_same_unitary_matrix
  have ha : matrixRead a = transformedValue U A P := by
    change matrixRead (actualAd U A - Z) = transformedValue U A P
    rw [hRead.2.1, hRead.2.2.2.2, hZ]
    rfl
  exact ⟨a, ha, fun a' ha' => hRead.1 (ha'.trans ha.symm)⟩



end KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
