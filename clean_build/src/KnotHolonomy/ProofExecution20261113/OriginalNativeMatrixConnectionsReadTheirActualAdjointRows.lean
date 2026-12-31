import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeMatrixConnectionsReadTheirActualAdjointRows

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V Gram metricTwoSquare)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (WeakFirstJet derivativeRow)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature (nativeWeakGaugeValue nativeWeakGaugeJet)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead curvatureRow actualAd actualGaugeRows)

structure ActualNativeAdjointRead where
  read : V →L[ℝ] Matrix2
  lift : Matrix2 →L[ℝ] V
  read_exact : ∀ a, read a = matrixRead a
  read_mem : ∀ a, read a ∈ su2
  lift_read : ∀ a, lift (read a) = a
  read_lift_on_su2 : ∀ X : Matrix2, X ∈ su2 → read (lift X) = X

private def ExpectedActualMatrixAdjointSkewTraceProjectionKeepsItsSameValues : Prop :=
  ∃ P : Matrix2 →L[ℝ] Matrix2,
    (∀ M : Matrix2, P M =
      (1 / 2 : ℝ) • (M - Mᴴ) -
        ((1 / 2 : ℂ) * Matrix.trace ((1 / 2 : ℝ) • (M - Mᴴ))) • (1 : Matrix2)) ∧
    (∀ M : Matrix2, P M ∈ su2) ∧ ∀ M : Matrix2, M ∈ su2 → P M = M

private def ExpectedActualNativeAdjointMatrixReadHasItsSameLinearLift : Prop :=
  Nonempty ActualNativeAdjointRead

private def ExpectedActualC1UnitaryGaugeHasItsSameAdjointTangentRows : Prop :=
  ∀ (W : Set E4) (k : E4 → SU2) (D : Fin 4 → E4 → Matrix2),
    let U := fun x => (k x : Matrix2)
    IsOpen W → ContDiffOn ℝ 1 U W → (∀ i x, x ∈ W → derivativeRow U i x = D i x) →
    ∀ i x, x ∈ W → D i x * (U x)ᴴ ∈ su2 ∧
      (D i x)ᴴ = -(U x)ᴴ * D i x * (U x)ᴴ

private def ExpectedActualGaugeValueStaysInItsSameNativeAdjoint : Prop :=
  ∀ (W : Set E4) (k : E4 → SU2) (A : Fin 4 → E4 → V) (D : Fin 4 → E4 → Matrix2),
    let U := fun x => (k x : Matrix2)
    let Aₘ := fun i x => matrixRead (A i x)
    (∀ i x, x ∈ W → D i x * (U x)ᴴ ∈ su2) →
    ∀ i x, x ∈ W → nativeWeakGaugeValue U Aₘ D i x ∈ su2

private def ExpectedActualWeakAdjointMatrixJetHasItsSameRangedDerivative : Prop :=
  ∀ (C : ActualNativeAdjointRead) (W : Set E4) (f : E4 → Matrix2)
    (g : Fin 4 → E4 → Matrix2),
    let μ := (volume : Measure E4).restrict W
    IsOpen W → WeakFirstJet W f g → (∀ x ∈ W, f x ∈ su2) →
    ∀ᵐ x ∂μ, ∀ i, g i x ∈ su2 ∧ C.read (C.lift (g i x)) = g i x

private def ExpectedActualWeakMatrixFirstJetLiftsToItsSameAdjointFirstJet : Prop :=
  ∀ (C : ActualNativeAdjointRead) (W : Set E4) (f : E4 → Matrix2)
    (g : Fin 4 → E4 → Matrix2),
    let μ := (volume : Measure E4).restrict W
    IsOpen W → WeakFirstJet W f g → (∀ x ∈ W, f x ∈ su2) →
    (∀ x ∈ W, matrixRead (C.lift (f x)) = f x) ∧
    (∀ i, (fun x => matrixRead (C.lift (g i x))) =ᵐ[μ] g i) ∧
    WeakFirstJet W (C.lift ∘ f) (fun i => C.lift ∘ g i)

private def ExpectedActualNativeColorCurvatureCarriesItsSameRealForcingRow : Prop :=
  ∀ (W : Set E4) (U : E4 → SU2) (A a : Fin 4 → E4 → V)
    (J j : Fin 4 → Fin 4 → E4 → V) (d : Fin 4 → Fin 4 → E4 → ℝ) (ζ : E4 → V),
    let μ := (volume : Measure E4).restrict W
    let F := fun x => curvatureRow (fun i => A i x) (fun l i => J l i x)
    let f := fun x => curvatureRow (fun i => a i x) (fun l i => j l i x)
    (∀ᵐ x ∂μ, ∀ i l, f x i l = actualAd (U x) (F x i l)) →
    (fun x => ∑ i, ∑ l, d i l x • F x i l) =ᵐ[μ] ζ →
    (fun x => ∑ i, ∑ l, d i l x • f x i l) =ᵐ[μ] fun x => actualAd (U x) (ζ x)

private def ExpectedActualWeakNativeMatrixGaugeSuppliesItsSamePhysicalAdjointCurvature : Prop :=
  ∀ (W : Set E4) (k : E4 → SU2) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (D : Fin 4 → E4 → Matrix2) (H : Fin 4 → Fin 4 → E4 → Matrix2) (M : E4 → Gram),
    let μ := (volume : Measure E4).restrict W
    let U := fun x => (k x : Matrix2)
    let Aₘ := fun i x => matrixRead (A i x)
    let Jₘ := fun l i x => matrixRead (J l i x)
    let B := nativeWeakGaugeValue U Aₘ D
    let Q := nativeWeakGaugeJet U Aₘ D Jₘ H
    IsOpen W → ContDiffOn ℝ 1 U W → (∀ i x, x ∈ W → derivativeRow U i x = D i x) →
    (∀ᵐ x ∂μ, ∀ i l, H i l x = H l i x) →
    (∀ i, WeakFirstJet W (B i) (fun l => Q l i)) →
    ∃ (C : ActualNativeAdjointRead) (a : Fin 4 → E4 → V) (j : Fin 4 → Fin 4 → E4 → V),
      let F := fun x => curvatureRow (fun i => A i x) (fun i l => J i l x)
      let f := fun x => curvatureRow (fun i => a i x) (fun i l => j i l x)
      (∀ i, a i = C.lift ∘ B i) ∧ (∀ i l, j i l = C.lift ∘ Q i l) ∧
      (∀ i x, x ∈ W → matrixRead (a i x) = B i x) ∧
      (∀ i l, (fun x => matrixRead (j i l x)) =ᵐ[μ] Q i l) ∧
      (∀ i, WeakFirstJet W (a i) (fun l => j l i)) ∧
      (∀ᵐ x ∂μ, actualGaugeRows (k x) (fun i => A i x) (fun i l => J i l x)
        (fun i => D i x) (fun i l => H i l x) (fun i => a i x) (fun i l => j i l x)) ∧
      (∀ᵐ x ∂μ, ∀ i l, f x i l = actualAd (k x) (F x i l)) ∧
      (fun x => metricTwoSquare (M x) (f x)) =ᵐ[μ] (fun x => metricTwoSquare (M x) (F x)) ∧
      (∀ p : ℝ≥0∞, eLpNorm (fun x => Real.sqrt (metricTwoSquare (M x) (f x))) p μ =
        eLpNorm (fun x => Real.sqrt (metricTwoSquare (M x) (F x))) p μ) ∧
      ∀ (d : Fin 4 → Fin 4 → E4 → ℝ) (ζ : E4 → V),
        (fun x => ∑ i, ∑ l, d i l x • F x i l) =ᵐ[μ] ζ →
        (fun x => ∑ i, ∑ l, d i l x • f x i l) =ᵐ[μ] fun x => actualAd (k x) (ζ x)

open KnotHolonomy.Analysis.SU2AngularConnection (mem_su2)
open KnotHolonomy.FullContracts20261013
open ASDSectors (SU2Model)
open private matrixOperator_read from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
attribute [local instance] LieRing.ofAssociativeRing
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (transformedValue transformedDerivative the_original_adjoint_rows_read_the_same_unitary_matrix
    the_same_actual_gauge_jet_has_its_conjugate_curvature
    the_same_weak_gauge_curvature_preserves_its_physical_norms)

private def matrixAdjoint : Matrix2 →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => Mᴴ
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M => by simp [Matrix.conjTranspose_smul] }

private def skewPart : Matrix2 →L[ℝ] Matrix2 :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Matrix2 - matrixAdjoint)

private def scalarTracePart : Matrix2 →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => ((1 / 2 : ℂ) * Matrix.trace M) • (1 : Matrix2)
      map_add' := fun M N => by rw [Matrix.trace_add, mul_add, add_smul]
      map_smul' := fun r M => by
        change ((1 / 2 : ℂ) * Matrix.trace (r • M)) • (1 : Matrix2) =
          r • (((1 / 2 : ℂ) * Matrix.trace M) • (1 : Matrix2))
        rw [Matrix.trace_smul, mul_smul_comm, smul_assoc] }

private def project : Matrix2 →L[ℝ] Matrix2 :=
  skewPart - scalarTracePart.comp skewPart

private theorem project_formula (M : Matrix2) :
    project M = (1 / 2 : ℝ) • (M - Mᴴ) -
      ((1 / 2 : ℂ) * Matrix.trace ((1 / 2 : ℝ) • (M - Mᴴ))) • (1 : Matrix2) := rfl

private theorem project_mem (M : Matrix2) : project M ∈ su2 := by
  rw [project_formula, mem_su2]
  let S : Matrix2 := (1 / 2 : ℝ) • (M - Mᴴ)
  let c : ℂ := (1 / 2 : ℂ) * Matrix.trace S
  change (S - c • (1 : Matrix2))ᴴ = -(S - c • (1 : Matrix2)) ∧
    Matrix.trace (S - c • (1 : Matrix2)) = 0
  have hs : Sᴴ = -S := by
    change ((1 / 2 : ℝ) • (M - Mᴴ))ᴴ = -((1 / 2 : ℝ) • (M - Mᴴ))
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, star_trivial, ← smul_neg, neg_sub]
  have ht : star (Matrix.trace S) = -Matrix.trace S := by
    rw [← Matrix.trace_conjTranspose, hs, Matrix.trace_neg]
  have hc : star c = -c := by
    change star ((1 / 2 : ℂ) * Matrix.trace S) = -((1 / 2 : ℂ) * Matrix.trace S)
    rw [star_mul, ht]
    simp [mul_comm]
  constructor
  · rw [Matrix.conjTranspose_sub, hs, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hc, neg_smul, neg_sub]
    abel
  · rw [Matrix.trace_sub, Matrix.trace_smul c, Matrix.trace_one, Fintype.card_fin]
    change Matrix.trace S - (1 / 2 * Matrix.trace S) * (2 : ℂ) = 0
    ring

private theorem project_fixed (M : Matrix2) (hM : M ∈ su2) : project M = M := by
  obtain ⟨hstar, htr⟩ := (mem_su2 M).mp hM
  have hskew : (1 / 2 : ℝ) • (M - Mᴴ) = M := by
    rw [hstar, sub_neg_eq_add, smul_add, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      one_smul]
  rw [project_formula, hskew, htr]
  simp

theorem the_actual_matrix_adjoint_skew_trace_projection_keeps_its_same_values :
    ExpectedActualMatrixAdjointSkewTraceProjectionKeepsItsSameValues :=
  ⟨project, project_formula, project_mem, project_fixed⟩

private abbrev modelBasis := EuclideanSpace.basisFun (Fin 2) ℂ

private theorem read_as_toMatrix (a : V) :
    matrixRead a = LinearMap.toMatrix modelBasis.toBasis modelBasis.toBasis
      (ASDAdjoint.AdjointFiber.toEnd SU2Model a).toLinearMap := by
  ext i j
  simp [ASDAdjoint.modelMatrix, LinearMap.toMatrix_apply, modelBasis]

private theorem read_mem_su2 (a : V) : matrixRead a ∈ su2 := by
  rw [mem_su2, read_as_toMatrix]
  have hstar : (ASDAdjoint.AdjointFiber.toEnd SU2Model a).adjoint =
      -(ASDAdjoint.AdjointFiber.toEnd SU2Model a) := a.property.1
  have htrace : LinearMap.trace ℂ SU2Model
      (ASDAdjoint.AdjointFiber.toEnd SU2Model a).toLinearMap = 0 := a.property.2
  constructor
  · rw [← LinearMap.toMatrix_adjoint modelBasis modelBasis, ContinuousLinearMap.adjoint_toLinearMap,
      hstar]
    simp
  · rw [← LinearMap.trace_eq_matrix_trace ℂ modelBasis.toBasis, htrace]

private abbrev matrixOperator := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

private def modelFromSu2 (M : su2) : V := by
  let A : ASDAdjoint.FrobeniusEnd SU2Model :=
    (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm (matrixOperator (M : Matrix2))
  obtain ⟨hstar, htrace⟩ := (mem_su2 (M : Matrix2)).mp M.property
  refine ⟨A, ?_, ?_⟩
  · change star (matrixOperator (M : Matrix2)) = -(matrixOperator (M : Matrix2))
    rw [← map_star matrixOperator, Matrix.star_eq_conjTranspose, hstar, map_neg]
  · change LinearMap.trace ℂ SU2Model (matrixOperator (M : Matrix2)).toLinearMap = 0
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simpa using htrace

private theorem read_modelFromSu2 (M : su2) : matrixRead (modelFromSu2 M) = (M : Matrix2) := by
  apply matrixOperator.injective
  calc
    matrixOperator (matrixRead (modelFromSu2 M)) =
      ASDAdjoint.AdjointFiber.toEnd SU2Model (modelFromSu2 M) := matrixOperator_read _
    _ = matrixOperator (M : Matrix2) := rfl

private def modelToSu2 : V ≃ₗ[ℝ] su2 where
  toFun a := ⟨matrixRead a, read_mem_su2 a⟩
  invFun := modelFromSu2
  left_inv a := the_original_adjoint_rows_read_the_same_unitary_matrix.1 (read_modelFromSu2 _)
  right_inv M := Subtype.ext (read_modelFromSu2 M)
  map_add' a b := Subtype.ext (the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1 a b)
  map_smul' r a := by
    apply Subtype.ext
    ext i j
    change ((r • ASDAdjoint.AdjointFiber.toEnd SU2Model a) (modelBasis j)) i =
      r • ((ASDAdjoint.AdjointFiber.toEnd SU2Model a) (modelBasis j)) i
    rw [_root_.smul_apply, PiLp.smul_apply]

private def projectedSu2 : Matrix2 →ₗ[ℝ] su2 where
  toFun M := ⟨project M, project_mem M⟩
  map_add' M N := Subtype.ext (map_add project M N)
  map_smul' r M := Subtype.ext (map_smul project r M)

private theorem modelToSu2_read (a : V) : ((modelToSu2 a : su2) : Matrix2) = matrixRead a :=
  rfl

private def nativeRead : V →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap (su2.toSubmodule.subtype.comp modelToSu2.toLinearMap)

private def nativeLift : Matrix2 →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (modelToSu2.symm.toLinearMap.comp projectedSu2)

theorem the_actual_native_adjoint_matrix_read_has_its_same_linear_lift :
    ExpectedActualNativeAdjointMatrixReadHasItsSameLinearLift := by
  refine ⟨⟨nativeRead, nativeLift, modelToSu2_read, fun a => (modelToSu2 a).property, ?_, ?_⟩⟩
  · intro a
    change modelToSu2.symm (projectedSu2 ((modelToSu2 a : su2) : Matrix2)) = a
    rw [show projectedSu2 ((modelToSu2 a : su2) : Matrix2) = modelToSu2 a from
      Subtype.ext (project_fixed _ (modelToSu2 a).property), LinearEquiv.symm_apply_apply]
  · intro X hX
    change ((modelToSu2 (modelToSu2.symm (projectedSu2 X)) : su2) : Matrix2) = X
    rw [LinearEquiv.apply_symm_apply]
    exact project_fixed X hX

private theorem inverse_eq_adjoint (k : SU2) :
    (↑(k⁻¹) : Matrix2) = (k : Matrix2)ᴴ := rfl

private theorem adjoint_mul_self (k : SU2) : (k : Matrix2)ᴴ * (k : Matrix2) = 1 :=
  Unitary.star_mul_self_of_mem k.property.1

private theorem mul_adjoint_self (k : SU2) : (k : Matrix2) * (k : Matrix2)ᴴ = 1 :=
  Unitary.mul_star_self_of_mem k.property.1

private theorem adjoint_eq_adjugate (k : SU2) :
    (k : Matrix2)ᴴ = (k : Matrix2).adjugate := by
  have hd : (k : Matrix2).det = 1 := k.property.2
  calc
    (k : Matrix2)ᴴ = (k : Matrix2)ᴴ * ((k : Matrix2) * (k : Matrix2).adjugate) := by
      rw [Matrix.mul_adjugate, hd, one_smul, mul_one]
    _ = _ := by rw [← mul_assoc, adjoint_mul_self, one_mul]

private def matrixEntry (i j : Fin 2) : Matrix2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem trace_logarithmic_derivative {k : E4 → SU2} {x : E4}
    {L : E4 →L[ℝ] Matrix2} (hL : HasFDerivAt (fun y => (k y : Matrix2)) L x) (w : E4) :
    Matrix.trace (L w * (k x : Matrix2)ᴴ) = 0 := by
  let K : Matrix2 := k x
  let D := L w
  have hEntry (i j : Fin 2) :=
    (matrixEntry i j).hasFDerivAt.comp x hL
  have hd := ((hEntry 0 0).mul (hEntry 1 1)).sub ((hEntry 0 1).mul (hEntry 1 0))
  have hDet : ((fun y => (k y : Matrix2) 0 0) * (fun y => (k y : Matrix2) 1 1)) -
      ((fun y => (k y : Matrix2) 0 1) * (fun y => (k y : Matrix2) 1 0)) =
      (fun _ : E4 => (1 : ℂ)) := by
    funext y
    exact (Matrix.det_fin_two (k y : Matrix2)).symm.trans (k y).property.2
  have hZero := hd.fderiv
  change fderiv ℝ (((fun y => (k y : Matrix2) 0 0) * (fun y => (k y : Matrix2) 1 1)) -
    ((fun y => (k y : Matrix2) 0 1) * (fun y => (k y : Matrix2) 1 0))) x = _ at hZero
  rw [hDet, fderiv_const_apply] at hZero
  have hv := congrArg (fun T : E4 →L[ℝ] ℂ => T w) hZero
  change 0 = (K 0 0 * D 1 1 + K 1 1 * D 0 0) -
    (K 0 1 * D 1 0 + K 1 0 * D 0 1) at hv
  rw [adjoint_eq_adjugate]
  change Matrix.trace (D * K.adjugate) = 0
  rw [Matrix.adjugate_fin_two]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -hv

private theorem adjoint_logarithmic_derivative {k : E4 → SU2} {x : E4}
    {L : E4 →L[ℝ] Matrix2} (hL : HasFDerivAt (fun y => (k y : Matrix2)) L x) (w : E4) :
    (L w)ᴴ = -((k x : Matrix2)ᴴ * L w * (k x : Matrix2)ᴴ) := by
  have hd := (HasFDerivAt.mul' hL (matrixAdjoint.hasFDerivAt.comp x hL)).fderiv
  have hOne : ((fun y => (k y : Matrix2)) * (fun y => (k y : Matrix2)ᴴ)) =
      (fun _ : E4 => (1 : Matrix2)) := funext fun y => mul_adjoint_self (k y)
  change fderiv ℝ ((fun y => (k y : Matrix2)) * (fun y => (k y : Matrix2)ᴴ)) x = _ at hd
  rw [hOne, fderiv_const_apply] at hd
  have hv := congrArg (fun T : E4 →L[ℝ] Matrix2 => T w) hd
  change 0 = (k x : Matrix2) * (L w)ᴴ + L w * (k x : Matrix2)ᴴ at hv
  have he : (k x : Matrix2) * (L w)ᴴ = -(L w * (k x : Matrix2)ᴴ) :=
    eq_neg_of_add_eq_zero_left hv.symm
  calc
    (L w)ᴴ = (k x : Matrix2)ᴴ * ((k x : Matrix2) * (L w)ᴴ) := by
      rw [← mul_assoc, adjoint_mul_self, one_mul]
    _ = _ := by rw [he, mul_neg, mul_assoc]

theorem the_actual_c1_unitary_gauge_has_its_same_adjoint_tangent_rows :
    ExpectedActualC1UnitaryGaugeHasItsSameAdjointTangentRows := by
  intro W k D U hW hU hD i x hx
  have hdiff := (hU.differentiableOn (by simp) x hx).differentiableAt (hW.mem_nhds hx)
  rw [← hD i x hx]
  unfold derivativeRow
  have hL := hdiff.hasFDerivAt
  have hstar := adjoint_logarithmic_derivative hL
    (S4StereographicMetric.basis i)
  refine ⟨(mem_su2 _).mpr ⟨?_, trace_logarithmic_derivative hL _⟩, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hstar]
    change (k x : Matrix2) * -((k x : Matrix2)ᴴ * _ * (k x : Matrix2)ᴴ) = _
    rw [mul_neg, ← mul_assoc (k x : Matrix2), ← mul_assoc (k x : Matrix2),
      mul_adjoint_self, one_mul]
  · simpa only [neg_mul] using hstar

theorem the_actual_gauge_value_stays_in_its_same_native_adjoint :
    ExpectedActualGaugeValueStaysInItsSameNativeAdjoint := by
  intro W k A D U Aₘ hD i x hx
  obtain ⟨_, _, _, _, hConj⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  have hAd := hConj (k x) (A i x)
  rw [inverse_eq_adjoint] at hAd
  rw [nativeWeakGaugeValue, sub_mul]
  change ((k x : Matrix2) * matrixRead (A i x)) * (k x : Matrix2)ᴴ -
    D i x * (k x : Matrix2)ᴴ ∈ su2
  rw [← hAd]
  exact su2.toSubmodule.sub_mem (read_mem_su2 _) (hD i x hx)

open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (WeakDirectionalRow)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)

private theorem map_weak_first {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {W : Set E4} {f : E4 → E} {g : Fin 4 → E4 → E}
    (L : E →L[ℝ] F) (h : WeakFirstJet W f g) :
    WeakFirstJet W (L ∘ f) (fun i => L ∘ g i) := by
  refine ⟨L.comp_memLp' h.1, fun i => ⟨L.comp_memLp' (h.2 i).1, ?_⟩⟩
  intro φ hφ hcompact hsupp
  obtain ⟨hleft, hright, heq⟩ := (h.2 i).2 φ hφ hcompact hsupp
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, map_smul] using L.integrable_comp hleft
  · simpa only [Function.comp_apply, map_smul] using L.integrable_comp hright
  · simp only [Function.comp_apply, ← map_smul, L.integral_comp_comm hleft,
      L.integral_comp_comm hright, heq, map_neg]

theorem the_actual_weak_adjoint_matrix_jet_has_its_same_ranged_derivative :
    ExpectedActualWeakAdjointMatrixJetHasItsSameRangedDerivative := by
  intro C W f g μ hW hjet hmem
  let L : Matrix2 →L[ℝ] Matrix2 := C.read.comp C.lift - ContinuousLinearMap.id ℝ Matrix2
  have hμW : ∀ᵐ x ∂μ, x ∈ W := ae_restrict_mem hW.measurableSet
  have hzero : (L ∘ f) =ᵐ[μ] 0 := by
    filter_upwards [hμW] with x hx
    change C.read (C.lift (f x)) - f x = 0
    rw [C.read_lift_on_su2 _ (hmem x hx), sub_self]
  have hmap := map_weak_first L hjet
  have hg (i : Fin 4) : ∀ᵐ x ∂μ, (L ∘ g i) x = 0 := by
    have hi := (hmap.2 i).1.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 6)
    have hz := hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ)
      (hi.locallyIntegrableOn W) (fun φ hφ hcs hs => ?_)
    · filter_upwards [hμW, hz] using fun _ hx h => h hx
    · rw [((hmap.2 i).2 φ hφ hcs hs).2.2]
      have hAE : (fun x => direction φ i x • (L ∘ f) x) =ᵐ[μ] 0 := by
        filter_upwards [hzero] with x hx
        change L (f x) = 0 at hx
        change direction φ i x • L (f x) = 0
        rw [hx, smul_zero]
      simpa using congrArg Neg.neg (integral_congr_ae hAE)
  filter_upwards [ae_all_iff.mpr hg] with x hx i
  have he : C.read (C.lift (g i x)) = g i x := sub_eq_zero.mp (hx i)
  exact ⟨he ▸ C.read_mem (C.lift (g i x)), he⟩

theorem the_actual_weak_matrix_first_jet_lifts_to_its_same_adjoint_first_jet :
    ExpectedActualWeakMatrixFirstJetLiftsToItsSameAdjointFirstJet := by
  intro C W f g μ hW hj hm
  refine ⟨fun x hx => (C.read_exact _).symm.trans (C.read_lift_on_su2 _ (hm x hx)), ?_,
    map_weak_first C.lift hj⟩
  intro i
  filter_upwards [the_actual_weak_adjoint_matrix_jet_has_its_same_ranged_derivative
    C W f g hW hj hm] with x hx
  exact (C.read_exact _).symm.trans (hx i).2

theorem the_actual_native_color_curvature_carries_its_same_real_forcing_row :
    ExpectedActualNativeColorCurvatureCarriesItsSameRealForcingRow := by
  intro W U A a J j d ζ μ F f hcurv hforcing
  filter_upwards [hcurv, hforcing] with x hx hf
  change (∑ i, ∑ l, d i l x • f x i l) = actualAd (U x) (ζ x)
  change (∑ i, ∑ l, d i l x • F x i l) = ζ x at hf
  rw [← hf]
  simp only [map_sum, map_smul, hx]

theorem the_actual_weak_native_matrix_gauge_supplies_its_same_physical_adjoint_curvature :
    ExpectedActualWeakNativeMatrixGaugeSuppliesItsSamePhysicalAdjointCurvature := by
  intro W k A J D H M μ U Aₘ Jₘ B Q hW hC1 hD hsym hjet
  obtain ⟨C⟩ := the_actual_native_adjoint_matrix_read_has_its_same_linear_lift
  have ht := the_actual_c1_unitary_gauge_has_its_same_adjoint_tangent_rows W k D hW hC1 hD
  have hB : ∀ i x, x ∈ W → B i x ∈ su2 :=
    the_actual_gauge_value_stays_in_its_same_native_adjoint W k A D
      (fun i x hx => (ht i x hx).1)
  let a := fun i => C.lift ∘ B i
  let j := fun l i => C.lift ∘ Q l i
  have hLift (i : Fin 4) :=
    the_actual_weak_matrix_first_jet_lifts_to_its_same_adjoint_first_jet C W (B i)
      (fun l => Q l i) hW (hjet i) (hB i)
  have hValue (i : Fin 4) (x : E4) (hx : x ∈ W) : matrixRead (a i x) = B i x :=
    (hLift i).1 x hx
  have hJet (l i : Fin 4) : (fun x => matrixRead (j l i x)) =ᵐ[μ] Q l i :=
    (hLift i).2.1 l
  have hRows : ∀ᵐ x ∂μ, actualGaugeRows (k x) (fun i => A i x) (fun l i => J l i x)
      (fun i => D i x) (fun l i => H l i x) (fun i => a i x) (fun l i => j l i x) := by
    have hMany : ∀ᵐ x ∂μ, ∀ l i, matrixRead (j l i x) = Q l i x :=
      ae_all_iff.mpr fun l => ae_all_iff.mpr (hJet l)
    filter_upwards [ae_restrict_mem hW.measurableSet, hsym, hMany] with x hx hs hj
    refine ⟨hs, ?_, ?_⟩
    · intro i
      rw [hValue i x hx, transformedValue, inverse_eq_adjoint]
      exact sub_mul _ _ _
    · intro l i
      rw [hj l i, transformedDerivative, inverse_eq_adjoint]
      have hstar := (ht l x hx).2
      change (D l x)ᴴ = -(k x : Matrix2)ᴴ * D l x * (k x : Matrix2)ᴴ at hstar
      change (D l x * matrixRead (A i x) + (k x : Matrix2) * matrixRead (J l i x) -
        H l i x) * (k x : Matrix2)ᴴ +
        ((k x : Matrix2) * matrixRead (A i x) - D i x) * (D l x)ᴴ = _
      rw [hstar]
      noncomm_ring
  have hCov := hRows.mono fun x hx =>
    the_same_actual_gauge_jet_has_its_conjugate_curvature (k x) (fun i => A i x)
      (fun l i => J l i x) (fun i => D i x) (fun l i => H l i x)
      (fun i => a i x) (fun l i => j l i x) hx
  have hPhysical := the_same_weak_gauge_curvature_preserves_its_physical_norms μ k
    (fun x i => A i x) (fun x i => a i x) (fun x l i => J l i x) (fun x l i => j l i x)
    (fun x i => D i x) (fun x l i => H l i x) M hRows
  refine ⟨C, a, j, fun _ => rfl, fun _ _ => rfl, hValue, hJet, fun i => (hLift i).2.2,
    hRows, hCov, hPhysical.2.1, hPhysical.2.2.1, ?_⟩
  intro d ζ hf
  exact the_actual_native_color_curvature_carries_its_same_real_forcing_row W k A a J j d ζ hCov hf

end KnotHolonomy.ProofExecution20261113.OriginalNativeMatrixConnectionsReadTheirActualAdjointRows

