import KnotHolonomy.ProofExecution20261113.OriginalDeckPullbackKeepsItsActualNativeWeakCurvature
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeKeepsItsActualOrthogonalJets

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalOrthogonalPullbackKeepsItsActualWeakJets (rotationEntry)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)

def actualOrthogonalAffine (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (x : E4) : E4 :=
  t + R x

def actualRotateMatrix (τ : SU2) (A : Matrix2) : Matrix2 :=
  (τ : Matrix2) * A * (τ⁻¹ : SU2)

def rotatedMatrixValue (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2) (f : E4 → Matrix2) (x : E4) : Matrix2 :=
  actualRotateMatrix τ (f (actualOrthogonalAffine t R x))

def rotatedMatrixFirst (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (P : Fin 4 → E4 → Matrix2) (i : Fin 4) (x : E4) : Matrix2 :=
  ∑ j : Fin 4, rotationEntry R j i • rotatedMatrixValue t R τ (P j) x

def rotatedMatrixSecond (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (Q : Fin 4 → Fin 4 → E4 → Matrix2) (i j : Fin 4) (x : E4) : Matrix2 :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    (rotationEntry R a i * rotationEntry R b j) • rotatedMatrixValue t R τ (Q a b) x

def rotatedNativeForm (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (A : Fin 4 → E4 → V) (i : Fin 4) (x : E4) : V :=
  ∑ j : Fin 4, rotationEntry R j i • actualAd τ (A j (actualOrthogonalAffine t R x))

def rotatedNativeOrderedJet (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (J : Fin 4 → Fin 4 → E4 → V) (i j : Fin 4) (x : E4) : V :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    (rotationEntry R a i * rotationEntry R b j) • actualAd τ (J a b (actualOrthogonalAffine t R x))

def ExpectedActualOrthogonalAffineKeepsItsOwnRestrictedVolume : Prop :=
  ∀ (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (W : Set E4), MeasurableSet W →
    let D := actualOrthogonalAffine t R
    let U := D ⁻¹' W
    let μU : Measure E4 := volume.restrict U
    let μW : Measure E4 := volume.restrict W
    MeasurableEmbedding D ∧ MeasurePreserving D volume volume ∧ MeasurePreserving D μU μW ∧
    (∀ f : E4 → Matrix2, Integrable (fun x => ‖f x‖) μW → (∫ x, f (D x) ∂μU) = ∫ x, f x ∂μW) ∧
    ∀ (q : ℝ≥0∞) (f : E4 → Matrix2), eLpNorm (f ∘ D) q μU = eLpNorm f q μW

def ExpectedActualOrthogonalGaugeReadKeepsTheSameFirstWeakRows : Prop :=
  ∀ (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2) (W : Set E4)
    (f : E4 → Matrix2) (P : Fin 4 → E4 → Matrix2),
    let U := actualOrthogonalAffine t R ⁻¹' W
    IsOpen W →
    MemLp f 6 ((volume : Measure E4).restrict W) →
    (∀ i, MemLp (P i) 6 ((volume : Measure E4).restrict W) ∧ overlapWeakDerivative W f (P i) i) →
    IsOpen U ∧ MemLp (rotatedMatrixValue t R τ f) 6 ((volume : Measure E4).restrict U) ∧
    ∀ i, MemLp (rotatedMatrixFirst t R τ P i) 6 ((volume : Measure E4).restrict U) ∧
      overlapWeakDerivative U (rotatedMatrixValue t R τ f) (rotatedMatrixFirst t R τ P i) i

def ExpectedActualOrthogonalGaugeJetsKeepTheirWholeUniformBound : Prop :=
  ∀ (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (t : E4) (W : Set E4) (f : E4 → Matrix2) (P : Fin 4 → E4 → Matrix2)
      (Q : Fin 4 → Fin 4 → E4 → Matrix2) (M : ℝ),
      let U := actualOrthogonalAffine t R ⁻¹' W
      let ν : Measure E4 := volume.restrict W
      let ν' : Measure E4 := volume.restrict U
      IsOpen W → 0 ≤ M → MatrixOverlapJet W f P Q →
      (eLpNorm f 6 ν).toReal ≤ M → (∀ i, (eLpNorm (P i) 6 ν).toReal ≤ M) →
      (∀ i j, (eLpNorm (Q i j) 6 ν).toReal ≤ M) →
      IsOpen U ∧ MatrixOverlapJet U (rotatedMatrixValue t R τ f)
        (rotatedMatrixFirst t R τ P) (rotatedMatrixSecond t R τ Q) ∧
      (eLpNorm (rotatedMatrixValue t R τ f) 6 ν').toReal ≤ C * M ∧
      (∀ i, (eLpNorm (rotatedMatrixFirst t R τ P i) 6 ν').toReal ≤ C * M) ∧
      (∀ i j, (eLpNorm (rotatedMatrixSecond t R τ Q i j) 6 ν').toReal ≤ C * M) ∧
      (∀ x ∈ U, f (actualOrthogonalAffine t R x) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
        rotatedMatrixValue t R τ f x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)

def ExpectedActualRotatedRelativeRowsKeepTheirTwoOrderedPhysicalFormulas : Prop :=
  ∀ (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2) (h : E4 → Matrix2)
    (A B : Fin 4 → E4 → V) (J K : Fin 4 → Fin 4 → E4 → V),
    let h' := rotatedMatrixValue t R τ h
    let A' := rotatedNativeForm t R τ A
    let B' := rotatedNativeForm t R τ B
    let J' := rotatedNativeOrderedJet t R τ J
    let K' := rotatedNativeOrderedJet t R τ K
    (∀ i x, overlapRelativeRow h' A' B' i x =
      rotatedMatrixFirst t R τ (overlapRelativeRow h A B) i x) ∧
    ∀ i j x, overlapRelativeSecondRow h' A' B' J' K' i j x =
      rotatedMatrixSecond t R τ (overlapRelativeSecondRow h A B J K) i j x

open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead
  the_original_adjoint_rows_read_the_same_unitary_matrix)
open private basis_rotation from
  KnotHolonomy.ProofExecution20261113.OriginalOrthogonalPullbackKeepsItsActualWeakJets
open private centeredHomeomorph centered_measurePreserving from
  KnotHolonomy.ProofExecution20261113.OriginalDeckPullbackKeepsItsActualNativeWeakCurvature
open private inverse_test_support weak_matrix_const_smul scaled_matrix_read from
  KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
open private matrix_inverse_left from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

local instance : ContinuousENorm Matrix2 := SeminormedAddGroup.toContinuousENorm

private def orthogonalAffineHomeomorph (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) : E4 ≃ₜ E4 where
  toFun := actualOrthogonalAffine t R
  invFun y := R.symm (y - t)
  left_inv x := by
    simp [actualOrthogonalAffine, add_comm t (R x)]
  right_inv y := by
    simp [actualOrthogonalAffine, add_comm t (y - t)]
  continuous_toFun := continuous_const.add R.continuous
  continuous_invFun := R.symm.continuous.comp (continuous_id.sub continuous_const)

theorem the_actual_orthogonal_affine_keeps_its_own_restricted_volume :
    ExpectedActualOrthogonalAffineKeepsItsOwnRestrictedVolume := by
  intro t R W _hW D U μU μW
  have hEmbed : MeasurableEmbedding D := (orthogonalAffineHomeomorph t R).measurableEmbedding
  have hRotation : MeasurePreserving (R : E4 → E4) volume volume := by
    rw [show (R : E4 → E4) = centeredHomeomorph R 0 by
      funext x
      change R x = (0 : E4) + R (x - 0)
      simp]
    exact centered_measurePreserving R 0
  have hFull : MeasurePreserving D volume volume :=
    (MeasureTheory.measurePreserving_add_left volume t).comp hRotation
  have hRestr : MeasurePreserving D μU μW := hFull.restrict_preimage_emb hEmbed W
  refine ⟨hEmbed, hFull, hRestr, fun f _ => hRestr.integral_comp hEmbed f, ?_⟩
  intro q f
  have hMap := hEmbed.eLpNorm_map_measure (g := f) (p := q) (μ := μU)
  rw [hRestr.map_eq] at hMap
  exact hMap.symm

private theorem inverse_test_direction (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4)
    {φ : E4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 4) (x : E4) :
    let e := orthogonalAffineHomeomorph t R
    direction φ i x = ∑ j : Fin 4, rotationEntry R j i • direction (φ ∘ e.symm) j (e x) := by
  intro e
  let L : E4 →L[ℝ] E4 := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hInverse : HasFDerivAt (e.symm : E4 → E4) L (e x) := by
    change HasFDerivAt (fun y : E4 => L (y - t)) L (e x)
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
      L.hasFDerivAt.comp (e x) ((hasFDerivAt_id (𝕜 := ℝ) (e x)).sub_const t)
  have hTest : HasFDerivAt φ (fderiv ℝ φ x) (e.symm (e x)) := by
    rw [e.symm_apply_apply]
    exact (hφ.differentiable (by simp) x).hasFDerivAt
  unfold direction
  rw [(hTest.comp (e x) hInverse).fderiv]
  simp_rw [← ((fderiv ℝ φ x).comp L).map_smul]
  rw [← map_sum, basis_rotation R i]
  change _ = fderiv ℝ φ x (R.symm (R (S4StereographicMetric.basis i)))
  rw [R.symm_apply_apply]

private def matrixConjugation (τ : SU2) : Matrix2 →L[ℝ] Matrix2 :=
  (show Matrix2 →ₗ[ℝ] Matrix2 from
    { toFun := actualRotateMatrix τ
      map_add' := fun A B => by simp only [actualRotateMatrix, mul_add, add_mul]
      map_smul' := fun s A => by simp only [actualRotateMatrix, Matrix.mul_smul, Matrix.smul_mul,
        RingHom.id_apply] }).toContinuousLinearMap

private theorem tested_integrable {ν : Measure E4} {f : E4 → Matrix2} {ψ : E4 → ℝ}
    (hf : MemLp f 6 ν) (hψ : Continuous ψ)
    (h : Integrable (fun x => ‖ψ x • f x‖) ν) :
    Integrable (fun x => ψ x • f x) ν :=
  (integrable_norm_iff (hψ.aestronglyMeasurable.smul hf.aestronglyMeasurable)).mp h

private theorem transformed_weak_rows (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4)
    (τ : SU2) {W : Set E4} (hW : IsOpen W) {f : E4 → Matrix2}
    {P : Fin 4 → E4 → Matrix2} (hf : MemLp f 6 (volume.restrict W))
    (hP : ∀ i, MemLp (P i) 6 (volume.restrict W) ∧ overlapWeakDerivative W f (P i) i)
    (i : Fin 4) :
    overlapWeakDerivative (actualOrthogonalAffine t R ⁻¹' W)
      (rotatedMatrixValue t R τ f) (rotatedMatrixFirst t R τ P i) i := by
  intro φ hφ hφcs hφsupp
  let e := orthogonalAffineHomeomorph t R
  let ψ : E4 → ℝ := φ ∘ e.symm
  let ν : Measure E4 := volume.restrict W
  let ν' : Measure E4 := volume.restrict (actualOrthogonalAffine t R ⁻¹' W)
  let L := matrixConjugation τ
  let c : Fin 4 → ℝ := fun j => rotationEntry R j i
  obtain ⟨hEmbed, _, hMeasure, _⟩ :=
    the_actual_orthogonal_affine_keeps_its_own_restricted_volume t R W hW.measurableSet
  have hψ : ContDiff ℝ ∞ ψ := by
    change ContDiff ℝ ∞ (φ ∘ fun y => R.symm (y - t))
    exact hφ.comp (R.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const))
  have hψcs : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    rw [inverse_test_support e φ]
    exact hφcs.image e.continuous
  have hψsupp : tsupport ψ ⊆ W := by
    rw [inverse_test_support e φ]
    rintro y ⟨x, hx, rfl⟩
    exact hφsupp hx
  let left : Fin 4 → E4 → Matrix2 := fun j y => ψ y • P j y
  let right : Fin 4 → E4 → Matrix2 := fun j y => direction ψ j y • f y
  have hWeak (j : Fin 4) :
      Integrable (left j) ν ∧ Integrable (right j) ν ∧
      (∫ y, left j y ∂ν) = -(∫ y, right j y ∂ν) := by
    obtain ⟨hl, hr, heq⟩ := (hP j).2 ψ hψ hψcs hψsupp
    exact ⟨tested_integrable (hP j).1 hψ.continuous hl,
      tested_integrable hf ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) hr, heq⟩
  have hPull {g : E4 → Matrix2} (hg : Integrable g ν) :
      Integrable (fun x => L (g (e x))) ν' :=
    L.integrable_comp (hMeasure.integrable_comp_of_integrable hg)
  have hInt {g : E4 → Matrix2} (hg : Integrable g ν) :
      (∫ x, L (g (e x)) ∂ν') = L (∫ y, g y ∂ν) := by
    have hg' : Integrable (fun x => g (e x)) ν' :=
      hMeasure.integrable_comp_of_integrable hg
    calc
      _ = L (∫ x, g (e x) ∂ν') := L.integral_comp_comm hg'
      _ = _ := congrArg L (hMeasure.integral_comp hEmbed g)
  have hLeft (x : E4) :
      φ x • rotatedMatrixFirst t R τ P i x = ∑ j : Fin 4, c j • L (left j (e x)) := by
    change φ x • (∑ j : Fin 4, c j • L (P j (e x))) = _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hEval : ψ (e x) = φ x := congrArg φ (e.symm_apply_apply x)
    simp only [left, hEval, map_smul, smul_comm (φ x)]
  have hRight (x : E4) :
      direction φ i x • rotatedMatrixValue t R τ f x = ∑ j : Fin 4, c j • L (right j (e x)) := by
    change direction φ i x • L (f (e x)) = _
    rw [inverse_test_direction t R hφ i x, Finset.sum_smul]
    simp only [right, map_smul, smul_assoc, c, ψ, e]
  have hLeftInt (j : Fin 4) : Integrable (fun x => c j • L (left j (e x))) ν' :=
    (hPull (hWeak j).1).smul (c j)
  have hRightInt (j : Fin 4) : Integrable (fun x => c j • L (right j (e x))) ν' :=
    (hPull (hWeak j).2.1).smul (c j)
  simp only [hLeft, hRight]
  refine ⟨(integrable_finsetSum _ fun j _ => hLeftInt j).norm,
    (integrable_finsetSum _ fun j _ => hRightInt j).norm, ?_⟩
  rw [integral_finsetSum _ (fun j _ => hLeftInt j), integral_finsetSum _ (fun j _ => hRightInt j),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_smul, integral_smul, hInt (hWeak j).1, hInt (hWeak j).2.1, (hWeak j).2.2,
      map_neg, smul_neg]

private theorem transformed_value_memLp (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    {W : Set E4} (hW : MeasurableSet W) {f : E4 → Matrix2}
    (hf : MemLp f 6 (volume.restrict W)) :
    MemLp (rotatedMatrixValue t R τ f) 6 (volume.restrict (actualOrthogonalAffine t R ⁻¹' W)) :=
  (matrixConjugation τ).comp_memLp'
    (hf.comp_measurePreserving
      (the_actual_orthogonal_affine_keeps_its_own_restricted_volume t R W hW).2.2.1)

private theorem weighted_memLp {ν : Measure E4} {f : Fin 4 → E4 → Matrix2}
    (c : Fin 4 → ℝ) (hf : ∀ i, MemLp (f i) 6 ν) :
    MemLp (fun x => ∑ i : Fin 4, c i • f i x) 6 ν :=
  memLp_finsetSum Finset.univ fun i _ => (hf i).const_smul (c i)

theorem the_actual_orthogonal_gauge_read_keeps_the_same_first_weak_rows :
    ExpectedActualOrthogonalGaugeReadKeepsTheSameFirstWeakRows := by
  intro t R τ W f P U hW hf hP
  refine ⟨hW.preimage (orthogonalAffineHomeomorph t R).continuous,
    transformed_value_memLp t R τ hW.measurableSet hf, fun i => ⟨?_, ?_⟩⟩
  · exact weighted_memLp (fun j => rotationEntry R j i)
      (fun j => transformed_value_memLp t R τ hW.measurableSet (hP j).1)
  · exact transformed_weak_rows t R τ hW hf hP i

private theorem weighted_weak {W : Set E4} {f g : Fin 4 → E4 → Matrix2} {i : Fin 4}
    (c : Fin 4 → ℝ)
    (hf : ∀ j, MemLp (f j) 6 (volume.restrict W))
    (hg : ∀ j, MemLp (g j) 6 (volume.restrict W))
    (hWeak : ∀ j, overlapWeakDerivative W (f j) (g j) i) :
    overlapWeakDerivative W (fun x => ∑ j : Fin 4, c j • f j x)
      (fun x => ∑ j : Fin 4, c j • g j x) i := by
  intro φ hφ hφcs hφsupp
  let ν : Measure E4 := volume.restrict W
  let l : Fin 4 → E4 → Matrix2 := fun j x => φ x • (c j • g j x)
  let r : Fin 4 → E4 → Matrix2 := fun j x => direction φ i x • (c j • f j x)
  have hParts (j : Fin 4) :
      Integrable (l j) ν ∧ Integrable (r j) ν ∧
      (∫ x, l j x ∂ν) = -(∫ x, r j x ∂ν) := by
    obtain ⟨hl, hr, heq⟩ := weak_matrix_const_smul (c j) (hWeak j) φ hφ hφcs hφsupp
    exact ⟨tested_integrable ((hg j).const_smul (c j)) hφ.continuous hl,
      tested_integrable ((hf j).const_smul (c j))
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) hr, heq⟩
  simp only [Finset.smul_sum]
  change Integrable (fun x => ‖∑ j : Fin 4, l j x‖) ν ∧
    Integrable (fun x => ‖∑ j : Fin 4, r j x‖) ν ∧
    (∫ x, ∑ j : Fin 4, l j x ∂ν) = -(∫ x, ∑ j : Fin 4, r j x ∂ν)
  refine ⟨(integrable_finsetSum _ fun j _ => (hParts j).1).norm,
    (integrable_finsetSum _ fun j _ => (hParts j).2.1).norm, ?_⟩
  rw [integral_finsetSum _ (fun j _ => (hParts j).1),
    integral_finsetSum _ (fun j _ => (hParts j).2.1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (hParts j).2.2

private theorem second_is_weighted_first (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (Q : Fin 4 → Fin 4 → E4 → Matrix2) (i j : Fin 4) :
    rotatedMatrixSecond t R τ Q i j =
      fun x => ∑ b : Fin 4, rotationEntry R b j •
        rotatedMatrixFirst t R τ (fun a => Q a b) i x := by
  funext x
  unfold rotatedMatrixSecond rotatedMatrixFirst
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (rotationEntry R _ j)]

private theorem rotation_coefficient_bound (R : E4 ≃ₗᵢ[ℝ] E4) (j i : Fin 4) :
    |rotationEntry R j i| ≤ 1 := by
  have hBasis (k : Fin 4) : ‖S4StereographicMetric.basis k‖ = 1 := by
    simp [S4StereographicMetric.basis, PiLp.norm_single]
  simpa only [rotationEntry, R.norm_map, hBasis, one_mul] using
    abs_real_inner_le_norm (S4StereographicMetric.basis j) (R (S4StereographicMetric.basis i))

private theorem transformed_value_bound (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    {W : Set E4} (hW : MeasurableSet W) {f : E4 → Matrix2}
    (hf : MemLp f 6 (volume.restrict W)) :
    lpNorm (rotatedMatrixValue t R τ f) 6 (volume.restrict (actualOrthogonalAffine t R ⁻¹' W)) ≤
      (matrixConjugation τ).opNorm * lpNorm f 6 (volume.restrict W) := by
  let T := actualOrthogonalAffine t R
  let L := matrixConjugation τ
  let ν : Measure E4 := volume.restrict W
  let ν' : Measure E4 := volume.restrict (T ⁻¹' W)
  obtain ⟨_, _, hMeasure, _, hNorm⟩ :=
    the_actual_orthogonal_affine_keeps_its_own_restricted_volume t R W hW
  have hPull : MemLp (f ∘ T) 6 ν' := hf.comp_measurePreserving hMeasure
  have hEst := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (transformed_value_memLp t R τ hW hf).aestronglyMeasurable
    (g := f ∘ T) (ae_of_all ν' fun x => L.le_opNorm (f (T x))) 6
  have hFinite : ENNReal.ofReal L.opNorm * eLpNorm (f ∘ T) 6 ν' ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPull.eLpNorm_ne_top
  have hReal := ENNReal.toReal_mono hFinite hEst
  have hRealOp : (ENNReal.ofReal L.opNorm).toReal = L.opNorm :=
    ENNReal.toReal_ofReal (show 0 ≤ L.opNorm from L.opNorm_nonneg)
  have hPullNorm : eLpNorm (f ∘ T) 6 ν' = eLpNorm f 6 ν := hNorm 6 f
  rw [ENNReal.toReal_mul, hRealOp, hPullNorm] at hReal
  exact hReal

private theorem weighted_norm_bound {ν : Measure E4} {f : Fin 4 → E4 → Matrix2}
    (c : Fin 4 → ℝ) (hc : ∀ j, |c j| ≤ 1)
    (hf : ∀ j, MemLp (f j) 6 ν) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ j, lpNorm (f j) 6 ν ≤ M) :
    lpNorm (fun x => ∑ j : Fin 4, c j • f j x) 6 ν ≤ 4 * M := by
  calc
    _ = lpNorm (∑ j : Fin 4, c j • f j) 6 ν := by
      congr 1
    _ ≤ ∑ j : Fin 4, lpNorm (c j • f j) 6 ν :=
      lpNorm_sum_le (fun j _ => (hf j).const_smul (c j)) (by norm_num)
    _ ≤ ∑ _j : Fin 4, M := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [lpNorm_const_smul]
      change |c j| * lpNorm (f j) 6 ν ≤ M
      calc
        _ ≤ |c j| * M := mul_le_mul_of_nonneg_left (hBound j) (abs_nonneg _)
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right (hc j) hM
        _ = M := one_mul M
    _ = _ := by simp

theorem the_actual_orthogonal_gauge_jets_keep_their_whole_uniform_bound :
    ExpectedActualOrthogonalGaugeJetsKeepTheirWholeUniformBound := by
  intro R τ
  let N : ℝ := (matrixConjugation τ).opNorm
  have hN : 0 ≤ N := (matrixConjugation τ).opNorm_nonneg
  refine ⟨16 * N, by positivity, ?_⟩
  intro t W f P Q M U ν ν' hW hM hJet hfBound hPBound hQBound
  obtain ⟨hf, hP, hQ⟩ := hJet
  obtain ⟨hU, hf', hP'⟩ :=
    the_actual_orthogonal_gauge_read_keeps_the_same_first_weak_rows t R τ W f P hW hf hP
  have hQFirst (b : Fin 4) := (the_actual_orthogonal_gauge_read_keeps_the_same_first_weak_rows
    t R τ W (P b) (fun a => Q a b) hW (hP b).1 (fun a => hQ a b)).2
  have hQ' (i j : Fin 4) : MemLp (rotatedMatrixSecond t R τ Q i j) 6 ν' ∧
      overlapWeakDerivative U (rotatedMatrixFirst t R τ P j) (rotatedMatrixSecond t R τ Q i j) i := by
    rw [second_is_weighted_first]
    exact ⟨weighted_memLp (fun b => rotationEntry R b j) (fun b => (hQFirst b).2 i |>.1),
      weighted_weak (fun b => rotationEntry R b j) (fun b => (hQFirst b).1)
        (fun b => (hQFirst b).2 i |>.1) (fun b => (hQFirst b).2 i |>.2)⟩
  have hValue {g : E4 → Matrix2} (hg : MemLp g 6 ν) (hBound : lpNorm g 6 ν ≤ M) :
      lpNorm (rotatedMatrixValue t R τ g) 6 ν' ≤ N * M :=
    (transformed_value_bound t R τ hW.measurableSet hg).trans
      (mul_le_mul_of_nonneg_left hBound hN)
  have hFirst {F : Fin 4 → E4 → Matrix2} (hF : ∀ a, MemLp (F a) 6 ν)
      (hBound : ∀ a, lpNorm (F a) 6 ν ≤ M) (i : Fin 4) :
      lpNorm (rotatedMatrixFirst t R τ F i) 6 ν' ≤ 4 * (N * M) :=
    weighted_norm_bound (fun a => rotationEntry R a i) (fun a => rotation_coefficient_bound R a i)
      (fun a => transformed_value_memLp t R τ hW.measurableSet (hF a))
      (mul_nonneg hN hM) (fun a => hValue (hF a) (hBound a))
  refine ⟨hU, ⟨hf', hP', hQ'⟩, ?_, ?_, ?_, ?_⟩
  · exact (hValue hf hfBound).trans (by nlinarith [mul_nonneg hN hM])
  · intro i
    exact (hFirst (fun a => (hP a).1) hPBound i).trans (by nlinarith [mul_nonneg hN hM])
  · intro i j
    rw [second_is_weighted_first]
    have hEst := weighted_norm_bound (ν := ν') (fun b => rotationEntry R b j)
      (fun b => rotation_coefficient_bound R b j) (fun b => (hQFirst b).2 i |>.1)
      (by positivity : 0 ≤ 4 * (N * M))
      (fun b => hFirst (fun a => (hQ a b).1) (fun a => hQBound a b) i)
    exact hEst.trans_eq (by ring)
  · intro x _ hx
    let g : SU2 := ⟨f (actualOrthogonalAffine t R x), hx⟩
    change ((τ * g * τ⁻¹ : SU2) : Matrix2) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
    exact (τ * g * τ⁻¹ : SU2).property

private theorem conjugation_mul (τ : SU2) (A B : Matrix2) :
    matrixConjugation τ (A * B) = matrixConjugation τ A * matrixConjugation τ B := by
  change (τ : Matrix2) * (A * B) * (τ⁻¹ : SU2) =
    ((τ : Matrix2) * A * (τ⁻¹ : SU2)) * ((τ : Matrix2) * B * (τ⁻¹ : SU2))
  simp only [mul_assoc, ← mul_assoc (↑(τ⁻¹ : SU2) : Matrix2) (τ : Matrix2),
    matrix_inverse_left, one_mul]

private def physicalMatrixRead : V →ₗ[ℝ] Matrix2 where
  toFun := matrixRead
  map_add' := the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
  map_smul' := scaled_matrix_read

private theorem physicalMatrixRead_ad (τ : SU2) (v : V) :
    physicalMatrixRead (actualAd τ v) = actualRotateMatrix τ (matrixRead v) :=
  the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2 τ v

private theorem read_rotated_native_form (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (A : Fin 4 → E4 → V) (i : Fin 4) (x : E4) :
    matrixRead (rotatedNativeForm t R τ A i x) =
      rotatedMatrixFirst t R τ (fun j y => matrixRead (A j y)) i x := by
  change physicalMatrixRead (∑ j : Fin 4, rotationEntry R j i •
    actualAd τ (A j (actualOrthogonalAffine t R x))) = _
  simp only [map_sum, map_smul, physicalMatrixRead_ad, rotatedMatrixFirst, rotatedMatrixValue]

private theorem read_rotated_native_jet (t : E4) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (J : Fin 4 → Fin 4 → E4 → V) (i j : Fin 4) (x : E4) :
    matrixRead (rotatedNativeOrderedJet t R τ J i j x) =
      rotatedMatrixSecond t R τ (fun a b y => matrixRead (J a b y)) i j x := by
  change physicalMatrixRead (∑ a : Fin 4, ∑ b : Fin 4,
    (rotationEntry R a i * rotationEntry R b j) •
      actualAd τ (J a b (actualOrthogonalAffine t R x))) = _
  simp only [map_sum, map_smul, physicalMatrixRead_ad, rotatedMatrixSecond, rotatedMatrixValue]

private theorem ordered_mul (c d : Fin 4 → ℝ) (X Y : Fin 4 → Matrix2) :
    (∑ a : Fin 4, c a • X a) * (∑ b : Fin 4, d b • Y b) =
      ∑ a : Fin 4, ∑ b : Fin 4, (c a * d b) • (X a * Y b) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem ordered_mul_reverse (c d : Fin 4 → ℝ) (X Y : Fin 4 → Matrix2) :
    (∑ b : Fin 4, d b • Y b) * (∑ a : Fin 4, c a • X a) =
      ∑ a : Fin 4, ∑ b : Fin 4, (c a * d b) • (Y b * X a) := by
  calc
    _ = ∑ b : Fin 4, ∑ a : Fin 4, (d b * c a) • (Y b * X a) := ordered_mul d c Y X
    _ = ∑ a : Fin 4, ∑ b : Fin 4, (d b * c a) • (Y b * X a) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [mul_comm (d b) (c a)]

theorem the_actual_rotated_relative_rows_keep_their_two_ordered_physical_formulas :
    ExpectedActualRotatedRelativeRowsKeepTheirTwoOrderedPhysicalFormulas := by
  intro t R τ h A B J K h' A' B' J' K'
  let L := matrixConjugation τ
  have hMul (M N : Matrix2) : L (M * N) = L M * L N := conjugation_mul τ M N
  have hFirst (i : Fin 4) (x : E4) :
      overlapRelativeRow h' A' B' i x =
        rotatedMatrixFirst t R τ (overlapRelativeRow h A B) i x := by
    let y := actualOrthogonalAffine t R x
    let c : Fin 4 → ℝ := fun a => rotationEntry R a i
    unfold overlapRelativeRow
    rw [read_rotated_native_form t R τ B, read_rotated_native_form t R τ A]
    change L (h y) * (∑ a : Fin 4, c a • L (matrixRead (B a y))) -
      (∑ a : Fin 4, c a • L (matrixRead (A a y))) * L (h y) =
      ∑ a : Fin 4, c a • L (h y * matrixRead (B a y) - matrixRead (A a y) * h y)
    simp only [map_sub, hMul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub, Finset.sum_sub_distrib]
  refine ⟨hFirst, ?_⟩
  intro i j x
  let y := actualOrthogonalAffine t R x
  let c : Fin 4 → ℝ := fun a => rotationEntry R a i
  let d : Fin 4 → ℝ := fun b => rotationEntry R b j
  let P : Fin 4 → Matrix2 := fun a => overlapRelativeRow h A B a y
  let MA : Fin 4 → Matrix2 := fun b => matrixRead (A b y)
  let MB : Fin 4 → Matrix2 := fun b => matrixRead (B b y)
  let MJ : Fin 4 → Fin 4 → Matrix2 := fun a b => matrixRead (J a b y)
  let MK : Fin 4 → Fin 4 → Matrix2 := fun a b => matrixRead (K a b y)
  unfold overlapRelativeSecondRow
  rw [hFirst, read_rotated_native_form t R τ B, read_rotated_native_form t R τ A,
    read_rotated_native_jet t R τ K, read_rotated_native_jet t R τ J]
  change (∑ a : Fin 4, c a • L (P a)) * (∑ b : Fin 4, d b • L (MB b)) +
    L (h y) * (∑ a : Fin 4, ∑ b : Fin 4, (c a * d b) • L (MK a b)) -
    (∑ a : Fin 4, ∑ b : Fin 4, (c a * d b) • L (MJ a b)) * L (h y) -
    (∑ b : Fin 4, d b • L (MA b)) * (∑ a : Fin 4, c a • L (P a)) =
    ∑ a : Fin 4, ∑ b : Fin 4, (c a * d b) •
      L (P a * MB b + h y * MK a b - MJ a b * h y - MA b * P a)
  rw [ordered_mul c d, ordered_mul_reverse c d]
  simp only [map_sub, map_add, hMul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

end KnotHolonomy.ProofExecution20261113.OriginalRelativeGaugeKeepsItsActualOrthogonalJets
