import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

private def OriginalRetractionContract : Prop :=
let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let I : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let mat := fun (a : X) (i j : Fin 2) => op a (EuclideanSpace.basisFun (Fin 2) ℂ j) i;
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
  let OriginalSU2 := fun a : X =>
    (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
  let conj := fun (U : V ≃L[ℂ] V) (a : X) =>
    ofOp (U.toContinuousLinearMap.comp ((op a).comp U.symm.toContinuousLinearMap));
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let removeTrace := fun a : X => a - (((trace a) / 2 : ℂ) • I);
  ∃ (P : X →L[ℝ] X) (retract : X → X),
    (∀ a, P a = ((trace a).re / 2) • I + removeTrace (skew a)) ∧
    (∀ a, P (P a) = P a) ∧
    (∀ a b, inner ℝ (P a) b = inner ℝ a (P b)) ∧
    ‖P‖ ≤ 1 ∧
    (∀ a, (op (P a)).adjoint.comp (op (P a)) =
      (((‖P a‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)) ∧
    (∀ a, Matrix.det (mat (P a)) = (((‖P a‖ ^ 2 : ℝ) : ℂ))) ∧
    (∀ a, retract a = (‖P a‖)⁻¹ • P a) ∧
    (∀ a, P a ≠ 0 → OriginalSU2 (retract a)) ∧
    (∀ a, OriginalSU2 a → ‖a‖ = 1 ∧ P a = a ∧ retract a = a) ∧
    (∀ a b, OriginalSU2 b → ‖a-b‖ < 1/2 → 1/2 < ‖P a‖) ∧
    (∀ (U : V ≃L[ℂ] V), OriginalSU2 (ofOp U.toContinuousLinearMap) →
      ∀ a, P (conj U a) = conj U (P a) ∧ retract (conj U a) = conj U (retract a)) ∧
    ContDiffOn ℝ ∞ retract {a : X | P a ≠ 0} ∧
    (∀ ε : ℝ, 0 < ε → ∀ a b : X, ε ≤ ‖P a‖ → ε ≤ ‖P b‖ →
      ‖retract a - retract b‖ ≤ (2 / ε) * ‖a - b‖) ∧
    ∀ (n : ℕ) (ε L : ℝ), 0 < ε → ∃ C ≥ (0 : ℝ),
      ∀ a : X, ε ≤ ‖P a‖ → ‖a‖ ≤ L → ‖iteratedFDeriv ℝ n retract a‖ ≤ C

private abbrev V := SU2Model
private abbrev X := ASDWeightedGauge.EndModel
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev frame := EuclideanSpace.basisFun (Fin 2) ℂ
private abbrev op := ASDAdjoint.FrobeniusEnd.toEnd V
private abbrev equiv := ASDAdjoint.FrobeniusEnd.operatorEquiv V
private abbrev ofOp := equiv.symm
private abbrev trace := ASDAdjoint.FrobeniusEnd.trace V

private def identityEnd : X := ofOp (ContinuousLinearMap.id ℂ V)
private def adjointEnd (a : X) : X := ofOp (op a).adjoint

@[simp] private theorem op_ofOp (f : V →L[ℂ] V) : op (ofOp f) = f :=
  equiv.apply_symm_apply f

@[simp] private theorem op_identity : op identityEnd = ContinuousLinearMap.id ℂ V :=
  op_ofOp _

@[simp] private theorem op_adjoint (a : X) : op (adjointEnd a) = (op a).adjoint :=
  op_ofOp _

private def operatorMatrix (f : V →L[ℂ] V) : Mat :=
  LinearMap.toMatrix frame.toBasis frame.toBasis f.toLinearMap

private def matrix (a : X) : Mat := operatorMatrix (op a)

private theorem matrix_entry (a : X) (i j : Fin 2) :
    matrix a i j = op a (frame j) i := by
  rw [matrix, operatorMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  rfl

private theorem operatorMatrix_injective : Function.Injective operatorMatrix := by
  intro f g h
  exact ContinuousLinearMap.coe_injective
    ((LinearMap.toMatrix frame.toBasis frame.toBasis).injective h)

private theorem matrix_injective : Function.Injective matrix :=
  operatorMatrix_injective.comp equiv.injective

@[simp] private theorem operatorMatrix_id :
    operatorMatrix (ContinuousLinearMap.id ℂ V) = 1 := by
  exact LinearMap.toMatrix_id frame.toBasis

@[simp] private theorem operatorMatrix_comp (f g : V →L[ℂ] V) :
    operatorMatrix (f.comp g) = operatorMatrix f * operatorMatrix g := by
  unfold operatorMatrix
  exact LinearMap.toMatrix_comp frame.toBasis frame.toBasis frame.toBasis _ _

@[simp] private theorem operatorMatrix_adjoint (f : V →L[ℂ] V) :
    operatorMatrix f.adjoint = (operatorMatrix f)ᴴ := by
  unfold operatorMatrix
  rw [← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.toMatrix_adjoint]

@[simp] private theorem matrix_identity : matrix identityEnd = 1 := by
  simp [matrix]

@[simp] private theorem matrix_adjoint (a : X) : matrix (adjointEnd a) = (matrix a)ᴴ := by
  simp [matrix]

@[simp] private theorem matrix_add (a b : X) : matrix (a + b) = matrix a + matrix b := by
  unfold matrix operatorMatrix
  exact map_add _ (op a).toLinearMap (op b).toLinearMap

@[simp] private theorem matrix_sub (a b : X) : matrix (a - b) = matrix a - matrix b := by
  unfold matrix operatorMatrix
  exact map_sub _ (op a).toLinearMap (op b).toLinearMap

@[simp] private theorem matrix_smul (c : ℂ) (a : X) : matrix (c • a) = c • matrix a := by
  unfold matrix operatorMatrix
  exact map_smul _ c (op a).toLinearMap

@[simp] private theorem matrix_real_smul (c : ℝ) (a : X) :
    matrix (c • a) = (c : ℂ) • matrix a :=
  matrix_smul (c : ℂ) a

private theorem trace_matrix (a : X) : trace a = Matrix.trace (matrix a) :=
  LinearMap.trace_eq_matrix_trace ℂ frame.toBasis (op a).toLinearMap

private theorem trace_entries (a : X) : trace a = matrix a 0 0 + matrix a 1 1 := by
  rw [trace_matrix, Matrix.trace_fin_two]

private theorem inner_trace (a b : X) :
    inner ℝ a b = ((1 / 2 : ℂ) * Matrix.trace ((matrix a)ᴴ * matrix b)).re := by
  rw [real_inner_eq_re_inner ℂ, ASDAdjoint.FrobeniusEnd.inner_eq_trace]
  change
    ((1 / 2 : ℂ) * trace (ofOp ((op a).adjoint.comp (op b)))).re = _
  rw [trace_matrix]
  simp [matrix]

private def realPair (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

private theorem inner_entries (a b : X) :
    inner ℝ a b =
      (realPair (matrix a 0 0) (matrix b 0 0) + realPair (matrix a 0 1) (matrix b 0 1) +
       realPair (matrix a 1 0) (matrix b 1 0) + realPair (matrix a 1 1) (matrix b 1 1)) / 2 := by
  rw [inner_trace, Matrix.trace_fin_two]
  norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, realPair,
    Complex.star_def, Complex.mul_re, Complex.add_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem norm_sq_from_gram (a : X) (c : ℝ)
    (h : (matrix a)ᴴ * matrix a = (c : ℂ) • (1 : Mat)) : ‖a‖ ^ 2 = c := by
  rw [← real_inner_self_eq_norm_sq, inner_trace, h, Matrix.trace_fin_two]
  norm_num [Matrix.one_apply, Matrix.smul_apply, Complex.mul_re, Complex.add_re]
  ring

private def adjointReal : X →ₗ[ℝ] X where
  toFun := adjointEnd
  map_add' a b := by
    apply equiv.injective
    change (op (adjointEnd (a + b))) = (op (adjointEnd a)) + (op (adjointEnd b))
    simp only [op_adjoint]
    change ((op a) + (op b)).adjoint = _
    exact map_add _ _ _
  map_smul' r a := by
    apply equiv.injective
    change op (adjointEnd ((r : ℂ) • a)) = (r : ℂ) • op (adjointEnd a)
    simp only [op_adjoint]
    change ((r : ℂ) • op a).adjoint = (r : ℂ) • (op a).adjoint
    rw [map_smulₛₗ, Complex.conj_ofReal]

private def skewPart : X →ₗ[ℝ] X :=
  (1/2 : ℝ) • (LinearMap.id - adjointReal)

private def removeTracePart : X →ₗ[ℝ] X where
  toFun a := a - ((trace a / 2 : ℂ) • identityEnd)
  map_add' a b := by
    simp only [map_add, add_div, add_smul]
    abel
  map_smul' r a := by
    change (r • a - ((trace (r • a) / 2 : ℂ) • identityEnd)) =
      r • (a - ((trace a / 2 : ℂ) • identityEnd))
    rw [map_smul, smul_div_assoc, smul_assoc, smul_sub]

private def realTracePart : X →ₗ[ℝ] X where
  toFun a := ((trace a).re / 2) • identityEnd
  map_add' a b := by simp [map_add, Complex.add_re, add_div, add_smul]
  map_smul' r a := by
    change ((trace (r • a)).re / 2) • identityEnd = r • (((trace a).re / 2) • identityEnd)
    rw [map_smul, Complex.smul_re, smul_smul]
    congr 1
    ring

private def project : X →L[ℝ] X :=
  (realTracePart + removeTracePart.comp skewPart).toContinuousLinearMap

private theorem project_formula (a : X) :
    project a = ((trace a).re / 2) • identityEnd +
      (((1/2 : ℝ) • (a - adjointEnd a)) -
        (((trace ((1/2 : ℝ) • (a - adjointEnd a))) / 2 : ℂ) • identityEnd)) := rfl

/-- The four real coefficients are read in the literal orthonormal frame of SU2Model. -/
private def quaternionMatrix (z w : ℂ) : Mat := !![z, w; -star w, star z]

@[simp] private theorem quaternion_00 (z w : ℂ) : quaternionMatrix z w 0 0 = z := rfl
@[simp] private theorem quaternion_01 (z w : ℂ) : quaternionMatrix z w 0 1 = w := rfl
@[simp] private theorem quaternion_10 (z w : ℂ) : quaternionMatrix z w 1 0 = -star w := rfl
@[simp] private theorem quaternion_11 (z w : ℂ) : quaternionMatrix z w 1 1 = star z := rfl

private theorem project_matrix (a : X) :
    matrix (project a) = quaternionMatrix
      ((1/2 : ℝ) • (matrix a 0 0 + star (matrix a 1 1)))
      ((1/2 : ℝ) • (matrix a 0 1 - star (matrix a 1 0))) := by
  rw [project_formula]
  simp only [matrix_add, matrix_sub, matrix_smul, matrix_real_smul, matrix_adjoint, matrix_identity,
    trace_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, Complex.star_def,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, div_eq_mul_inv] <;> ring

private theorem project_fixes_quaternion (a : X) (z w : ℂ)
    (h : matrix a = quaternionMatrix z w) : project a = a := by
  apply matrix_injective
  rw [project_matrix, h]
  have hz : (1/2 : ℝ) • (z + z) = z := by
    rw [← two_smul ℝ z, smul_smul]
    norm_num
  have hw : (1/2 : ℝ) • (w + w) = w := by
    rw [← two_smul ℝ w, smul_smul]
    norm_num
  simp only [quaternion_00, quaternion_01, quaternion_10, quaternion_11, star_star,
    star_neg, sub_neg_eq_add, hz, hw]

private theorem project_idempotent (a : X) : project (project a) = project a :=
  project_fixes_quaternion (project a) _ _ (project_matrix a)

private theorem project_symmetric (a b : X) :
    inner ℝ (project a) b = inner ℝ a (project b) := by
  rw [inner_entries, inner_entries, project_matrix, project_matrix]
  simp only [realPair, quaternion_00, quaternion_01, quaternion_10, quaternion_11,
    Complex.smul_re, Complex.smul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

private theorem project_contracts (a : X) : ‖project a‖ ≤ ‖a‖ := by
  by_cases h : project a = 0
  · simp [h]
  have hp : 0 < ‖project a‖ := norm_pos_iff.mpr h
  have h₁ : ‖project a‖ ^ 2 = inner ℝ (project a) a := calc
    ‖project a‖ ^ 2 = inner ℝ (project a) (project a) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ (project (project a)) a := (project_symmetric (project a) a).symm
    _ = inner ℝ (project a) a := by rw [project_idempotent]
  have h₂ := real_inner_le_norm (project a) a
  rw [← h₁] at h₂
  exact le_of_mul_le_mul_left (by simpa [pow_two] using h₂) hp

private theorem project_opNorm : ‖project‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    simpa only [one_mul] using project_contracts a

private theorem quaternion_gram_and_det (z w : ℂ) :
    let Q := quaternionMatrix z w;
    let c : ℂ := ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ);
    Qᴴ * Q = c • (1 : Mat) ∧ Q.det = c := by
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul,
        Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring
  · rw [Matrix.det_fin_two]
    apply Complex.ext
    all_goals simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    all_goals ring

private theorem project_gram_and_det (a : X) :
    (op (project a)).adjoint.comp (op (project a)) =
      (((‖project a‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V) ∧
    Matrix.det (matrix (project a)) = ((‖project a‖ ^ 2 : ℝ) : ℂ) := by
  let z := (1/2 : ℝ) • (matrix a 0 0 + star (matrix a 1 1))
  let w := (1/2 : ℝ) • (matrix a 0 1 - star (matrix a 1 0))
  let c := Complex.normSq z + Complex.normSq w
  have hQ : matrix (project a) = quaternionMatrix z w := project_matrix a
  obtain ⟨hG, hD⟩ := quaternion_gram_and_det z w
  change (quaternionMatrix z w)ᴴ * quaternionMatrix z w = (c : ℂ) • (1 : Mat) at hG
  change (quaternionMatrix z w).det = (c : ℂ) at hD
  rw [← hQ] at hG hD
  have hN := norm_sq_from_gram (project a) c hG
  rw [hN]
  refine ⟨?_, hD⟩
  apply operatorMatrix_injective
  rw [operatorMatrix_comp, operatorMatrix_adjoint]
  change (matrix (project a))ᴴ * matrix (project a) = matrix ((c : ℂ) • identityEnd)
  simpa only [matrix_smul, matrix_identity] using hG

private def determinantPair (v w : V) : ℂ := v 0 * w 1 - v 1 * w 0

private def OriginalSU2 (a : X) : Prop :=
  (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, determinantPair (op a v) (op a w) = determinantPair v w

private theorem frame_entry (i j : Fin 2) : frame j i = if i = j then 1 else 0 := by
  simp [frame]

private theorem actual_operator_entry (a : X) (v : V) (i : Fin 2) :
    op a v i = matrix a i 0 * v 0 + matrix a i 1 * v 1 := by
  have h := frame.toBasis.sum_repr v
  have hv : v = v 0 • frame 0 + v 1 • frame 1 := by
    simpa [Fin.sum_univ_two, frame] using h.symm
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← matrix_entry]
  ring

private theorem determinantPair_transform (a : X) (v w : V) :
    determinantPair (op a v) (op a w) = (matrix a).det * determinantPair v w := by
  unfold determinantPair
  simp only [actual_operator_entry, Matrix.det_fin_two]
  ring

private theorem actual_su2_matrix_conditions (a : X) :
    OriginalSU2 a ↔ (op a).adjoint.comp (op a) = ContinuousLinearMap.id ℂ V ∧
      (matrix a).det = 1 := by
  constructor
  · intro ha
    refine ⟨(ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self _).mp ha.1, ?_⟩
    have h := ha.2 (frame 0) (frame 1)
    rw [determinantPair_transform] at h
    have h01 : determinantPair (frame 0) (frame 1) = 1 := by
      norm_num [determinantPair, frame_entry]
    simpa only [h01, mul_one] using h
  · intro ha
    refine ⟨(ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self _).mpr ha.1, ?_⟩
    intro v w
    simp only [determinantPair_transform, ha.2, one_mul]

private theorem actual_su2_is_fixed (a : X) (ha : OriginalSU2 a) :
    ‖a‖ = 1 ∧ project a = a := by
  obtain ⟨hGram, hDet⟩ := (actual_su2_matrix_conditions a).mp ha
  let A := matrix a
  have hLeft : Aᴴ * A = 1 := by
    simpa only [A, operatorMatrix_comp, operatorMatrix_adjoint, operatorMatrix_id, matrix]
      using congrArg operatorMatrix hGram
  have hRight : A * A.adjugate = 1 := by
    simpa only [A, hDet, one_smul] using Matrix.mul_adjugate A
  have hAdj : Aᴴ = A.adjugate := calc
    Aᴴ = Aᴴ * (A * A.adjugate) := by rw [hRight, Matrix.mul_one]
    _ = (Aᴴ * A) * A.adjugate := by rw [Matrix.mul_assoc]
    _ = A.adjugate := by rw [hLeft, Matrix.one_mul]
  have hNorm : ‖a‖ ^ 2 = 1 := norm_sq_from_gram a 1 (by simpa using hLeft)
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hNorm, one_pow]), ?_⟩
  have h11 : A 1 1 = star (A 0 0) := by
    have h := congrArg (fun M : Mat => M 0 0) hAdj
    simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] using h.symm
  have h10 : A 1 0 = -star (A 0 1) := by
    have h := congrArg (fun M : Mat => M 0 1) hAdj
    have he : star (A 1 0) = - A 0 1 := by
      simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply] using h
    simpa only [star_star, star_neg] using congrArg star he
  apply project_fixes_quaternion a (A 0 0) (A 0 1)
  change A = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11, h10]

/-- Conjugation is on the original operator with the genuine inverse frame. -/
private def conjugation (U : V ≃L[ℂ] V) : X →ₗ[ℂ] X where
  toFun a := ofOp (U.toContinuousLinearMap.comp ((op a).comp U.symm.toContinuousLinearMap))
  map_add' a b := by
    apply equiv.injective
    apply ContinuousLinearMap.ext
    intro v
    change U (op (a+b) (U.symm v)) = U (op a (U.symm v)) + U (op b (U.symm v))
    rw [← map_add]
    rfl
  map_smul' c a := by
    apply equiv.injective
    apply ContinuousLinearMap.ext
    intro v
    change U (op (c • a) (U.symm v)) = c • U (op a (U.symm v))
    rw [← map_smul]
    rfl

private theorem conjugation_value (U : V ≃L[ℂ] V) (a : X) :
    conjugation U a = ofOp (U.toContinuousLinearMap.comp ((op a).comp U.symm.toContinuousLinearMap)) := rfl

private theorem conjugation_real_smul (U : V ≃L[ℂ] V) (r : ℝ) (a : X) :
    conjugation U (r • a) = r • conjugation U a :=
  map_smul (conjugation U) (r : ℂ) a

private theorem adjoint_unitary_is_inverse (U : V ≃L[ℂ] V)
    (hU : OriginalSU2 (ofOp U.toContinuousLinearMap)) :
    U.toContinuousLinearMap.adjoint = U.symm.toContinuousLinearMap := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro v w
  change inner ℂ (U.symm v) w = inner ℂ v (U w)
  have h := hU.1 (U.symm v) w
  simpa only [op_ofOp, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h.symm

private theorem conj_identity (U : V ≃L[ℂ] V) : conjugation U identityEnd = identityEnd := by
  apply equiv.injective
  change op (conjugation U identityEnd) = op identityEnd
  rw [conjugation_value, op_ofOp, op_identity]
  apply ContinuousLinearMap.ext
  intro v
  exact U.apply_symm_apply v

private theorem conj_adjoint (U : V ≃L[ℂ] V) (hU : OriginalSU2 (ofOp U.toContinuousLinearMap))
    (a : X) : adjointEnd (conjugation U a) = conjugation U (adjointEnd a) := by
  have hA := adjoint_unitary_is_inverse U hU
  have hB : U.symm.toContinuousLinearMap.adjoint = U.toContinuousLinearMap := by
    rw [← hA, adjoint_adjoint]
  apply equiv.injective
  change op (adjointEnd (conjugation U a)) = op (conjugation U (adjointEnd a))
  simp only [conjugation_value, op_ofOp, op_adjoint, adjoint_comp, hA, hB]
  exact ContinuousLinearMap.comp_assoc _ _ _

private theorem conjugation_mul (U : V ≃L[ℂ] V) (f g : V →L[ℂ] V) :
    (op (conjugation U (ofOp f))).comp (op (conjugation U (ofOp g))) =
      op (conjugation U (ofOp (f.comp g))) := by
  simp only [conjugation_value, op_ofOp]
  apply ContinuousLinearMap.ext
  intro v
  change U (f (U.symm (U (g (U.symm v))))) = U (f (g (U.symm v)))
  rw [ContinuousLinearEquiv.symm_apply_apply]

private theorem conj_trace (U : V ≃L[ℂ] V) (a : X) :
    trace (conjugation U a) = trace a := by
  let B := operatorMatrix U.toContinuousLinearMap
  let C := operatorMatrix U.symm.toContinuousLinearMap
  have hCB : C * B = 1 := by
    change operatorMatrix U.symm.toContinuousLinearMap * operatorMatrix U.toContinuousLinearMap = 1
    rw [← operatorMatrix_comp, ← operatorMatrix_id]
    apply congrArg operatorMatrix
    apply ContinuousLinearMap.ext
    intro v
    exact U.symm_apply_apply v
  have hx : matrix (conjugation U a) = B * (matrix a * C) := by
    simp only [matrix, conjugation_value, op_ofOp, operatorMatrix_comp, B, C]
  rw [trace_matrix, trace_matrix, hx, Matrix.trace_mul_comm, Matrix.mul_assoc, hCB, Matrix.mul_one]

private theorem conj_norm (U : V ≃L[ℂ] V) (hU : OriginalSU2 (ofOp U.toContinuousLinearMap))
    (a : X) : ‖conjugation U a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_trace, inner_trace]
  have h : ((matrix (conjugation U a))ᴴ * matrix (conjugation U a)) =
      matrix (conjugation U (ofOp ((op a).adjoint.comp (op a)))) := by
    rw [← matrix_adjoint, conj_adjoint U hU]
    change operatorMatrix _ * operatorMatrix _ = operatorMatrix _
    rw [← operatorMatrix_comp]
    exact congrArg operatorMatrix (conjugation_mul U (op a).adjoint (op a))
  rw [h, ← trace_matrix, conj_trace, trace_matrix]
  simp [matrix]

private theorem project_commutes_with_conjugation
    (U : V ≃L[ℂ] V) (hU : OriginalSU2 (ofOp U.toContinuousLinearMap)) (a : X) :
    project (conjugation U a) = conjugation U (project a) := by
  simp only [project_formula, conj_trace, conj_adjoint U hU, map_add, map_sub,
    map_smul, conjugation_real_smul, conj_identity]

private def retract (a : X) : X := ‖project a‖⁻¹ • project a

private theorem retract_project_fixed (a : X) : project (retract a) = retract a := by
  unfold retract
  rw [map_smul, project_idempotent]

private theorem retract_on_nonzero (a : X) (ha : project a ≠ 0) : OriginalSU2 (retract a) := by
  have hN : ‖retract a‖ = 1 := by
    unfold retract
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have h := project_gram_and_det (retract a)
  rw [retract_project_fixed, hN] at h
  apply (actual_su2_matrix_conditions _).mpr
  simpa using h

private theorem retract_fixes_original_su2 (a : X) (ha : OriginalSU2 a) :
    ‖a‖ = 1 ∧ project a = a ∧ retract a = a := by
  obtain ⟨hN, hP⟩ := actual_su2_is_fixed a ha
  refine ⟨hN, hP, ?_⟩
  simp [retract, hP, hN]

private theorem project_nonzero_near_original (a b : X)
    (hb : OriginalSU2 b) (h : ‖a-b‖ < 1/2) : 1/2 < ‖project a‖ := by
  obtain ⟨hN, hP⟩ := actual_su2_is_fixed b hb
  have hp := project_contracts (b-a)
  rw [map_sub, hP, norm_sub_rev b a] at hp
  have hn := norm_sub_norm_le b (project a)
  rw [hN] at hn
  linarith

private theorem retract_equivariant (U : V ≃L[ℂ] V)
    (hU : OriginalSU2 (ofOp U.toContinuousLinearMap)) (a : X) :
    project (conjugation U a) = conjugation U (project a) ∧
      retract (conjugation U a) = conjugation U (retract a) := by
  have hp := project_commutes_with_conjugation U hU a
  refine ⟨hp, ?_⟩
  simp only [retract, hp, conj_norm U hU, conjugation_real_smul]

private theorem retract_smooth : ContDiffOn ℝ ∞ retract {a : X | project a ≠ 0} := by
  let D := {a : X | project a ≠ 0}
  have hp : ContDiffOn ℝ ∞ (fun a : X => project a) D := project.contDiff.contDiffOn
  have hz : ∀ a ∈ D, ‖project a‖ ≠ 0 := fun a ha => norm_ne_zero_iff.mpr ha
  have hr : ContDiffOn ℝ ∞ (fun a : X => ‖project a‖) D := by
    have hs := (hp.norm_sq ℝ).sqrt (fun a ha => pow_ne_zero _ (hz a ha))
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using hs
  exact (hr.inv hz).smul hp

/-- A quantitative estimate in the original norm for normalization of two vectors. -/
private theorem normalize_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (ε : ℝ) (hε : 0 < ε) (hX : ε ≤ ‖x‖) (hY : ε ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ (2/ε) * ‖x-y‖ := by
  let r := ‖x‖
  let s := ‖y‖
  have hr : 0 < r := hε.trans_le hX
  have hs : 0 < s := hε.trans_le hY
  have split : r⁻¹ • x - s⁻¹ • y = r⁻¹ • (x-y) + (r⁻¹ - s⁻¹) • y := by
    rw [smul_sub, sub_smul]
    abel
  have inverseDiff : |r⁻¹ - s⁻¹| * s = r⁻¹ * |s-r| := calc
    |r⁻¹ - s⁻¹| * s = |(r⁻¹ - s⁻¹) * s| := by rw [abs_mul, abs_of_pos hs]
    _ = |r⁻¹ * (s-r)| := by
      congr 1
      field_simp [hr.ne', hs.ne']
    _ = r⁻¹ * |s-r| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
  have hdiff : |s-r| ≤ ‖x-y‖ := by
    simpa only [r, s, abs_sub_comm] using abs_norm_sub_norm_le x y
  have hInv : r⁻¹ ≤ ε⁻¹ := (inv_le_inv₀ hr hε).mpr hX
  change ‖r⁻¹ • x - s⁻¹ • y‖ ≤ _
  rw [split]
  calc
    _ ≤ ‖r⁻¹ • (x-y)‖ + ‖(r⁻¹ - s⁻¹) • y‖ := norm_add_le _ _
    _ = r⁻¹ * ‖x-y‖ + r⁻¹ * |s-r| := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      change r⁻¹ * ‖x-y‖ + |r⁻¹ - s⁻¹| * s = _
      rw [inverseDiff]
    _ ≤ r⁻¹ * ‖x-y‖ + r⁻¹ * ‖x-y‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hr.le))
    _ ≤ ε⁻¹ * ‖x-y‖ + ε⁻¹ * ‖x-y‖ := by
      have hx := mul_le_mul_of_nonneg_right hInv (norm_nonneg (x-y))
      exact add_le_add hx hx
    _ = (2/ε) * ‖x-y‖ := by ring

private theorem retract_local_lipschitz :
    ∀ ε : ℝ, 0 < ε → ∀ a b : X, ε ≤ ‖project a‖ → ε ≤ ‖project b‖ →
      ‖retract a - retract b‖ ≤ (2/ε) * ‖a-b‖ := by
  intro ε hε a b ha hb
  have h := normalize_sub_le (project a) (project b) ε hε ha hb
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← map_sub]
  exact project_contracts (a-b)

private theorem norm_iterated_retract_bounded (n : ℕ) (ε L : ℝ) (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ a : X, ε ≤ ‖project a‖ → ‖a‖ ≤ L →
      ‖iteratedFDeriv ℝ n retract a‖ ≤ C := by
  let D := {a : X | project a ≠ 0}
  let K := {a : X | ε ≤ ‖project a‖} ∩ Metric.closedBall (0 : X) L
  have hOpen : IsOpen D := isOpen_ne_fun project.continuous continuous_const
  have hKD : K ⊆ D := by
    intro a ha
    exact norm_ne_zero_iff.mp (ne_of_gt (hε.trans_le ha.1))
  have hClosed : IsClosed K :=
    (isClosed_le continuous_const project.continuous.norm).inter Metric.isClosed_closedBall
  have hCompact : IsCompact K := (isCompact_closedBall (0 : X) L).of_isClosed_subset hClosed inter_subset_right
  have hSmooth : ContDiffOn ℝ ∞ retract D := retract_smooth
  have hDeriv : ContinuousOn (iteratedFDeriv ℝ n retract) D := by
    apply (hSmooth.continuousOn_iteratedFDerivWithin (m := n) (by simp) hOpen.uniqueDiffOn).congr
    intro a ha
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hOpen.uniqueDiffOn
      ((hSmooth.of_le (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt (hOpen.mem_nhds ha)) ha).symm
  obtain ⟨C, hC⟩ := hCompact.bddAbove_image (hDeriv.mono hKD).norm
  refine ⟨max C 0, le_max_right _ _, fun a ha hL => ?_⟩
  have hmem : a ∈ K := ⟨ha, Metric.mem_closedBall.mpr (by simpa using hL)⟩
  exact (hC (mem_image_of_mem _ hmem)).trans (le_max_left _ _)

theorem the_original_end_frobenius_model_has_its_literal_smooth_equivariant_su2_retraction :
    OriginalRetractionContract := by
  refine ⟨project, retract, project_formula, project_idempotent, project_symmetric, project_opNorm,
    fun a => (project_gram_and_det a).1, ?_,
    fun _ => rfl, retract_on_nonzero, retract_fixes_original_su2, project_nonzero_near_original,
    retract_equivariant, retract_smooth, retract_local_lipschitz, norm_iterated_retract_bounded⟩
  intro a
  have hM : (fun i j => op (project a) (frame j) i) = matrix (project a) :=
    funext fun i => funext fun j => (matrix_entry (project a) i j).symm
  change Matrix.det (fun i j => op (project a) (frame j) i) = _
  rw [hM]
  exact (project_gram_and_det a).2

end KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
