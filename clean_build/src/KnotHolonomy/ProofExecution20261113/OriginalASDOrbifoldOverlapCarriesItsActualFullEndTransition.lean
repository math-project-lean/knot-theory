import KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge
import KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
universe u

open scoped Matrix ComplexConjugate

open private V X op trace identityEnd adjointEnd adjointReal skewPart removeTracePart
  op_ofOp op_identity op_adjoint
  matrix matrix_adjoint matrix_smul matrix_identity trace_entries inner_entries realPair
  project project_formula project_gram_and_det actual_su2_matrix_conditions actual_su2_is_fixed OriginalSU2
  conjugation conjugation_value conj_identity
  from KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
open private compare_unitary_frames
  from KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge

private abbrev A := ASDAdjoint.AdjointModel
private abbrev opEquiv := ASDAdjoint.FrobeniusEnd.operatorEquiv V

private theorem trace_smul_complex (c : ℂ) (x : X) : trace (c • x) = c * trace x := by
  rw [trace_entries, trace_entries, matrix_smul]
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact (mul_add _ _ _).symm

private theorem trace_identity : trace identityEnd = 2 := by
  rw [trace_entries,matrix_identity]
  norm_num

private theorem adjoint_scaling (c : ℂ) (x : X) :
    adjointEnd (c • x) = (starRingEnd ℂ c) • adjointEnd x := by
  apply opEquiv.injective
  change op (adjointEnd (c • x)) = (starRingEnd ℂ c) • op (adjointEnd x)
  rw [op_adjoint,op_adjoint]
  change (c • op x).adjoint = (starRingEnd ℂ c) • (op x).adjoint
  exact map_smulₛₗ _ _ _

private theorem trace_adjoint (x : X) : trace (adjointEnd x) = starRingEnd ℂ (trace x) := by
  rw [trace_entries,trace_entries,matrix_adjoint,map_add]
  rfl

private theorem adjoint_twice (x : X) : adjointEnd (adjointEnd x) = x := by
  apply opEquiv.injective
  change op (adjointEnd (adjointEnd x)) = op x
  rw [op_adjoint,op_adjoint,adjoint_adjoint]

private theorem adjoint_identity : adjointEnd identityEnd = identityEnd := by
  apply opEquiv.injective
  change op (adjointEnd identityEnd) = op identityEnd
  simp only [op_adjoint, op_identity, adjoint_id]

private theorem adjoint_of_member (a : A) : adjointEnd a.val = -a.val := a.property.1
private theorem trace_of_member (a : A) : trace a.val = 0 := a.property.2

private theorem adjoint_imaginary (a : A) :
    adjointEnd (Complex.I • (a.val : X)) = Complex.I • (a.val : X) := by
  rw [adjoint_scaling,Complex.conj_I,adjoint_of_member,neg_smul,smul_neg,neg_neg]

private theorem adjoint_negative_imaginary (a : A) :
    adjointEnd ((-Complex.I) • (a.val : X)) = (-Complex.I) • (a.val : X) := by
  rw [neg_smul, show adjointEnd (-(Complex.I • (a.val : X))) =
    -adjointEnd (Complex.I • (a.val : X)) from map_neg adjointReal _, adjoint_imaginary]

private theorem skew_value (x : X) :
    skewPart x = (1/2 : ℝ) • (x - adjointEnd x) := rfl

private theorem skew_mem_of_traceless (x : X) (hx : trace x = 0) :
    skewPart x ∈ ASDAdjoint.adjointSubmodule V := by
  change adjointEnd (skewPart x) = -(skewPart x) ∧ trace (skewPart x) = 0
  constructor
  · have h : adjointEnd (skewPart x) = (1/2 : ℝ) • (adjointEnd x - adjointEnd (adjointEnd x)) := by
      rw [skew_value]
      exact (map_smul adjointReal _ _).trans (congrArg ((1/2 : ℝ) • ·) (map_sub adjointReal _ _))
    rw [h,adjoint_twice,skew_value,← smul_neg,neg_sub]
  · rw [skew_value,map_smul,map_sub,trace_adjoint,hx,map_zero,sub_zero,smul_zero]

private theorem skew_of_skew (x : X) (hx : adjointEnd x = -x) : skewPart x = x := by
  rw [skew_value,hx,sub_neg_eq_add,← two_smul ℝ,smul_smul]
  norm_num

private theorem skew_of_self (x : X) (hx : adjointEnd x = x) : skewPart x = 0 := by
  rw [skew_value,hx,sub_self,smul_zero]

private theorem remove_value (x : X) :
    removeTracePart x = x - (trace x / 2 : ℂ) • identityEnd := rfl

private theorem remove_is_traceless (x : X) : trace (removeTracePart x) = 0 := by
  rw [remove_value,map_sub,trace_smul_complex,trace_identity]
  ring

private def mulImag : X →L[ℝ] X :=
  (Complex.I • ContinuousLinearMap.id ℂ X).restrictScalars ℝ

private def realSkew : X →ₗ[ℝ] A where
  toFun x := ⟨skewPart (removeTracePart x), skew_mem_of_traceless _ (remove_is_traceless x)⟩
  map_add' x y := by
    apply Subtype.ext
    change skewPart (removeTracePart (x+y)) = skewPart (removeTracePart x) + skewPart (removeTracePart y)
    rw [map_add,map_add]
  map_smul' r x := by
    apply Subtype.ext
    change skewPart (removeTracePart (r • x)) = r • skewPart (removeTracePart x)
    rw [map_smul,map_smul]

private def imaginarySkew : X →ₗ[ℝ] A where
  toFun x := ⟨skewPart ((-Complex.I) • removeTracePart x), skew_mem_of_traceless _ (by
    rw [trace_smul_complex,remove_is_traceless,mul_zero])⟩
  map_add' x y := by
    apply Subtype.ext
    change skewPart ((-Complex.I) • removeTracePart (x+y)) =
      skewPart ((-Complex.I) • removeTracePart x) + skewPart ((-Complex.I) • removeTracePart y)
    rw [map_add,smul_add,map_add]
  map_smul' r x := by
    apply Subtype.ext
    change skewPart ((-Complex.I) • removeTracePart (r • x)) =
      r • skewPart ((-Complex.I) • removeTracePart x)
    rw [map_smul removeTracePart,smul_comm (-Complex.I) r,map_smul skewPart]

private def pack (c : ℂ) (a b : A) : X := c • identityEnd + a.val + Complex.I • (b.val : X)

private theorem trace_pack (c : ℂ) (a b : A) : trace (pack c a b) = c * 2 := by
  simp only [pack,map_add,trace_smul_complex,trace_identity,trace_of_member,mul_zero,add_zero]

private theorem remove_pack (c : ℂ) (a b : A) :
    removeTracePart (pack c a b) = a.val + Complex.I • (b.val : X) := by
  rw [remove_value,trace_pack,show c*2/2=c by ring]
  unfold pack
  abel

private theorem plus_neg_imaginary_product : Complex.I * (-Complex.I) = 1 := by
  rw [mul_neg,Complex.I_mul_I,neg_neg]

private theorem neg_plus_imaginary_product : (-Complex.I) * Complex.I = 1 := by
  rw [neg_mul,Complex.I_mul_I,neg_neg]

private theorem realSkew_pack (c : ℂ) (a b : A) : realSkew (pack c a b) = a := by
  apply Subtype.ext
  change skewPart (removeTracePart (pack c a b)) = a.val
  rw [remove_pack,map_add,skew_of_skew _ (adjoint_of_member a),
    skew_of_self _ (adjoint_imaginary b),add_zero]

private theorem imaginarySkew_pack (c : ℂ) (a b : A) : imaginarySkew (pack c a b) = b := by
  apply Subtype.ext
  change skewPart ((-Complex.I) • removeTracePart (pack c a b)) = b.val
  rw [remove_pack,smul_add,smul_smul,neg_plus_imaginary_product,one_smul,map_add,
    skew_of_self _ (adjoint_negative_imaginary a),skew_of_skew _ (adjoint_of_member b),zero_add]

private theorem pack_identity (x : X) : pack (trace x / 2) (realSkew x) (imaginarySkew x) = x := by
  let y := removeTracePart x
  have ha : adjointEnd ((-Complex.I) • y) = Complex.I • adjointEnd y := by
    rw [adjoint_scaling,map_neg,Complex.conj_I,neg_neg]
  have him : Complex.I • skewPart ((-Complex.I) • y) = (1/2 : ℝ) • (y + adjointEnd y) := by
    rw [skew_value,ha,smul_comm Complex.I (1/2 : ℝ),smul_sub,smul_smul,smul_smul,
      plus_neg_imaginary_product,Complex.I_mul_I,one_smul,neg_one_smul,sub_neg_eq_add]
  have hsum : skewPart y + Complex.I • skewPart ((-Complex.I) • y) = y := by
    rw [skew_value,him,← smul_add]
    rw [show y - adjointEnd y + (y + adjointEnd y) = (2 : ℝ) • y by rw [two_smul]; abel]
    rw [smul_smul]
    norm_num
  change (trace x / 2 : ℂ) • identityEnd + skewPart y +
    Complex.I • skewPart ((-Complex.I) • y) = x
  rw [add_assoc,hsum,show y = x - (trace x/2 : ℂ) • identityEnd from remove_value x]
  abel

private theorem pack_imaginary (c : ℂ) (a b : A) :
    Complex.I • pack c a b = pack (Complex.I * c) (-b) a := by
  simp only [pack,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,
    Submodule.coe_neg]
  abel

private theorem pack_adjoint (c : ℂ) (a b : A) :
    adjointEnd (pack c a b) = pack (starRingEnd ℂ c) (-a) b := by
  change adjointReal ((c • identityEnd + a.val) + Complex.I • (b.val : X)) = _
  rw [map_add,map_add]
  change adjointEnd (c • identityEnd) + adjointEnd a.val + adjointEnd (Complex.I • (b.val : X)) = _
  rw [adjoint_scaling,adjoint_identity,adjoint_of_member,adjoint_imaginary]
  rfl

private theorem real_inner_preserved_by_adjoint (x y : X) :
    inner ℝ (adjointEnd x) (adjointEnd y) = inner ℝ x y := by
  rw [inner_entries,inner_entries]
  simp only [matrix_adjoint,Matrix.conjTranspose_apply,realPair,
    Complex.star_def,Complex.conj_re,Complex.conj_im,neg_mul_neg]
  ring

private theorem scalar_orthogonal_to_traceless (c : ℂ) (x : X) (hx : trace x = 0) :
    inner ℝ (c • identityEnd) x = 0 := by
  have h : inner ℂ identityEnd x = 0 := by
    rw [ASDAdjoint.FrobeniusEnd.inner_eq_trace]
    change (1/2 : ℂ) * (LinearMap.trace ℂ V) (((op identityEnd).adjoint.comp (op x)).toLinearMap) = 0
    rw [op_identity,adjoint_id,ContinuousLinearMap.id_comp]
    change (1/2 : ℂ) * trace x = 0
    rw [hx,mul_zero]
  simp only [real_inner_eq_re_inner ℂ,inner_smul_left,h,mul_zero,map_zero]

private theorem skew_orthogonal_to_imaginary (a b : A) :
    inner ℝ (a.val : X) (Complex.I • (b.val : X)) = 0 := by
  have h := real_inner_preserved_by_adjoint a.val (Complex.I • (b.val : X))
  rw [adjoint_of_member,adjoint_imaginary,inner_neg_left] at h
  linarith

private theorem pack_norm_sq (c : ℂ) (a b : A) :
    ‖pack c a b‖ ^ 2 = ‖c • identityEnd‖ ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have ha : inner ℝ (c • identityEnd) a.val = 0 :=
    scalar_orthogonal_to_traceless c a.val (trace_of_member a)
  have hb : inner ℝ (c • identityEnd) (Complex.I • (b.val : X)) = 0 :=
    scalar_orthogonal_to_traceless c _ (by rw [trace_smul_complex,trace_of_member,mul_zero])
  unfold pack
  rw [norm_add_sq_real,inner_add_left,hb,skew_orthogonal_to_imaginary,norm_add_sq_real,ha,
    norm_smul Complex.I (b.val : X),Complex.norm_I,one_mul]
  change (‖c • identityEnd‖ ^ 2 + 2 * 0 + ‖a‖ ^ 2) + 2 * (0 + 0) + ‖b‖ ^ 2 = _
  ring

private def scalarPart : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun x := (trace x/2 : ℂ) • identityEnd
    map_add' x y := by simp only [map_add,add_div,add_smul]
    map_smul' r x := by
      change (trace (r • x)/2 : ℂ) • identityEnd = r • ((trace x/2 : ℂ) • identityEnd)
      rw [map_smul,smul_div_assoc,smul_assoc] }

private def tracelessExtension (M : A →L[ℝ] A) : X →L[ℝ] X :=
  let incl := (ASDAdjoint.adjointSubmodule V).subtypeL
  (incl.comp (M.comp realSkew.toContinuousLinearMap)) +
    mulImag.comp (incl.comp (M.comp imaginarySkew.toContinuousLinearMap))

private theorem tracelessExtension_apply (M : A →L[ℝ] A) (x : X) :
    tracelessExtension M x = (M (realSkew x)).val +
      Complex.I • ((M (imaginarySkew x)).val : X) := rfl

private def extensionVariation : (A →L[ℝ] A) →L[ℝ] (X →L[ℝ] X) :=
  LinearMap.toContinuousLinearMap {
    toFun := tracelessExtension
    map_add' M N := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [tracelessExtension_apply,add_apply,Submodule.coe_add,smul_add]
      abel
    map_smul' r M := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [tracelessExtension_apply,smul_apply,Submodule.coe_smul,smul_add,
        RingHom.id_apply,smul_comm Complex.I r] }

private def extendCLM (M : A →L[ℝ] A) : X →L[ℝ] X := scalarPart + extensionVariation M

private theorem extendCLM_value (M : A →L[ℝ] A) (x : X) :
    extendCLM M x = pack (trace x/2) (M (realSkew x)) (M (imaginarySkew x)) := by
  change (trace x/2 : ℂ) • identityEnd +
    ((M (realSkew x)).val + Complex.I • ((M (imaginarySkew x)).val : X)) = _
  rw [pack,add_assoc]

private theorem extendCLM_pack (M : A →L[ℝ] A) (c : ℂ) (a b : A) :
    extendCLM M (pack c a b) = pack c (M a) (M b) := by
  rw [extendCLM_value,trace_pack,show c*2/2=c by ring,realSkew_pack,imaginarySkew_pack]

private theorem extendCLM_imaginary (M : A →L[ℝ] A) (x : X) :
    extendCLM M (Complex.I • x) = Complex.I • extendCLM M x := by
  let c := trace x/2
  let a := realSkew x
  let b := imaginarySkew x
  have h : pack c a b = x := pack_identity x
  rw [← h,pack_imaginary,extendCLM_pack,extendCLM_pack,pack_imaginary,map_neg]

private theorem real_scalars_expand (c : ℂ) (x : X) :
    c • x = c.re • x + c.im • (Complex.I • x) := by
  change c • x = (c.re : ℂ) • x + (c.im : ℂ) • (Complex.I • x)
  rw [smul_smul,← add_smul,Complex.re_add_im]

private def extendComplex (M : A →L[ℝ] A) : X →ₗ[ℂ] X where
  toFun := extendCLM M
  map_add' := map_add _
  map_smul' c x := by
    change extendCLM M (c • x) = c • extendCLM M x
    rw [real_scalars_expand c x, map_add, map_smul, map_smul,extendCLM_imaginary,
      ← real_scalars_expand]

private abbrev realModelOp (L : A ≃ₗᵢ[ℝ] A) : A →L[ℝ] A :=
  L.toContinuousLinearEquiv.toContinuousLinearMap

private theorem extension_inverse (L : A ≃ₗᵢ[ℝ] A) (x : X) :
    extendComplex (realModelOp L.symm) (extendComplex (realModelOp L) x) = x := by
  change extendCLM (realModelOp L.symm) (extendCLM (realModelOp L) x) = x
  rw [extendCLM_value (realModelOp L) x,extendCLM_pack]
  change pack (trace x/2) (L.symm (L (realSkew x))) (L.symm (L (imaginarySkew x))) = x
  rw [L.symm_apply_apply,L.symm_apply_apply,pack_identity]

private theorem extension_norm (L : A ≃ₗᵢ[ℝ] A) (x : X) :
    ‖extendComplex (realModelOp L) x‖ = ‖x‖ := by
  change ‖extendCLM (realModelOp L) x‖ = ‖x‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [extendCLM_value,pack_norm_sq,show ‖realModelOp L (realSkew x)‖ = ‖realSkew x‖ from L.norm_map _,
    show ‖realModelOp L (imaginarySkew x)‖ = ‖imaginarySkew x‖ from L.norm_map _]
  exact (pack_norm_sq _ _ _).symm.trans (congrArg (fun y : X => ‖y‖ ^ 2) (pack_identity x))

private def liftEnd (L : A ≃ₗᵢ[ℝ] A) : X ≃ₗᵢ[ℂ] X where
  toLinearEquiv := {
    toLinearMap := extendComplex (realModelOp L)
    invFun := extendComplex (realModelOp L.symm)
    left_inv := extension_inverse L
    right_inv := extension_inverse L.symm }
  norm_map' := extension_norm L

private theorem lift_pack (L : A ≃ₗᵢ[ℝ] A) (c : ℂ) (a b : A) :
    liftEnd L (pack c a b) = pack c (L a) (L b) :=
  extendCLM_pack (realModelOp L) c a b

private theorem lift_symm (L : A ≃ₗᵢ[ℝ] A) : (liftEnd L).symm = liftEnd L.symm := by
  apply LinearIsometryEquiv.ext
  intro x
  rfl

private theorem lift_identity (L : A ≃ₗᵢ[ℝ] A) : liftEnd L identityEnd = identityEnd := by
  have h : pack 1 0 0 = identityEnd := by simp [pack]
  rw [← h,lift_pack,map_zero]

private theorem lift_adjoint_value (L : A ≃ₗᵢ[ℝ] A) (a : A) : liftEnd L a.val = (L a).val := by
  rw [← show pack 0 a 0 = (a.val : X) by simp [pack],lift_pack,map_zero]
  simp [pack]

private theorem lift_trace (L : A ≃ₗᵢ[ℝ] A) (x : X) :
    trace (liftEnd L x) = trace x := by
  rw [← pack_identity x,lift_pack,trace_pack,trace_pack]

private theorem lift_adjoint (L : A ≃ₗᵢ[ℝ] A) (x : X) :
    liftEnd L (adjointEnd x) = adjointEnd (liftEnd L x) := by
  rw [← pack_identity x,pack_adjoint,lift_pack,lift_pack,pack_adjoint,map_neg]

private theorem lift_real_smul (L : A ≃ₗᵢ[ℝ] A) (r : ℝ) (x : X) :
    liftEnd L (r • x) = r • liftEnd L x :=
  map_smul (liftEnd L) (r : ℂ) x

private theorem lift_project (L : A ≃ₗᵢ[ℝ] A) (x : X) :
    liftEnd L (project x) = project (liftEnd L x) := by
  have ht : trace (adjointEnd (liftEnd L x)) = trace (adjointEnd x) :=
    (congrArg trace (lift_adjoint L x).symm).trans (lift_trace L (adjointEnd x))
  simp only [project_formula,map_add,map_sub,map_smul,lift_real_smul,
    lift_trace,lift_identity,lift_adjoint,ht]

private theorem su_iff_fixed_unit (x : X) : OriginalSU2 x ↔ ‖x‖ = 1 ∧ project x = x := by
  refine ⟨actual_su2_is_fixed x,?_⟩
  rintro ⟨hn,hp⟩
  have h := project_gram_and_det x
  rw [hp,hn] at h
  exact (actual_su2_matrix_conditions x).mpr (by simpa using h)

private theorem lift_special_unitary (L : A ≃ₗᵢ[ℝ] A) (x : X) :
    OriginalSU2 (liftEnd L x) ↔ OriginalSU2 x := by
  rw [su_iff_fixed_unit,su_iff_fixed_unit,(liftEnd L).norm_map,← lift_project]
  exact and_congr_right (fun _ => (liftEnd L).injective.eq_iff)

private theorem conjugation_eq_lift (L : A ≃ₗᵢ[ℝ] A) (U : V ≃ₗᵢ[ℂ] V)
    (hA : ∀ a : A, conjugation U.toContinuousLinearEquiv a.val = (L a).val) (x : X) :
    conjugation U.toContinuousLinearEquiv x = liftEnd L x := by
  rw [← pack_identity x,lift_pack]
  simp only [pack,map_add,map_smul,conj_identity,hA]

private theorem liftCLM_eq_extension (L : A ≃ₗᵢ[ℝ] A) :
    (liftEnd L).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ =
      extendCLM (realModelOp L) := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

private theorem extendCLM_smooth : ContDiff ℝ ∞ extendCLM := by
  have hv : ContDiff ℝ ∞ (fun M : A →L[ℝ] A => extensionVariation M) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := A →L[ℝ] A)
      (F := X →L[ℝ] X) (n := (∞ : ℕ∞ω)) extensionVariation
  exact (contDiff_const (c := scalarPart)).add hv

private def readInFrame {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W]
    (e : W ≃ₗᵢ[ℂ] V) (x : ASDAdjoint.FrobeniusEnd W) : X :=
  opEquiv.symm (e.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd W x))

private theorem readInFrame_value {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W]
    (e : W ≃ₗᵢ[ℂ] V) (x : ASDAdjoint.FrobeniusEnd W) :
    readInFrame e x =
      opEquiv.symm (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ASDAdjoint.FrobeniusEnd.toEnd W x).comp
          e.symm.toContinuousLinearEquiv.toContinuousLinearMap)) :=
  congrArg opEquiv.symm (e.conjStarAlgEquiv_apply _)

private theorem compare_frames_at_same_point {M : Type*} (W : M → Type*)
    [∀ p : M, NormedAddCommGroup (W p)] [∀ p : M, InnerProductSpace ℂ (W p)]
    [∀ p : M, CompleteSpace (W p)] {p q : M} (h : q = p)
    (e : W p ≃ₗᵢ[ℂ] V) (f : W q ≃ₗᵢ[ℂ] V) (x : ASDAdjoint.FrobeniusEnd (W p)) :
    conjugation (e.symm.trans (h ▸ f)).toContinuousLinearEquiv (readInFrame e x) =
      readInFrame f (h.symm ▸ x) := by
  subst q
  symm
  exact compare_unitary_frames e f (ASDAdjoint.FrobeniusEnd.toEnd _ x) _ _
    (opEquiv.apply_symm_apply _) (opEquiv.apply_symm_apply _)

private theorem transport_adjoint_value {M : Type*} (W : M → Type*)
    [∀ p : M, NormedAddCommGroup (W p)] [∀ p : M, InnerProductSpace ℂ (W p)]
    [∀ p : M, FiniteDimensional ℂ (W p)] {p q : M} (h : q = p)
    (x : ASDAdjoint.AdjointFiber (W p)) :
    (h.symm ▸ x.val : ASDAdjoint.FrobeniusEnd (W q)) =
      ((h.symm ▸ x : ASDAdjoint.AdjointFiber (W q))).val := by
  subst q
  rfl

private theorem smooth_compact_derivatives {D F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O K : Set D} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {f g : D → F} (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ K, ‖iteratedFDeriv ℝ n f x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ n g x‖ ≤ C := by
  have hC {a : D → F} (ha : ContDiffOn ℝ ∞ a O) : ContinuousOn (iteratedFDeriv ℝ n a) O := by
    apply (ha.continuousOn_iteratedFDerivWithin (by simp) hO.uniqueDiffOn).congr
    intro x hx
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
      (((ha x hx).contDiffAt (hO.mem_nhds hx)).of_le (by simp)) hx).symm
  obtain ⟨Cf,hCf⟩ := hK.exists_bound_of_continuousOn ((hC hf).mono hKO)
  obtain ⟨Cg,hCg⟩ := hK.exists_bound_of_continuousOn ((hC hg).mono hKO)
  refine ⟨max 0 (max Cf Cg),le_max_left _ _,fun x hx => ⟨?_,?_⟩⟩
  · exact (hCf x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hCg x hx).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem the_same_original_orbifold_adjoint_overlap_extends_to_its_actual_end_fibers :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let I : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let removeTrace := fun a : X => a - (((trace a) / 2 : ℂ) • I);
  let A := ASDAdjoint.AdjointModel;
  let project := fun a : X => ((trace a).re / 2) • I + removeTrace (skew a);
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0;
  let SU := fun a : X =>
    (∀ v w : V, inner ℂ (op a v) (op a w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (op a v) (op a w) = twoDet v w;
  let coverRead := fun (C : ASDAdjoint.OrbifoldChart E ν omega)
      (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
      (T : Y (ASDAdjoint.coverPoint ν C.chart z)) =>
    ofOp ((C.unitaryFrame z).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ASDAdjoint.FrobeniusEnd.toEnd _ T).comp
        ((C.unitaryFrame z).symm.toContinuousLinearEquiv.toContinuousLinearMap)));
  ∃ (Lift : (A ≃ₗᵢ[ℝ] A) → X ≃ₗᵢ[ℂ] X),
    (∀ L, Lift L I = I ∧ (∀ x : A, Lift L x.val = (L x).val) ∧
      ∀ x : X, trace (Lift L x) = trace x ∧
        Lift L (adj x) = adj (Lift L x) ∧
        Lift L (project x) = project (Lift L x) ∧ (SU (Lift L x) ↔ SU x)) ∧
    (∀ L, (Lift L).symm = Lift L.symm) ∧
    ∀ (s t : Completion.Surface disk),
      let C := S.atlas.charts s;
      let C' := S.atlas.charts t;
      ∀ (F : ASDAdjoint.OrbifoldTransition E C C'),
        let L := fun z => Lift (F.linear z);
        let Lclm := fun z => (L z).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ;
        let Nclm := fun z => (L z).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ;
        ContDiffOn ℝ ∞ Lclm F.change.source ∧ ContDiffOn ℝ ∞ Nclm F.change.source ∧
        (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
          (q : ASDAdjoint.OffAxisSource (G := G) ν C'.chart)
          (_hz : z.val ∈ F.change.source) (_hq : q.val = F.change z.val)
          (h : ASDAdjoint.coverPoint ν C'.chart q = ASDAdjoint.coverPoint ν C.chart z)
          (T : Y (ASDAdjoint.coverPoint ν C.chart z)),
          L z.val (coverRead C z T) = coverRead C' q (h.symm ▸ T)) ∧
        (∀ (f : Model 4 → X), ContDiffOn ℝ ∞ f F.change.source →
          ContDiffOn ℝ ∞ (fun y => L (F.change.symm y) (f (F.change.symm y))) F.change.target) ∧
        (∀ (g : Model 4 → X), ContDiffOn ℝ ∞ g F.change.target →
          ContDiffOn ℝ ∞ (fun z => (L z).symm (g (F.change z))) F.change.source) ∧
        ∀ (K₀ : Set (Model 4)), IsCompact K₀ → K₀ ⊆ F.change.source →
          ∀ n : ℕ, ∃ Cn ≥ (0 : ℝ), ∀ z ∈ K₀,
            ‖iteratedFDeriv ℝ n Lclm z‖ ≤ Cn ∧ ‖iteratedFDeriv ℝ n Nclm z‖ ≤ Cn
:= by
  classical
  intro K disk ν omega S G M E H _V _X Y
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := ASDSectors.FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := ASDSectors.FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro op₀ ofOp₀ I₀ adj₀ trace₀ skew₀ remove₀ A₀ project₀ twoDet₀ SU₀ coverRead
  refine ⟨liftEnd,?_,lift_symm,?_⟩
  · intro L
    refine ⟨lift_identity L,lift_adjoint_value L,fun x => ⟨lift_trace L x,lift_adjoint L x,?_,?_⟩⟩
    · have hp (y : X) : project₀ y = project y := by
        rw [project_formula]
        rfl
      simpa only [hp] using lift_project L x
    · exact lift_special_unitary L x
  intro s t C C' F L Lclm Nclm
  have hLValue (z : Model 4) : Lclm z = extendCLM (realModelOp (F.linear z)) :=
    liftCLM_eq_extension (F.linear z)
  have hNValue (z : Model 4) : Nclm z = extendCLM (realModelOp (F.linear z).symm) := by
    change (liftEnd (F.linear z)).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ = _
    rw [lift_symm,liftCLM_eq_extension]
  have hL : ContDiffOn ℝ ∞ Lclm F.change.source := by
    exact (extendCLM_smooth.comp_contDiffOn F.linear_smooth).congr (fun z _ => hLValue z)
  have hN : ContDiffOn ℝ ∞ Nclm F.change.source := by
    exact (extendCLM_smooth.comp_contDiffOn F.linear_inverse_smooth).congr (fun z _ => hNValue z)
  refine ⟨hL,hN,?_,?_,?_,?_⟩
  · intro z q hz hq h T
    let e := C.unitaryFrame z
    let f := C'.unitaryFrame q
    let U : V ≃ₗᵢ[ℂ] V := e.symm.trans (h ▸ f)
    have hCompare (x : Y (ASDAdjoint.coverPoint ν C.chart z)) :
        conjugation U.toContinuousLinearEquiv (readInFrame e x) = readInFrame f (h.symm ▸ x) :=
      compare_frames_at_same_point E.Fiber h e f x
    have hAdj (x : A) : conjugation U.toContinuousLinearEquiv x.val = (F.linear z.val x).val := by
      let t₀ := (C.fiberIsometry z).symm x
      let t₁ : ASDAdjoint.Fiber E (ASDAdjoint.coverPoint ν C'.chart q) := h.symm ▸ t₀
      have he : readInFrame e t₀.val = (C.fiberIsometry z t₀).val := by
        apply opEquiv.injective
        rw [readInFrame_value,opEquiv.apply_symm_apply]
        exact (C.frame_conjugation z t₀).symm
      have hf : readInFrame f t₁.val = (C'.fiberIsometry q t₁).val := by
        apply opEquiv.injective
        rw [readInFrame_value,opEquiv.apply_symm_apply]
        exact (C'.frame_conjugation q t₁).symm
      have hL₀ : C.fiberIsometry z t₀ = x := (C.fiberIsometry z).apply_symm_apply x
      have hAct : F.linear z.val (C.fiberIsometry z t₀) = C'.fiberIsometry q t₁ :=
        F.actual_transition z q hz hq h t₀
      have hTrans : (h.symm ▸ t₀.val : Y (ASDAdjoint.coverPoint ν C'.chart q)) = t₁.val :=
        transport_adjoint_value E.Fiber h t₀
      rw [← hL₀, ← he, hCompare, hTrans, hf]
      rw [← hAct, hL₀]
    change liftEnd (F.linear z.val) (coverRead C z T) = coverRead C' q (h.symm ▸ T)
    have h₁ : coverRead C z T = readInFrame e T := (readInFrame_value e T).symm
    have h₂ : coverRead C' q (h.symm ▸ T) = readInFrame f (h.symm ▸ T) :=
      (readInFrame_value f _).symm
    rw [h₁,h₂,← conjugation_eq_lift (F.linear z.val) U hAdj]
    exact hCompare T
  · intro f hf
    have h := (hL.clm_apply hf).comp F.smooth_inverse (fun _ hy => F.change.map_target hy)
    exact h
  · intro g hg
    have h := hg.comp F.smooth (fun _ hz => F.change.map_source hz)
    exact hN.clm_apply h
  · intro K₀ hK₀ hK n
    exact smooth_compact_derivatives F.change.open_source hK₀ hK hL hN n

end KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
