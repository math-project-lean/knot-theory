import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 1750000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
universe u

open scoped Matrix ComplexConjugate
open private conjugate_mem from
  KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
  (original_actual_off_axis_cover_point_is_smooth
    original_actual_cover_adjoint_coefficient_of_smooth_native_section
    original_global_smooth_rank_two_section_with_value
    original_complement_uniformizing_map_smooth_local_inverse
    original_complement_cover_mfderiv_eq_native_coverTangent)
open private V X trace identityEnd adjointEnd adjointReal skewPart removeTracePart
  conjugation conjugation_value conj_identity
  from KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
open private A realSkew imaginarySkew pack trace_pack pack_identity
  extensionVariation tracelessExtension_apply realSkew_pack imaginarySkew_pack
  scalar_orthogonal_to_traceless skew_orthogonal_to_imaginary trace_of_member trace_smul_complex
  readInFrame compare_frames_at_same_point
  from KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition

private abbrev Z := Model 4

private theorem extension_pack (M : A →L[ℝ] A) (c : ℂ) (a b : A) :
    extensionVariation M (pack c a b) = pack 0 (M a) (M b) := by
  change (M (realSkew (pack c a b))).val + Complex.I • ((M (imaginarySkew (pack c a b))).val : X) = _
  rw [realSkew_pack,imaginarySkew_pack]
  simp only [pack,zero_smul,zero_add]

private theorem pack_inner (c d : ℂ) (a b x y : A) :
    inner ℝ (pack c a b) (pack d x y) =
      inner ℝ (c • identityEnd) (d • identityEnd) + inner ℝ a x + inner ℝ b y := by
  have cross₁ := scalar_orthogonal_to_traceless c (x.val : X) (trace_of_member x)
  have cross₂ := scalar_orthogonal_to_traceless c (Complex.I • (y.val : X))
    (by rw [trace_smul_complex,trace_of_member,mul_zero])
  have cross₃ : inner ℝ (a.val : X) (d • identityEnd) = 0 := by
    rw [real_inner_comm]; exact scalar_orthogonal_to_traceless d _ (trace_of_member a)
  have cross₄ : inner ℝ (Complex.I • (b.val : X)) (d • identityEnd) = 0 := by
    rw [real_inner_comm]
    exact scalar_orthogonal_to_traceless d _ (by rw [trace_smul_complex,trace_of_member,mul_zero])
  have cross₅ : inner ℝ (Complex.I • (b.val : X)) (x.val : X) = 0 := by
    rw [real_inner_comm]; exact skew_orthogonal_to_imaginary x b
  have hi : inner ℝ (Complex.I • (b.val : X)) (Complex.I • (y.val : X)) = inner ℝ b y := by
    change inner ℝ (Complex.I • (b.val : X)) (Complex.I • (y.val : X)) =
      inner ℝ (b.val : X) (y.val : X)
    rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_left,inner_smul_right,
      ← mul_assoc,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  change inner ℝ (pack c a b) (pack d x y) =
    inner ℝ (c • identityEnd) (d • identityEnd) + inner ℝ (a.val : X) (x.val : X) + inner ℝ b y
  simp only [pack,inner_add_left,inner_add_right,cross₁,cross₂,cross₃,cross₄,cross₅,
    skew_orthogonal_to_imaginary,hi,add_zero,zero_add]

private theorem extension_skew (M : A →L[ℝ] A)
    (hM : ∀ x y, inner ℝ (M x) y + inner ℝ x (M y) = 0) (T R : X) :
    inner ℝ (extensionVariation M T) R + inner ℝ T (extensionVariation M R) = 0 := by
  conv_lhs =>
    rw [← pack_identity T,← pack_identity R]
  rw [extension_pack,extension_pack,pack_inner,pack_inner]
  simp only [zero_smul,inner_zero_left,inner_zero_right,zero_add]
  linarith [hM (realSkew T) (realSkew R),hM (imaginarySkew T) (imaginarySkew R)]

private def liftedCoefficients (B : Z → Z →L[ℝ] A →L[ℝ] A) (z : Z) : Z →L[ℝ] X →L[ℝ] X :=
  extensionVariation.comp (B z)

private theorem lifted_smooth {U : Set Z} {B : Z → Z →L[ℝ] A →L[ℝ] A}
    (hB : ContDiffOn ℝ ∞ B U) (v : Z) :
    ContDiffOn ℝ ∞ (fun z => liftedCoefficients B z v) U := by
  have hv : ContDiff ℝ ∞ (fun M : A →L[ℝ] A => extensionVariation M) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := A →L[ℝ] A)
      (F := X →L[ℝ] X) (n := (∞ : ℕ∞ω)) extensionVariation
  have hBv : ContDiffOn ℝ ∞ (fun z => B z v) U :=
    hB.clm_apply (contDiffOn_const (c := v))
  exact hv.comp_contDiffOn hBv

open private opEquiv readInFrame_value mulImag from
  KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
open private op op_ofOp op_adjoint op_identity conj_trace conjugation_real_smul from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
open private skew_value remove_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition

private def inFrame {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] (e : W ≃ₗᵢ[ℂ] V) : ASDAdjoint.FrobeniusEnd W ≃ₗ[ℂ] X where
  toFun := readInFrame e
  invFun y := (ASDAdjoint.FrobeniusEnd.operatorEquiv W).symm (e.conjStarAlgEquiv.symm (opEquiv y))
  left_inv x := by
    let h := ASDAdjoint.FrobeniusEnd.operatorEquiv W
    change h.symm (e.conjStarAlgEquiv.symm (opEquiv
      (opEquiv.symm (e.conjStarAlgEquiv (h x))))) = x
    rw [opEquiv.apply_symm_apply,e.conjStarAlgEquiv.symm_apply_apply,h.symm_apply_apply]
  right_inv y := by
    let h := ASDAdjoint.FrobeniusEnd.operatorEquiv W
    change opEquiv.symm (e.conjStarAlgEquiv (h
      (h.symm (e.conjStarAlgEquiv.symm (opEquiv y))))) = y
    rw [h.apply_symm_apply,e.conjStarAlgEquiv.apply_symm_apply,opEquiv.symm_apply_apply]
  map_add' x y := by
    let h := ASDAdjoint.FrobeniusEnd.operatorEquiv W
    change opEquiv.symm (e.conjStarAlgEquiv (h (x+y))) =
      opEquiv.symm (e.conjStarAlgEquiv (h x)) + opEquiv.symm (e.conjStarAlgEquiv (h y))
    rw [map_add,map_add,map_add]
  map_smul' c x := by
    let h := ASDAdjoint.FrobeniusEnd.operatorEquiv W
    change opEquiv.symm (e.conjStarAlgEquiv (h (c • x))) =
      c • opEquiv.symm (e.conjStarAlgEquiv (h x))
    rw [map_smul,map_smul,map_smul]

private theorem inFrame_eq_read {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] (e : W ≃ₗᵢ[ℂ] V) (x : ASDAdjoint.FrobeniusEnd W) :
    inFrame e x = readInFrame e x := rfl

private theorem inFrame_operator {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] (e : W ≃ₗᵢ[ℂ] V) (x : ASDAdjoint.FrobeniusEnd W) :
    op (inFrame e x) = e.conjStarAlgEquiv (ASDAdjoint.FrobeniusEnd.toEnd W x) := by
  rw [inFrame_eq_read]
  exact opEquiv.apply_symm_apply _

open private compare_unitary_frames from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge

private theorem inFrame_change {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] (e f : W ≃ₗᵢ[ℂ] V) (x : ASDAdjoint.FrobeniusEnd W) :
    conjugation (e.symm.trans f).toContinuousLinearEquiv (inFrame e x) = inFrame f x := by
  symm
  exact compare_unitary_frames e f (ASDAdjoint.FrobeniusEnd.toEnd W x) _ _
    (inFrame_operator e x) (inFrame_operator f x)

private def scalarLine : ℂ →L[ℝ] X :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight identityEnd).restrictScalars ℝ

private def fiberOne {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] : ASDAdjoint.FrobeniusEnd W :=
  (ASDAdjoint.FrobeniusEnd.operatorEquiv W).symm (ContinuousLinearMap.id ℂ W)

private theorem inFrame_one {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] (e : W ≃ₗᵢ[ℂ] V) :
    inFrame e (fiberOne (W := W)) = identityEnd := by
  apply opEquiv.injective
  change op (inFrame e _) = op identityEnd
  unfold fiberOne
  rw [inFrame_operator,show ASDAdjoint.FrobeniusEnd.toEnd W
      ((ASDAdjoint.FrobeniusEnd.operatorEquiv W).symm (ContinuousLinearMap.id ℂ W)) =
        ContinuousLinearMap.id ℂ W from (ASDAdjoint.FrobeniusEnd.operatorEquiv W).apply_symm_apply _,
      op_identity]
  exact map_one e.conjStarAlgEquiv

private theorem conjugation_respects_adjoint (e : V ≃ₗᵢ[ℂ] V) (x : X) :
    adjointEnd (conjugation e.toContinuousLinearEquiv x) =
      conjugation e.toContinuousLinearEquiv (adjointEnd x) := by
  apply opEquiv.injective
  have hval (t : X) : op (conjugation e.toContinuousLinearEquiv t) =
      e.conjStarAlgEquiv (op t) := by
    rw [conjugation_value,op_ofOp,e.conjStarAlgEquiv_apply]
    rfl
  rw [show opEquiv (adjointEnd (conjugation e.toContinuousLinearEquiv x)) =
      op (adjointEnd (conjugation e.toContinuousLinearEquiv x)) from rfl,
    show opEquiv (conjugation e.toContinuousLinearEquiv (adjointEnd x)) =
      op (conjugation e.toContinuousLinearEquiv (adjointEnd x)) from rfl,
    op_adjoint,hval,hval,op_adjoint]
  simpa only [ContinuousLinearMap.star_eq_adjoint] using (map_star e.conjStarAlgEquiv (op x)).symm

private theorem conjugation_respects_skew (e : V ≃ₗᵢ[ℂ] V) (x : X) :
    skewPart (conjugation e.toContinuousLinearEquiv x) =
      conjugation e.toContinuousLinearEquiv (skewPart x) := by
  rw [skew_value,skew_value,conjugation_respects_adjoint,conjugation_real_smul,map_sub]

private theorem conjugation_respects_traceless (e : V ≃ₗᵢ[ℂ] V) (x : X) :
    removeTracePart (conjugation e.toContinuousLinearEquiv x) =
      conjugation e.toContinuousLinearEquiv (removeTracePart x) := by
  rw [remove_value,remove_value,conj_trace,map_sub,map_smul,conj_identity]

private theorem conjugation_respects_real (e : V ≃ₗᵢ[ℂ] V) (x : X) :
    (realSkew (conjugation e.toContinuousLinearEquiv x)).val =
      conjugation e.toContinuousLinearEquiv (realSkew x).val := by
  change skewPart (removeTracePart (conjugation e.toContinuousLinearEquiv x)) =
    conjugation e.toContinuousLinearEquiv (skewPart (removeTracePart x))
  rw [conjugation_respects_traceless,conjugation_respects_skew]

private theorem conjugation_respects_imag (e : V ≃ₗᵢ[ℂ] V) (x : X) :
    (imaginarySkew (conjugation e.toContinuousLinearEquiv x)).val =
      conjugation e.toContinuousLinearEquiv (imaginarySkew x).val := by
  change skewPart ((-Complex.I) • removeTracePart (conjugation e.toContinuousLinearEquiv x)) =
    conjugation e.toContinuousLinearEquiv (skewPart ((-Complex.I) • removeTracePart x))
  rw [conjugation_respects_traceless,← map_smul,conjugation_respects_skew]

private theorem split_read {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] (e f : W ≃ₗᵢ[ℂ] V) (F : X → X)
    (hF : ∀ (U : V ≃ₗᵢ[ℂ] V) (x : X),
      F (conjugation U.toContinuousLinearEquiv x) = conjugation U.toContinuousLinearEquiv (F x))
    (t : ASDAdjoint.FrobeniusEnd W) :
    inFrame f ((inFrame e).symm (F (inFrame e t))) = F (inFrame f t) := by
  have h := inFrame_change e f
  rw [← h,LinearEquiv.apply_symm_apply,← hF,h]

private theorem inFrame_maps_adjoint {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] (e : W ≃ₗᵢ[ℂ] V)
    (x : ASDAdjoint.FrobeniusEnd W) :
    inFrame e x ∈ ASDAdjoint.adjointSubmodule V ↔ x ∈ ASDAdjoint.adjointSubmodule W := by
  constructor
  · intro h
    let a : ASDAdjoint.AdjointFiber V := ⟨inFrame e x,h⟩
    have ha := conjugate_mem e.symm a
    have hv : e.symm.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V a) =
        ASDAdjoint.FrobeniusEnd.toEnd W x := by
      change e.symm.conjStarAlgEquiv (op (inFrame e x)) = _
      rw [inFrame_operator]
      exact e.conjStarAlgEquiv.symm_apply_apply _
    change ASDAdjoint.FrobeniusEnd.toEnd W x ∈ ASDAdjoint.adjointSubmodule W
    rw [← hv]
    exact ha
  · intro h
    let a : ASDAdjoint.AdjointFiber W := ⟨x,h⟩
    have ha := conjugate_mem e a
    have hv : e.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd W a) =
        ASDAdjoint.FrobeniusEnd.toEnd V (inFrame e x) := (inFrame_operator e x).symm
    change ASDAdjoint.FrobeniusEnd.toEnd V (inFrame e x) ∈ ASDAdjoint.adjointSubmodule V
    rw [← hv]
    exact ha

open private originalNativeEndCovariantDerivative_adjointValue
  originalEnd_sectionSmooth_of_itsActualRealHom originalNativeEndCovariantDerivative_product from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private same_end_tensor_restricts_smoothly_to_adjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

private theorem cover_chain_rule {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (g : ASDGeometry.Complement G → F), ContMDiff (𝓡 4) 𝓘(ℝ,F) ∞ g →
    ∀ (f : Z → F),
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C, f z.val = g (ASDAdjoint.coverPoint ν C z)) →
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C) (v : Z),
      ContDiffAt ℝ ∞ f z.val ∧
      fderiv ℝ f z.val v = mvfderiv (𝓡 4) g (ASDAdjoint.coverPoint ν C z)
        (ASDAdjoint.coverTangent ν C z v) := by
  classical
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g hg f hf z v
  let O : TopologicalSpace.Opens Z :=
    ⟨ASDAdjoint.OffAxisSource (G := G) ν C,KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_off_axis_source_isOpen G ν C⟩
  let q := ASDAdjoint.coverPoint ν C z
  let e (w : Z) : ASDGeometry.Complement G :=
    if hw : w ∈ O then ASDAdjoint.coverPoint ν C ⟨w,hw⟩ else q
  have hval (w : O) : e w.val = ASDAdjoint.coverPoint ν C w := by
    unfold e
    rw [dite_eq_left w.property]
    rfl
  have hz : e z.val = q := hval z
  have he : ContMDiffAt 𝓘(ℝ,Z) (𝓡 4) ∞ e z.val := by
    apply (contMDiffAt_subtype_iff (x := (show O from z))).mp
    rw [show (fun w : O => e w.val) = (fun w => ASDAdjoint.coverPoint ν C w) from funext hval]
    exact (original_actual_off_axis_cover_point_is_smooth G ν C).contMDiffAt
  have hE : (Subtype.val ∘ e : Z → Completion.Ambient disk) =ᶠ[𝓝 z.val]
      ASDGeometry.uniformizingMap G ν C := by
    filter_upwards [O.isOpen.mem_nhds z.property] with w hw
    exact congrArg Subtype.val (hval ⟨w,hw⟩)
  have hfg : f =ᶠ[𝓝 z.val] g ∘ e := by
    filter_upwards [O.isOpen.mem_nhds z.property] with w hw
    exact (hf ⟨w,hw⟩).trans (congrArg g (hval ⟨w,hw⟩)).symm
  have hder := original_complement_cover_mfderiv_eq_native_coverTangent G ν C z e he hE v
  have hge := hg.contMDiffAt.comp z.val he
  refine ⟨hge.contDiffAt.congr_of_eventuallyEq hfg,?_⟩
  rw [hfg.fderiv_eq]
  have hd := mvfderiv_comp_apply z.val (hg.contMDiffAt.mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp)) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
  have hq (w : Z) :
      mvfderiv (𝓡 4) g (e z.val) w = mvfderiv (𝓡 4) g q w :=
    congrArg (fun p : ASDGeometry.Complement G => mvfderiv (𝓡 4) g p w) hz
  rw [hder,hq] at hd
  rw [mvfderiv_eq_fderiv] at hd
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using hd

private theorem original_adjoint_part_smooth {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega)
    (T : ASDWeightedGauge.EndSection S.bundle)
    (hT : ASDWeightedGauge.SmoothEndSection S.bundle S.endGeometry T)
    (hMem : ∀ q, T q ∈ ASDAdjoint.adjointSubmodule (S.bundle.Fiber q)) :
    ASDAdjoint.SmoothSection S.bundle S.adjoint (fun q => ⟨T q,hMem q⟩) := by
  let E := S.bundle
  let H := S.endGeometry
  let J := S.adjoint
  let G := S.completion
  let P := ASDGeometry.Complement G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let a : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) 0 :=
    fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (T q)
  have ha : CovariantSobolev.SmoothTensor X a := by
    apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H a).mpr
    intro W _ _ _
    exact hT.contMDiffOn
  have hmem (q : P) (args : Fin 0 → TangentSpace (𝓡 4) q) :
      a q args ∈ ASDAdjoint.adjointSubmodule (E.Fiber q) := hMem q
  have hb := (same_end_tensor_restricts_smoothly_to_adjoint S 0 a ha hmem).1
  apply contMDiffOn_univ.mp
  exact AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J _ hb Set.univ isOpen_univ
    Fin.elim0 (fun j => Fin.elim0 j)

private theorem native_end_complex_leibniz {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    ∀ (g : M → ℂ) (T : ASDWeightedGauge.EndSection E),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ g →
      ASDWeightedGauge.SmoothEndSection E H T →
      ASDWeightedGauge.SmoothEndSection E H (fun p => g p • T p) →
      ∀ (q : M) (v : TangentSpace (𝓡 4) q),
        S.nativeEnd.val (fun p => g p • T p) q v =
          g q • S.nativeEnd.val T q v + mvfderiv (𝓡 4) g q v • T q := by
  intro G M E H
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro g T hg hT hgT q v
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨s,hs,hsw⟩ := original_global_smooth_rank_two_section_with_value E q w
  let Ts := fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (T p) (s p)
  have hTs : ASDConfiguration.SmoothSection E Ts :=
    (H.inclusion_smooth.comp hT).clm_bundle_apply hs
  let Aref := S.reference.val.val
  have h := S.reference.property.1 g Ts hg hTs q v
  have hSc : (fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (g p • T p) (s p)) =
      fun p => g p • Ts p := rfl
  rw [← hsw]
  change ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val (fun p => g p • T p) q v) (s q) =
    g q • ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val T q v) (s q) +
      mvfderiv (𝓡 4) g q v • Ts q
  rw [S.nativeEnd.property.2 _ s hgT hs q v,S.nativeEnd.property.2 T s hT hs q v,hSc,h]
  change g q • Aref Ts q v + mvfderiv (𝓡 4) g q v • Ts q -
    g q • ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (Aref s q v) =
    g q • (Aref Ts q v - ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (Aref s q v)) +
      mvfderiv (𝓡 4) g q v • Ts q
  rw [smul_sub]
  abel

private theorem native_end_one_parallel {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (I₀ : ASDWeightedGauge.EndSection E)
      (hI : ∀ q, ASDAdjoint.FrobeniusEnd.toEnd _ (I₀ q) = ContinuousLinearMap.id ℂ (E.Fiber q)),
      ASDWeightedGauge.SmoothEndSection E S.endGeometry I₀ →
      ∀ q (v : TangentSpace (𝓡 4) q), S.nativeEnd.val I₀ q v = 0 := by
  intro G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro I₀ hI hSm q v
  apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨s,hs,hsw⟩ := original_global_smooth_rank_two_section_with_value E q w
  have hh : (fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (I₀ p) (s p)) = s := by
    funext p
    rw [hI]
    rfl
  rw [← hsw]
  change ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val I₀ q v) (s q) = 0
  rw [S.nativeEnd.property.2 _ s hSm hs q v,hh,hI]
  exact sub_self _



private theorem combine_native_slots (B : A →L[ℝ] A) (c dc : ℂ) (s t ds dt : A) :
    dc • identityEnd + ds.val + Complex.I • (dt.val : X) + extensionVariation B (pack c s t) =
      pack dc (ds + B s) (dt + B t) := by
  rw [extension_pack]
  simp only [pack,zero_smul,zero_add,Submodule.coe_add,smul_add]
  abel


private theorem frame_decomposes_native_value {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
    (e : W ≃ₗᵢ[ℂ] V) (t : ASDAdjoint.FrobeniusEnd W) :
    t = (trace (inFrame e t) / 2 : ℂ) • fiberOne +
      (inFrame e).symm (realSkew (inFrame e t)).val +
      Complex.I • (inFrame e).symm (imaginarySkew (inFrame e t)).val := by
  let f := inFrame e
  apply f.injective
  have h₀ : f ((trace (f t) / 2 : ℂ) • fiberOne) =
      (trace (f t) / 2 : ℂ) • identityEnd :=
    (f.map_smul _ _).trans (congrArg ((trace (f t) / 2 : ℂ) • ·) (inFrame_one e))
  have h₁ := f.apply_symm_apply (realSkew (f t)).val
  have h₂ : f (Complex.I • f.symm (imaginarySkew (f t)).val) =
      Complex.I • ((imaginarySkew (f t)).val : X) :=
    (f.map_smul _ _).trans (congrArg (Complex.I • ·) (f.apply_symm_apply _))
  exact (pack_identity (f t)).symm.trans (by
    rw [f.map_add,f.map_add,h₀,h₁,h₂]
    rfl)

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 1024 in
set_option synthInstance.maxHeartbeats 50000 in
set_option maxHeartbeats 1250000 in
private theorem native_frobenius_section_split {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let M := ASDGeometry.Complement G
    let E := S.bundle
    let H := S.endGeometry
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := ASDSectors.FramedSU2Bundle.normedFiber E
    letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.hermitianFiber E
    letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := ASDSectors.FramedSU2Bundle.realNormedFiber E
    letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.scalarTower E
    letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
    letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
    ∀ (T : ASDWeightedGauge.EndSection E), ASDWeightedGauge.SmoothEndSection E H T →
    ∃ (c : M → ℂ) (σ τ : ASDAdjoint.Section E),
      let I₀ : ASDWeightedGauge.EndSection E := fun _ => fiberOne
      let T₀ : ASDWeightedGauge.EndSection E := fun q => c q • I₀ q
      let E₁ : ASDWeightedGauge.EndSection E := fun q => (σ q).val
      let E₂ : ASDWeightedGauge.EndSection E := fun q => (τ q).val
      let E₂I : ASDWeightedGauge.EndSection E := fun q => Complex.I • E₂ q
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ c ∧
      ASDAdjoint.SmoothSection E J σ ∧ ASDAdjoint.SmoothSection E J τ ∧
      ASDWeightedGauge.SmoothEndSection E H I₀ ∧ ASDWeightedGauge.SmoothEndSection E H T₀ ∧
      ASDWeightedGauge.SmoothEndSection E H E₁ ∧ ASDWeightedGauge.SmoothEndSection E H E₂ ∧
      ASDWeightedGauge.SmoothEndSection E H E₂I ∧
      T = T₀ + E₁ + E₂I := by
  classical
  intro G M E H J
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := ASDSectors.FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := ASDSectors.FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let Y := ASDWeightedGauge.EndFiber E
  let Ad := ASDAdjoint.AdjointModel
  let op := ASDAdjoint.FrobeniusEnd.toEnd V
  intro T hT
  let frame (a : M) := trivializationAt X Y a
  have self (q : M) : q ∈ (frame q).baseSet := mem_baseSet_trivializationAt X Y q
  let e (q : M) := H.unitaryFrame q q (self q)
  let read (a q : M) (h : q ∈ (frame a).baseSet) := inFrame (H.unitaryFrame a q h)
  have read_chart (a q : M) (h : q ∈ (frame a).baseSet) (t : Y q) :
      (frame a ⟨q,t⟩).2 = read a q h t := by
    apply opEquiv.injective
    rw [← (frame a).continuousLinearMapAt_apply_of_mem ℝ h]
    rw [← congrFun ((frame a).coe_continuousLinearEquivAt_eq (R := ℝ) h) t]
    refine (H.frame_conjugation a q h t).trans ?_
    let u := H.unitaryFrame a q h
    exact ((inFrame_operator u t).trans (u.conjStarAlgEquiv_apply
      (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) t))).symm
  let center (q : M) : X := inFrame (e q) (T q)
  let c (q : M) : ℂ := trace (center q) / 2
  let descend (F : X → X) (q : M) : Y q := (inFrame (e q)).symm (F (center q))
  have split_smooth (F : X → X) (hF : ContDiff ℝ ∞ F)
      (hEq : ∀ (u : V ≃ₗᵢ[ℂ] V) (x : X),
        F (conjugation u.toContinuousLinearEquiv x) = conjugation u.toContinuousLinearEquiv (F x)) :
      ASDWeightedGauge.SmoothEndSection E H (descend F) := by
    intro q
    have ht := ((frame q).contMDiffAt_section_iff (self q)).mp (hT q)
    apply ((frame q).contMDiffAt_section_iff (self q)).mpr
    apply (hF.comp_contMDiffAt ht).congr_of_eventuallyEq
    filter_upwards [(frame q).open_baseSet.mem_nhds (self q)] with x hx
    change (frame q ⟨x,descend F x⟩).2 = F ((frame q ⟨x,T x⟩).2)
    exact (read_chart q x hx _).trans
      ((split_read (e x) (H.unitaryFrame q x hx) F hEq (T x)).trans
        (congrArg F (read_chart q x hx (T x)).symm))
  have hcRead (q : M) (g : E.Fiber q ≃ₗᵢ[ℂ] V) : trace (inFrame g (T q)) / 2 = c q := by
    have hr : conjugation ((e q).symm.trans g).toContinuousLinearEquiv (center q) = inFrame g (T q) :=
      inFrame_change (e q) g (T q)
    exact congrArg (fun x : ℂ => x / 2)
      ((congrArg trace hr).symm.trans (conj_trace ((e q).symm.trans g).toContinuousLinearEquiv (center q)))
  have hc : ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ c := by
    intro q
    have ht := ((frame q).contMDiffAt_section_iff (self q)).mp (hT q)
    have hM : ContDiff ℝ ∞ (fun x : X => trace x / 2) :=
      trace.toContinuousLinearMap.contDiff.div_const 2
    apply (hM.comp_contMDiffAt ht).congr_of_eventuallyEq
    filter_upwards [(frame q).open_baseSet.mem_nhds (self q)] with x hx
    change c x = trace ((frame q ⟨x,T x⟩).2) / 2
    exact (hcRead x (H.unitaryFrame q x hx)).symm.trans
      (congrArg (fun t : X => trace t / 2) (read_chart q x hx (T x)).symm)
  let sub : Ad →L[ℝ] X := (ASDAdjoint.adjointSubmodule V).subtypeL
  let F₁ := sub.comp realSkew.toContinuousLinearMap
  let F₂ := sub.comp imaginarySkew.toContinuousLinearMap
  let E₁ : ASDWeightedGauge.EndSection E := descend F₁
  let E₂ : ASDWeightedGauge.EndSection E := descend F₂
  let E₂I : ASDWeightedGauge.EndSection E := fun q => Complex.I • E₂ q
  have hE₁ : ASDWeightedGauge.SmoothEndSection E H E₁ :=
    split_smooth F₁ F₁.contDiff conjugation_respects_real
  have hE₂ : ASDWeightedGauge.SmoothEndSection E H E₂ :=
    split_smooth F₂ F₂.contDiff conjugation_respects_imag
  have hE₂I : ASDWeightedGauge.SmoothEndSection E H E₂I := by
    intro q
    have hq := self q
    have ht := ((frame q).contMDiffAt_section_iff hq).mp (hE₂ q)
    apply ((frame q).contMDiffAt_section_iff hq).mpr
    apply (mulImag.contDiff.comp_contMDiffAt ht).congr_of_eventuallyEq
    filter_upwards [(frame q).open_baseSet.mem_nhds hq] with x hx
    change (frame q ⟨x,Complex.I • E₂ x⟩).2 = Complex.I • (frame q ⟨x,E₂ x⟩).2
    exact (read_chart q x hx _).trans
      (((read q x hx).map_smul Complex.I (E₂ x)).trans
        (congrArg (Complex.I • ·) (read_chart q x hx (E₂ x)).symm))
  have hmem₁ (q : M) : E₁ q ∈ ASDAdjoint.adjointSubmodule (E.Fiber q) := by
    apply (inFrame_maps_adjoint (e q) (E₁ q)).mp
    exact (congrArg (fun x : X => x ∈ ASDAdjoint.adjointSubmodule V)
      ((inFrame (e q)).apply_symm_apply (F₁ (center q)))).mpr (realSkew (center q)).property
  have hmem₂ (q : M) : E₂ q ∈ ASDAdjoint.adjointSubmodule (E.Fiber q) := by
    apply (inFrame_maps_adjoint (e q) (E₂ q)).mp
    exact (congrArg (fun x : X => x ∈ ASDAdjoint.adjointSubmodule V)
      ((inFrame (e q)).apply_symm_apply (F₂ (center q)))).mpr (imaginarySkew (center q)).property
  let σ : ASDAdjoint.Section E := fun q => ⟨E₁ q,hmem₁ q⟩
  let τ : ASDAdjoint.Section E := fun q => ⟨E₂ q,hmem₂ q⟩
  have hσ := original_adjoint_part_smooth S E₁ hE₁ hmem₁
  have hτ := original_adjoint_part_smooth S E₂ hE₂ hmem₂
  let I₀ : ASDWeightedGauge.EndSection E := fun _ => fiberOne
  let T₀ : ASDWeightedGauge.EndSection E := fun q => c q • I₀ q
  have hI₀ : ASDWeightedGauge.SmoothEndSection E H I₀ := by
    intro q
    apply ((frame q).contMDiffAt_section_iff (self q)).mpr
    apply (contMDiffAt_const (c := (identityEnd : X))).congr_of_eventuallyEq
    filter_upwards [(frame q).open_baseSet.mem_nhds (self q)] with x hx
    change (frame q ⟨x,I₀ x⟩).2 = identityEnd
    exact (read_chart q x hx (I₀ x)).trans (inFrame_one (H.unitaryFrame q x hx))
  have hT₀ : ASDWeightedGauge.SmoothEndSection E H T₀ := by
    intro q
    apply ((frame q).contMDiffAt_section_iff (self q)).mpr
    apply (scalarLine.contDiff.comp_contMDiffAt hc.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [(frame q).open_baseSet.mem_nhds (self q)] with x hx
    change (frame q ⟨x,T₀ x⟩).2 = c x • identityEnd
    let f := inFrame (H.unitaryFrame q x hx)
    exact (read_chart q x hx (T₀ x)).trans
      ((f.map_smul (c x) (I₀ x)).trans (congrArg (c x • ·) (inFrame_one (H.unitaryFrame q x hx))))
  have hTsplit : T = T₀ + E₁ + E₂I := by
    funext q
    exact frame_decomposes_native_value (e q) (T q)
  exact ⟨c,σ,τ,hc,hσ,hτ,hI₀,hT₀,hE₁,hE₂,hE₂I,hTsplit⟩


set_option maxHeartbeats 650000 in
theorem the_native_frobenius_connection_extends_from_the_same_actual_cover_adjoint_coefficients :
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
  let Z := Model 4;
  let Ad := ASDAdjoint.AdjointModel;
  let J := S.adjoint;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let Aref := S.reference.val.val;
  let D := S.nativeAdjoint;
  let DE := S.nativeEnd;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let one : X := ofOp (ContinuousLinearMap.id ℂ V);
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    letI : ∀ z : Z, Decidable (z ∈ U₀) := fun _ => Classical.propDecidable _;
    let fiberRead := fun (z : U₀) (t : Y (ASDAdjoint.coverPoint ν C.chart z)) =>
      let q := ASDAdjoint.coverPoint ν C.chart z;
      let e := C.unitaryFrame z;
      ofOp (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) t).comp
          e.symm.toContinuousLinearEquiv.toContinuousLinearMap));
    ∀ B : Z → Z →L[ℝ] Ad →L[ℝ] Ad,
      ASDAdjoint.CoverConnectionCondition E C J Aref D B →
      ∃ BEnd : Z → Z →L[ℝ] X →L[ℝ] X,
        (∀ v : Z, ContDiffOn ℝ ∞
          (fun z => (BEnd z v : ASDWeightedGauge.EndModel →L[ℝ] ASDWeightedGauge.EndModel)) U) ∧
        (∀ z ∈ U, ∀ v : Z, ∀ t : ℂ, BEnd z v (t • one) = 0) ∧
        (∀ z ∈ U, ∀ (v : Z) (T : Ad),
          BEnd z v T.val = (B z v T).val ∧
          BEnd z v (Complex.I • (T.val : X)) = Complex.I • ((B z v T).val : X)) ∧
        (∀ z ∈ U, ∀ (v : Z) (T R : X),
          inner ℝ (BEnd z v T) R + inner ℝ T (BEnd z v R) = 0) ∧
        ∀ T : ASDWeightedGauge.EndSection E,
          ASDWeightedGauge.SmoothEndSection E H T →
          let f : Z → X := fun z => if hz : z ∈ U₀ then
            fiberRead ⟨z,hz⟩ (T (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)) else 0;
          ContDiffOn ℝ ∞ f U₀ ∧
          ∀ (z : U₀) (v : Z),
            fderiv ℝ f z.val v + BEnd z.val v (f z.val) =
              fiberRead z (DE.val T (ASDAdjoint.coverPoint ν C.chart z)
                (ASDAdjoint.coverTangent ν C.chart z v))
:= by
  classical
  intro K disk ν omega S G M E H V X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := ASDSectors.FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := ASDSectors.FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro Z Ad J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro Aref D DE op ofOp one s C U U₀ fiberRead B hB
  refine ⟨liftedCoefficients B,lifted_smooth hB.1,?_,?_,?_,?_⟩
  · intro z hz v t
    have ht : t • one = pack t 0 0 := by
      change t • identityEnd = pack t 0 0
      simp only [pack,Submodule.coe_zero,smul_zero,add_zero]
    change extensionVariation (B z v) (t • one) = 0
    rw [ht,extension_pack]
    simp [pack]
  · intro z hz v T
    have hT : pack 0 T 0 = T.val := by simp [pack]
    have hIT : pack 0 0 T = Complex.I • (T.val : X) := by simp [pack]
    change extensionVariation (B z v) T.val = (B z v T).val ∧
      extensionVariation (B z v) (Complex.I • (T.val : X)) = Complex.I • ((B z v T).val : X)
    constructor
    · rw [← hT,extension_pack,map_zero]
      exact (show pack 0 (B z v T) 0 = (B z v T).val by simp only
        [pack,zero_smul,zero_add,Submodule.coe_zero,smul_zero,add_zero])
    · rw [← hIT,extension_pack,map_zero]
      exact (show pack 0 0 (B z v T) = Complex.I • ((B z v T).val : X) by simp only
        [pack,zero_smul,Submodule.coe_zero,zero_add])
  · intro z hz v T R
    exact extension_skew (B z v) (hB.2.1 z hz v) T R
  intro T hT
  obtain ⟨c,σ,τ,hc,hσ,hτ,hI₀,hT₀,hE₁,hE₂,hE₂I,hTsplit⟩ := native_frobenius_section_split S T hT
  let I₀ : ASDWeightedGauge.EndSection E := fun _ => fiberOne
  let T₀ : ASDWeightedGauge.EndSection E := fun q => c q • I₀ q
  let E₁ : ASDWeightedGauge.EndSection E := fun q => (σ q).val
  let E₂ : ASDWeightedGauge.EndSection E := fun q => (τ q).val
  let E₂I : ASDWeightedGauge.EndSection E := fun q => Complex.I • E₂ q
  let sub : Ad →L[ℝ] X := (ASDAdjoint.adjointSubmodule V).subtypeL
  have hTsum : ASDWeightedGauge.SmoothEndSection E H (T₀ + E₁) := hT₀.add_section hE₁
  let cf (z : Z) : ℂ := if hz : z ∈ U₀ then c (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩) else 0
  let sf := ASDAdjoint.localLift E C σ
  let tf := ASDAdjoint.localLift E C τ
  let f : Z → X := fun z => if hz : z ∈ U₀ then
    fiberRead ⟨z,hz⟩ (T (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)) else 0
  change ContDiffOn ℝ ∞ f U₀ ∧ _
  have hFR (z : U₀) (t : Y (ASDAdjoint.coverPoint ν C.chart z)) :
      fiberRead z t = inFrame (C.unitaryFrame z) t :=
    ((inFrame_eq_read (C.unitaryFrame z) t).trans (readInFrame_value (C.unitaryFrame z) t)).symm
  have haRead (z : U₀) (t : ASDAdjoint.Fiber E (ASDAdjoint.coverPoint ν C.chart z)) :
      inFrame (C.unitaryFrame z) t.val = (C.fiberIsometry z t).val := by
    apply opEquiv.injective
    let u := C.unitaryFrame z
    exact ((inFrame_operator u t.val).trans
      (u.conjStarAlgEquiv_apply (ASDAdjoint.AdjointFiber.toEnd _ t))).trans
        (C.frame_conjugation z t).symm
  have hloc (η : ASDAdjoint.Section E) (z : U₀) :
      ASDAdjoint.localLift E C η z.val = C.fiberIsometry z (η (ASDAdjoint.coverPoint ν C.chart z)) := by
    unfold ASDAdjoint.localLift
    rw [dite_eq_left z.property]
  have hcf (z : U₀) : cf z.val = c (ASDAdjoint.coverPoint ν C.chart z) := by
    unfold cf
    rw [dite_eq_left z.property]
  have hf (z : U₀) : f z.val = pack (cf z.val) (sf z.val) (tf z.val) := by
    let q := ASDAdjoint.coverPoint ν C.chart z
    let g := inFrame (C.unitaryFrame z)
    have hF : f z.val = g (T q) := by
      have hz : z.val ∈ U₀ := z.property
      unfold f
      rw [dite_eq_left hz]
      exact hFR z _
    have hParts : T q = (T₀ q + E₁ q) + E₂I q := congrFun hTsplit q
    have hi : g (I₀ q) = identityEnd := inFrame_one (C.unitaryFrame z)
    have hσread : g (E₁ q) = (sf z.val).val :=
      (haRead z (σ q)).trans (congrArg (fun a : Ad => a.val) (hloc σ z).symm)
    have hτread : g (E₂ q) = (tf z.val).val :=
      (haRead z (τ q)).trans (congrArg (fun a : Ad => a.val) (hloc τ z).symm)
    have h₀ : g (T₀ q) = cf z.val • identityEnd :=
      (g.map_smul (c q) (I₀ q)).trans
        (congrArg₂ (fun (c : ℂ) (x : X) => c • x) (hcf z).symm hi)
    have h₂ : g (E₂I q) = Complex.I • ((tf z.val).val : X) :=
      (g.map_smul Complex.I (E₂ q)).trans (congrArg (Complex.I • ·) hτread)
    calc
      _ = g (T q) := hF
      _ = g ((T₀ q + E₁ q) + E₂I q) := congrArg g hParts
      _ = g (T₀ q) + g (E₁ q) + g (E₂I q) :=
        (g.map_add _ _).trans (congrArg (· + g (E₂I q)) (g.map_add _ _))
      _ = _ := by
        rw [h₀,hσread,h₂]; rfl
  have hlad (η : ASDAdjoint.Section E) (hη : ASDAdjoint.SmoothSection E J η) (z : U₀) :
      ContDiffAt ℝ ∞ (ASDAdjoint.localLift E C η) z.val := by
    let O : TopologicalSpace.Opens Z := ⟨U₀,C.offAxis_open⟩
    apply ContMDiffAt.contDiffAt
    apply (contMDiffAt_subtype_iff (x := (show O from z))).mp
    rw [show (fun w : O => ASDAdjoint.localLift E C η w.val) =
      (fun w : O => C.fiberIsometry w (η (ASDAdjoint.coverPoint ν C.chart w))) from funext (hloc η)]
    exact (original_actual_cover_adjoint_coefficient_of_smooth_native_section E J C η hη).contMDiffAt
  let sc : ℂ →L[ℝ] X := ((ContinuousLinearMap.id ℂ ℂ).smulRight identityEnd).restrictScalars ℝ
  let im : Ad →L[ℝ] X := mulImag.comp sub
  let F (z : Z) : X := sc (cf z) + sub (sf z) + im (tf z)
  have hfGerm (z : U₀) : f =ᶠ[𝓝 z.val] F := by
    filter_upwards [C.offAxis_open.mem_nhds z.property] with w hw
    exact hf ⟨w,hw⟩
  have hcfAt (z : U₀) := (cover_chain_rule G ν C.chart c hc cf hcf z (0 : Z)).1
  have hsfAt (z : U₀) := hlad σ hσ z
  have htfAt (z : U₀) := hlad τ hτ z
  refine ⟨fun z hz => ?_,?_⟩
  · let w : U₀ := ⟨z,hz⟩
    have hF := ((sc.contDiff.contDiffAt.comp z (hcfAt w)).add
      (sub.contDiff.contDiffAt.comp z (hsfAt w))).add (im.contDiff.contDiffAt.comp z (htfAt w))
    exact (hF.congr_of_eventuallyEq (hfGerm w)).contDiffWithinAt
  intro z v
  let q := ASDAdjoint.coverPoint ν C.chart z
  let w := ASDAdjoint.coverTangent ν C.chart z v
  have hcD := (cover_chain_rule G ν C.chart c hc cf hcf z v).2
  have hσD := hB.2.2 σ hσ z v
  have hτD := hB.2.2 τ hτ z v
  rw [fderivWithin_of_mem_nhds (C.offAxis_open.mem_nhds z.property)] at hσD hτD
  have hD₀ : DE.val T₀ q w = mvfderiv (𝓡 4) c q w • I₀ q := by
    have h0 := native_end_one_parallel S I₀ (fun q =>
      (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).apply_symm_apply _) hI₀ q w
    simpa only [T₀,h0,smul_zero,zero_add] using native_end_complex_leibniz S c I₀ hc hI₀ hT₀ q w
  have hD₁ : DE.val E₁ q w = (D.val σ q w).val :=
    (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
      (originalNativeEndCovariantDerivative_adjointValue S σ hσ hE₁ q w)
  have hD₂ : DE.val E₂I q w = Complex.I • (D.val τ q w).val := by
    have hD := native_end_complex_leibniz S (fun _ => Complex.I) E₂ contMDiff_const hE₂ hE₂I q w
    have he : DE.val E₂ q w = (D.val τ q w).val :=
      (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
        (originalNativeEndCovariantDerivative_adjointValue S τ hτ hE₂ q w)
    have hD' : DE.val E₂I q w = Complex.I • DE.val E₂ q w +
        mvfderiv (𝓡 4) (fun _ : M => Complex.I) q w • E₂ q := hD
    rw [mvfderiv_const,zero_apply,zero_smul,add_zero,he] at hD'
    exact hD'
  have hD : DE.val T q w = DE.val T₀ q w + DE.val E₁ q w + DE.val E₂I q w := by
    have h1 := DE.val.isCovariantDerivativeOnUniv.add
      (x := q) (hT₀ q |>.mdifferentiableAt (by simp)) (hE₁ q |>.mdifferentiableAt (by simp))
    have h2 := DE.val.isCovariantDerivativeOnUniv.add
      (x := q) (hTsum q |>.mdifferentiableAt (by simp)) (hE₂I q |>.mdifferentiableAt (by simp))
    rw [hTsplit,h2,h1,add_apply,add_apply]
  have hFd : fderiv ℝ f z.val v =
      sc (fderiv ℝ cf z.val v) + sub (fderiv ℝ sf z.val v) + im (fderiv ℝ tf z.val v) := by
    rw [(hfGerm z).fderiv_eq]
    let zd := z.val
    have hc₀ := sc.hasFDerivAt.comp zd ((hcfAt z).differentiableAt (by simp)).hasFDerivAt
    have hs₀ := sub.hasFDerivAt.comp zd ((hsfAt z).differentiableAt (by simp)).hasFDerivAt
    have ht₀ := im.hasFDerivAt.comp zd ((htfAt z).differentiableAt (by simp)).hasFDerivAt
    have hsum := (hc₀.add hs₀).add ht₀
    exact DFunLike.congr_fun hsum.fderiv v
  change fderiv ℝ f z.val v + extensionVariation (B z.val v) (f z.val) =
    fiberRead z (DE.val T q w)
  let g := inFrame (C.unitaryFrame z)
  have hOne : g (I₀ q) = identityEnd := inFrame_one (C.unitaryFrame z)
  have hA₁ :
      g (D.val σ q w).val = (fderiv ℝ sf z.val v + B z.val v (sf z.val)).val :=
    (haRead z (D.val σ q w)).trans
      (congrArg (fun x : Ad => x.val) hσD.symm)
  have hA₂ :
      g (D.val τ q w).val = (fderiv ℝ tf z.val v + B z.val v (tf z.val)).val :=
    (haRead z (D.val τ q w)).trans
      (congrArg (fun x : Ad => x.val) hτD.symm)
  have hR : fiberRead z (DE.val T q w) =
      pack (mvfderiv (𝓡 4) c q w)
        (fderiv ℝ sf z.val v + B z.val v (sf z.val))
        (fderiv ℝ tf z.val v + B z.val v (tf z.val)) := by
    calc
      _ = g (DE.val T q w) := hFR z _
      _ = g (DE.val T₀ q w) + g (DE.val E₁ q w) + g (DE.val E₂I q w) := by
        rw [hD,g.map_add,g.map_add]
      _ = _ := by
        rw [hD₀,hD₁,hD₂,g.map_smul,g.map_smul,hOne,hA₁,hA₂]; rfl
  change fderiv ℝ f z.val v + extensionVariation (B z.val v) (f z.val) =
    fiberRead z (DE.val T q w)
  rw [hFd,hf z,hR,← hcD]
  exact combine_native_slots (B z.val v) (cf z.val) (fderiv ℝ cf z.val v)
    (sf z.val) (tf z.val) (fderiv ℝ sf z.val v) (fderiv ℝ tf z.val v)

end KnotHolonomy.ProofExecution20261113.OriginalASDEndCoverHasItsActualNativeFrobeniusConnection
