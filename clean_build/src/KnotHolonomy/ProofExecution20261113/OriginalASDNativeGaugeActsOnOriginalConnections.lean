import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndGeometryPreservesItsPhysicalNativeConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRepresentativeIdentifiesItsActualFirstNativeJet

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
  (literal_action_of_existence derivative_of_smooth_gauge_is_adjoint
    same_adjoint_end_measured_slots same_core_end_action_converges
    paired_config_closure_from_measured_native_action)

open private frobenius_star original_smooth_end_tensor_star from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

open private originalEnd_sectionSmooth_of_itsActualRealHom from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

private theorem smooth_inner_of_smooth_reads {P F : Type*} [TopologicalSpace P]
    [ChartedSpace (Model 4) P] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (a b : P → F) (q : P)
    (ha : ContMDiffAt (𝓡 4) 𝓘(ℝ,F) ∞ a q)
    (hb : ContMDiffAt (𝓡 4) 𝓘(ℝ,F) ∞ b q) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun x => inner ℝ (a x) (b x)) q :=
  (contDiff_inner (𝕜 := ℝ) (E := F) (n := ∞)).comp_contMDiffAt (ha.prodMk_space hb)

set_option maxHeartbeats 3000000 in
private theorem same_end_tensor_restricts_smoothly_to_adjoint :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  let T := CovariantSobolev.Tensor (n := 4) (V := V);
  let Ad := ASDAdjoint.AdjointModel;
  let AV := ASDAdjoint.Fiber E;
  ∀ (p : ℕ) (a : T p) (ha : CovariantSobolev.SmoothTensor F a)
    (hMem : ∀ q args, a q args ∈ ASDAdjoint.adjointSubmodule (E.Fiber q)),
    let b : ASDAdjoint.CovariantTensor E p := fun q =>
      (a q).codRestrict (ASDAdjoint.adjointSubmodule (E.Fiber q)) (hMem q);
    CovariantSobolev.SmoothTensor Ad b ∧
      a = fun q => ((ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL).compContinuousMultilinearMap (b q) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : MeasurableSpace P := borel P
  intro E J g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ T Ad AV p a ha hMem b
  refine ⟨?_,?_⟩
  · apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J b).mpr
    intro U hU X hX q hq
    let e := trivializationAt Ad AV q
    let f := trivializationAt F V q
    let ξ (x : P) := b x (fun j => X j x)
    let η (x : P) := a x (fun j => X j x)
    have hξ (x : P) : (ξ x).val = η x := rfl
    have he : q ∈ e.baseSet := mem_baseSet_trivializationAt Ad AV q
    have hf : q ∈ f.baseSet := mem_baseSet_trivializationAt F V q
    have hη := EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H a ha U hU X hX
    have hηf : ContMDiffAt (𝓡 4) 𝓘(ℝ,F) ∞ (fun x => (f ⟨x,η x⟩).2) q :=
      (f.contMDiffAt_section_iff hf).mp ((hη q hq).contMDiffAt (hU.mem_nhds hq))
    let B := stdOrthonormalBasis ℝ Ad
    let σ (i : Fin (Module.finrank ℝ Ad)) (x : P) := e.symmL ℝ x (B i)
    have hσ (i : Fin (Module.finrank ℝ Ad)) :
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Ad)) ∞
          (fun x => (⟨x,σ i x⟩ : TotalSpace Ad AV)) e.baseSet := by
      apply (e.contMDiffOn_section_iff e.open_baseSet subset_rfl).mpr
      apply contMDiffOn_const.congr
      intro x hx
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ hx]
      exact e.continuousLinearMapAt_symmL hx (B i)
    choose τ hτ hGerm using fun i =>
      original_local_smooth_section_has_global_germ (F := Ad) (V := AV)
        e.baseSet e.open_baseSet q he (σ i) (hσ i)
    let endτ (i : Fin (Module.finrank ℝ Ad)) (x : P) : V x := (τ i x).val
    have hendτ (i : Fin (Module.finrank ℝ Ad)) : ASDWeightedGauge.SmoothEndSection E H (endτ i) :=
      originalEnd_sectionSmooth_of_itsActualRealHom S (endτ i) (J.inclusion_smooth.comp (hτ i))
    let c (i : Fin (Module.finrank ℝ Ad)) (x : P) :=
      inner ℝ (f ⟨x,endτ i x⟩).2 (f ⟨x,η x⟩).2
    have hc (i : Fin (Module.finrank ℝ Ad)) : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (c i) q := by
      have h := (f.contMDiffAt_section_iff hf).mp (hendτ i q)
      exact smooth_inner_of_smooth_reads
        (fun x : P => (f ⟨x,endτ i x⟩).2) (fun x : P => (f ⟨x,η x⟩).2) q h hηf
    have hRead : ContMDiffAt (𝓡 4) 𝓘(ℝ,Ad) ∞ (fun x => ∑ i, c i x • B i) q :=
      ContMDiffAt.sum fun i _ => (hc i).smul contMDiffAt_const
    apply ContMDiffAt.contMDiffWithinAt
    apply (e.contMDiffAt_section_iff he).mpr
    apply hRead.congr_of_eventuallyEq
    filter_upwards [Filter.eventually_all.mpr hGerm,e.open_baseSet.mem_nhds he,
      f.open_baseSet.mem_nhds hf] with x hx hxe hxf
    let I := AdjointUnitaryConjugation.adjointConjugation E x (J.unitaryFrame q x hxe)
    have hIso (z : AV x) : e.continuousLinearEquivAt ℝ x hxe z = I z := by
      apply Subtype.ext
      change ASDAdjoint.AdjointFiber.toEnd _ (e.continuousLinearEquivAt ℝ x hxe z) =
        ASDAdjoint.AdjointFiber.toEnd _ (I z)
      exact (J.frame_conjugation q x hxe z).trans
        (congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E x (J.unitaryFrame q x hxe)) z).symm
    have hSim (z : AV x) : (e ⟨x,z⟩).2 = I z := by
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ hxe]
      rw [← e.coe_continuousLinearEquivAt_eq' (R := ℝ) hxe]
      exact hIso z
    have hBi (i : Fin (Module.finrank ℝ Ad)) : I (σ i x) = B i := by
      rw [← hSim]
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ hxe]
      exact e.continuousLinearMapAt_symmL hxe (B i)
    have hC (i : Fin (Module.finrank ℝ Ad)) : c i x = inner ℝ (B i) (I (ξ x)) := by
      unfold c
      rw [← f.continuousLinearMapAt_apply_of_mem ℝ hxf,
        ← f.continuousLinearMapAt_apply_of_mem ℝ hxf]
      have h := EndTensorBorelReadout.trivialization_inner E H q x hxf (endτ i x) (η x)
      change inner ℝ (f.continuousLinearEquivAt ℝ x hxf (endτ i x))
        (f.continuousLinearEquivAt ℝ x hxf (η x)) = _ at h
      have heq := f.coe_continuousLinearEquivAt_eq (R := ℝ) hxf
      rw [show f.continuousLinearMapAt ℝ x (endτ i x) =
        f.continuousLinearEquivAt ℝ x hxf (endτ i x) from (congrFun heq _).symm,
        show f.continuousLinearMapAt ℝ x (η x) =
          f.continuousLinearEquivAt ℝ x hxf (η x) from (congrFun heq _).symm,
        h,← hξ x,show endτ i x = (σ i x).val from congrArg Subtype.val (hx i)]
      change inner ℝ (σ i x) (ξ x) = _
      rw [← I.inner_map_map,hBi]
    rw [hSim]
    have heq := B.toBasis.sum_repr (I (ξ x))
    simpa only [OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,← hC] using heq.symm
  · funext q
    apply ContinuousMultilinearMap.ext
    intro args
    rfl



open private bracketBilinear bracketValue bracketValue_end model_endInclusion_value from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open scoped Matrix ComplexConjugate

private abbrev AdModel := ASDAdjoint.AdjointModel
private abbrev Su2Operator := SU2Model →L[ℂ] SU2Model
private abbrev ModelMatrix := Matrix (Fin 2) (Fin 2) ℂ
private abbrev AdOperator := AdModel →L[ℝ] AdModel
private abbrev model_basis := EuclideanSpace.basisFun (Fin 2) ℂ

private def model_ad : AdModel →L[ℝ] AdOperator :=
  bracketBilinear.comp (ASDAdjoint.AdjointFiber.endInclusion SU2Model)

private theorem model_ad_end (x y : AdModel) :
    ASDAdjoint.AdjointFiber.toEnd _ (model_ad x y) =
      ASDAdjoint.AdjointFiber.toEnd _ x * ASDAdjoint.AdjointFiber.toEnd _ y -
      ASDAdjoint.AdjointFiber.toEnd _ y * ASDAdjoint.AdjointFiber.toEnd _ x := by
  have hx : star (ASDAdjoint.AdjointFiber.toEnd SU2Model x) =
      -ASDAdjoint.AdjointFiber.toEnd SU2Model x := skewAdjoint.mem_iff.mp x.property.1
  change ASDAdjoint.AdjointFiber.toEnd SU2Model
      (bracketValue (ASDAdjoint.AdjointFiber.endInclusion SU2Model x) y) = _
  rw [model_endInclusion_value]
  exact bracketValue_end _ hx y

private def matrix_of_adjoint (x : AdModel) : ModelMatrix :=
  LinearMap.toMatrix model_basis.toBasis model_basis.toBasis
    (ASDAdjoint.AdjointFiber.toEnd _ x).toLinearMap

private theorem matrix_of_adjoint_mul_sub (x y : AdModel) :
    matrix_of_adjoint (model_ad x y) =
      matrix_of_adjoint x * matrix_of_adjoint y - matrix_of_adjoint y * matrix_of_adjoint x := by
  simp only [matrix_of_adjoint,model_ad_end,ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_mul,map_sub,LinearMap.toMatrix_mul]

private theorem model_operator_ext {A B : Su2Operator}
    (h : A.toLinearMap = B.toLinearMap) : A = B := by
  ext x i
  exact congrArg (fun f : SU2Model →ₗ[ℂ] SU2Model => f x i) h

set_option maxHeartbeats 2200000 in
private def adjoint_from_matrix (M : ModelMatrix) (hStar : Mᴴ = -M)
    (hTrace : Matrix.trace M = 0) : AdModel := by
  let A : ASDAdjoint.FrobeniusEnd SU2Model :=
    (ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model).symm M.toEuclideanLin.toContinuousLinearMap
  refine ⟨A,?_⟩
  constructor
  · change star A = -A
    change M.toEuclideanLin.toContinuousLinearMap.adjoint = -(M.toEuclideanLin.toContinuousLinearMap)
    apply model_operator_ext
    rw [← ContinuousLinearMap.adjoint_toLinearMap]
    change M.toEuclideanLin.adjoint = -M.toEuclideanLin
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,hStar]
    simp
  · change LinearMap.trace ℂ SU2Model M.toEuclideanLin.toContinuousLinearMap.toLinearMap = 0
    change LinearMap.trace ℂ SU2Model M.toEuclideanLin = 0
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simpa using hTrace

private theorem matrix_from_adjoint (M : ModelMatrix) (hStar : Mᴴ = -M)
    (hTrace : Matrix.trace M = 0) :
    matrix_of_adjoint (adjoint_from_matrix M hStar hTrace) = M := by
  change LinearMap.toMatrix model_basis.toBasis model_basis.toBasis M.toEuclideanLin = M
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact LinearMap.toMatrix_toLin _ _ _

private theorem model_ad_injective : Function.Injective model_ad := by
  intro x y h
  suffices hz : ∀ a : AdModel, model_ad a = 0 → a = 0 by
    apply sub_eq_zero.mp
    exact hz (x - y) (by rw [map_sub,h,sub_self])
  intro a ha
  let D : ModelMatrix := ![![Complex.I,0],![0,-Complex.I]]
  let Q : ModelMatrix := ![![0,1],![-1,0]]
  have hD : Dᴴ = -D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  have hQ : Qᴴ = -Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hDt : Matrix.trace D = 0 := by simp [Matrix.trace,D,Fin.sum_univ_two]
  have hQt : Matrix.trace Q = 0 := by simp [Matrix.trace,Q,Fin.sum_univ_two]
  let M := matrix_of_adjoint a
  have hZero : matrix_of_adjoint (0 : AdModel) = 0 := by
    change LinearMap.toMatrix model_basis.toBasis model_basis.toBasis (0 : SU2Model →ₗ[ℂ] SU2Model) = _
    exact map_zero _
  have hDM : M * D = D * M := by
    have h := matrix_of_adjoint_mul_sub a (adjoint_from_matrix D hD hDt)
    rw [ha,zero_apply,matrix_from_adjoint,hZero] at h
    exact sub_eq_zero.mp h.symm
  have hQM : M * Q = Q * M := by
    have h := matrix_of_adjoint_mul_sub a (adjoint_from_matrix Q hQ hQt)
    rw [ha,zero_apply,matrix_from_adjoint,hZero] at h
    exact sub_eq_zero.mp h.symm
  have hTr : Matrix.trace M = 0 := by
    rw [show M = LinearMap.toMatrix model_basis.toBasis model_basis.toBasis
      (ASDAdjoint.AdjointFiber.toEnd _ a).toLinearMap from rfl,← LinearMap.trace_eq_matrix_trace ℂ]
    exact a.property.2
  have h01 : M 0 1 = 0 := by
    have h := congrArg (fun N : ModelMatrix => N 0 1) hDM
    simp [Matrix.mul_apply,Fin.sum_univ_two,D] at h
    have hp : (2 * Complex.I) * M 0 1 = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have h10 : M 1 0 = 0 := by
    have h := congrArg (fun N : ModelMatrix => N 1 0) hDM
    simp [Matrix.mul_apply,Fin.sum_univ_two,D] at h
    have hp : (2 * Complex.I) * M 1 0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hDiag : M 0 0 = M 1 1 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two,Q] using congrArg (fun N : ModelMatrix => N 0 1) hQM
  have h00 : M 0 0 = 0 := by
    have hTwo : (2 : ℂ) * M 0 0 = 0 := calc
      (2 : ℂ) * M 0 0 = M 0 0 + M 1 1 := by rw [← hDiag,two_mul]
      _ = 0 := by simpa only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply] using hTr
    exact (mul_eq_zero.mp hTwo).resolve_left (by norm_num)
  have h11 : M 1 1 = 0 := hDiag.symm.trans h00
  have hM : M = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> assumption
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  have hEq := (LinearMap.toMatrix model_basis.toBasis model_basis.toBasis).injective (hM.trans hZero.symm)
  exact LinearMap.congr_fun hEq v

private theorem model_ad_has_smooth_left_inverse :
    ∃ L : AdOperator →L[ℝ] AdModel, ∀ a, L (model_ad a) = a := by
  obtain ⟨l,hl⟩ := model_ad.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr model_ad_injective)
  refine ⟨l.toContinuousLinearMap,fun x => ?_⟩
  exact congrArg (fun a : AdModel →ₗ[ℝ] AdModel => a x) hl



open private recoverAdjoint recoverAdjoint_endInclusion
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private conjugate_mem from KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
open private model_unitary_apply_adjoint from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

private def model_adjoint_operator : Su2Operator →L[ℝ] Su2Operator :=
  (starLinearEquiv ℝ (A := Su2Operator)).toLinearMap.toContinuousLinearMap

private def operator_comp :
    Su2Operator →L[ℝ] Su2Operator →L[ℝ] Su2Operator :=
  (ContinuousLinearMap.compL ℂ SU2Model SU2Model SU2Model).bilinearRestrictScalars ℝ

private def model_conjugation (f : Su2Operator) : AdOperator :=
  (recoverAdjoint.comp (operator_comp.flip (model_adjoint_operator f))).comp
    ((operator_comp f).comp (ASDAdjoint.AdjointFiber.endInclusion SU2Model))

private theorem real_bilinear_flip_contDiff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (B : X →L[ℝ] X →L[ℝ] X) :
    ContDiff ℝ ∞ (⇑B.flip : X → X →L[ℝ] X) :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X) (F := X →L[ℝ] X) B.flip

private theorem model_conjugation_smooth : ContDiff ℝ ∞ model_conjugation := by
  have hFlip := real_bilinear_flip_contDiff operator_comp
  have hL : ContDiff ℝ ∞ (fun f : Su2Operator => operator_comp.flip (model_adjoint_operator f)) :=
    ContDiff.comp hFlip model_adjoint_operator.contDiff
  have hR : ContDiff ℝ ∞
      (fun f : Su2Operator => (operator_comp f).comp (ASDAdjoint.AdjointFiber.endInclusion SU2Model)) :=
    ContDiff.clm_comp
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Su2Operator)
        (F := Su2Operator →L[ℝ] Su2Operator) operator_comp) contDiff_const
  exact ContDiff.clm_comp (ContDiff.clm_comp contDiff_const hL) hR

private def model_unitary_equiv (f : Su2Operator)
    (hf : ∀ v w : SU2Model, inner ℂ (f v) (f w) = inner ℂ v w) : SU2Model ≃ₗᵢ[ℂ] SU2Model :=
  let h := model_unitary_apply_adjoint f hf
  { toLinearEquiv := LinearEquiv.ofLinearMap f.toLinearMap f.adjoint.toLinearMap
      (LinearMap.ext h.2) (LinearMap.ext h.1)
    norm_map' := fun z => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact congrArg Complex.re (hf z z) }

private theorem model_conjugation_value (f : Su2Operator)
    (hf : ∀ v w : SU2Model, inner ℂ (f v) (f w) = inner ℂ v w)
    (x : AdModel) :
    ASDAdjoint.AdjointFiber.toEnd SU2Model (model_conjugation f x) =
      f.comp ((ASDAdjoint.AdjointFiber.toEnd SU2Model x).comp f.adjoint) := by
  let e := model_unitary_equiv f hf
  let y : AdModel := ⟨e.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd _ x),conjugate_mem e x⟩
  have hY : ASDAdjoint.AdjointFiber.endInclusion SU2Model y =
      f.comp ((ASDAdjoint.AdjointFiber.endInclusion SU2Model x).comp f.adjoint) := rfl
  have h : model_conjugation f x = y := by
    change recoverAdjoint (f.comp ((ASDAdjoint.AdjointFiber.endInclusion SU2Model x).comp f.adjoint)) = _
    rw [← hY,recoverAdjoint_endInclusion]
  rw [h]
  rfl

private theorem model_adjoint_unitary (f : Su2Operator)
    (hf : ∀ v w : SU2Model, inner ℂ (f v) (f w) = inner ℂ v w) :
    ∀ v w : SU2Model, inner ℂ (f.adjoint v) (f.adjoint w) = inner ℂ v w := by
  intro v w
  rw [← hf (f.adjoint v) (f.adjoint w),(model_unitary_apply_adjoint f hf).2,
    (model_unitary_apply_adjoint f hf).2]

private theorem model_conjugation_inverse_right (f : Su2Operator)
    (hf : ∀ v w : SU2Model, inner ℂ (f v) (f w) = inner ℂ v w)
    (x : AdModel) :
    model_conjugation f (model_conjugation f.adjoint x) = x := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  change ASDAdjoint.AdjointFiber.toEnd _ (model_conjugation f (model_conjugation f.adjoint x)) v =
    ASDAdjoint.AdjointFiber.toEnd _ x v
  rw [model_conjugation_value f hf,
    model_conjugation_value f.adjoint (model_adjoint_unitary f hf)]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_adjoint]
  rw [(model_unitary_apply_adjoint f hf).2,(model_unitary_apply_adjoint f hf).2]



private def complex_isometry_of_preserves_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (f : V ≃L[ℂ] V)
    (hf : ∀ v w, inner ℂ (f v) (f w) = inner ℂ v w) : V ≃ₗᵢ[ℂ] V where
  toLinearEquiv := f.toLinearEquiv
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖f v‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg Complex.re (hf v v)

open private originalSmoothEnd_product from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets

private theorem gauge_zero_tensor_gives_smooth_end_section :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  let T := CovariantSobolev.Tensor (n := 4) (V := V);
  ∀ (U : T 0), CovariantSobolev.SmoothTensor F U →
    ASDWeightedGauge.SmoothEndSection E H (fun q => U q Fin.elim0) := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ T U hU
  apply contMDiffOn_univ.mp
  refine (EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H U hU Set.univ isOpen_univ
    Fin.elim0 (fun j => Fin.elim0 j)).congr ?_
  intro q _
  apply congrArg (fun y : V q => (⟨q,y⟩ : TotalSpace F V))
  exact congrArg (fun args : Fin 0 → Tan q => U q args) (Subsingleton.elim _ _)

set_option maxHeartbeats 2800000 in
private theorem actual_smooth_gauge_conjugates_adjoint_sections :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  let Ad := ASDAdjoint.AdjointModel;
  let T := CovariantSobolev.Tensor (n := 4) (V := V);
  ∀ (w : ASDConfiguration.SmoothGauge E),
    let U := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E w);
    CovariantSobolev.SmoothTensor F U →
    ∀ (σ : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J σ →
      ∃ τ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J τ ∧
        ∀ q : P, ASDAdjoint.AdjointFiber.toEnd _ (τ q) =
          (w.map q).toContinuousLinearMap.comp
            ((ASDAdjoint.AdjointFiber.toEnd _ (σ q)).comp (w.map q).symm.toContinuousLinearMap) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : MeasurableSpace P := borel P
  intro E J g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ Ad T w U hU σ hσ
  let U₀ : ASDWeightedGauge.EndSection E := fun q => (w.map q).toContinuousLinearMap
  have hU₀ : ASDWeightedGauge.SmoothEndSection E H U₀ :=
    gauge_zero_tensor_gives_smooth_end_section S U hU
  let I₀ : ASDWeightedGauge.EndSection E := fun q => (w.map q).symm.toContinuousLinearMap
  let W : T 0 := fun q => (frobenius_star (X := E.Fiber q)).compContinuousMultilinearMap (U q)
  have hW : CovariantSobolev.SmoothTensor F W := (original_smooth_end_tensor_star S 0 U hU).choose
  have hI (q : P) : W q Fin.elim0 = I₀ q := by
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
    change (w.map q).toContinuousLinearMap.adjoint = (w.map q).symm.toContinuousLinearMap
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    have h := w.hermitian q ((w.map q).symm x) y
    change inner ℂ ((w.map q) ((w.map q).symm x)) (w.map q y) =
      inner ℂ ((w.map q).symm x) y at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hI₀ : ASDWeightedGauge.SmoothEndSection E H I₀ := by
    rw [← funext hI]
    exact gauge_zero_tensor_gives_smooth_end_section S W hW
  let Y : ASDWeightedGauge.EndSection E := fun q => (σ q).val
  have hY : ASDWeightedGauge.SmoothEndSection E H Y :=
    originalEnd_sectionSmooth_of_itsActualRealHom S Y (J.inclusion_smooth.comp hσ)
  let UY : ASDWeightedGauge.EndSection E := fun q => (w.map q).toContinuousLinearMap.comp
    (ASDAdjoint.AdjointFiber.toEnd _ (σ q))
  have hUY : ASDWeightedGauge.SmoothEndSection E H UY :=
    originalSmoothEnd_product S U₀ Y hU₀ hY
  let Z : ASDWeightedGauge.EndSection E := fun q =>
    (ASDAdjoint.FrobeniusEnd.toEnd _ (UY q)).comp (w.map q).symm.toContinuousLinearMap
  have hZ : ASDWeightedGauge.SmoothEndSection E H Z := originalSmoothEnd_product S UY I₀ hUY hI₀
  let ZT : T 0 := fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (Z q)
  have hZT : CovariantSobolev.SmoothTensor F ZT := by
    apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H ZT).mpr
    intro U hU X hX
    exact hZ.contMDiffOn
  have hZMem (q : P) (args : Fin 0 → Tan q) :
      ZT q args ∈ ASDAdjoint.adjointSubmodule (E.Fiber q) := by
    let Q := complex_isometry_of_preserves_inner (w.map q) (w.hermitian q)
    exact conjugate_mem Q (σ q)
  let ZAdj : ASDAdjoint.CovariantTensor E 0 := fun q =>
    (ZT q).codRestrict (ASDAdjoint.adjointSubmodule (E.Fiber q)) (hZMem q)
  have hZA : CovariantSobolev.SmoothTensor Ad ZAdj :=
    (same_end_tensor_restricts_smoothly_to_adjoint S 0 ZT hZT hZMem).1
  refine ⟨fun q => ZAdj q Fin.elim0,?_ ,fun q => rfl⟩
  apply contMDiffOn_univ.mp
  exact AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J ZAdj hZA Set.univ isOpen_univ
    Fin.elim0 (fun j => Fin.elim0 j)

set_option maxHeartbeats 2600000 in
private theorem same_gauge_induced_adjoint_connection_rule :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  ∀ (w : ASDConfiguration.SmoothGauge E),
    let U : ASDWeightedGauge.EndSection E := fun q => (w.map q).toContinuousLinearMap;
    ASDWeightedGauge.SmoothEndSection E H U →
    ∀ (σ τ : ASDAdjoint.Section E),
      ASDAdjoint.SmoothSection E J σ → ASDAdjoint.SmoothSection E J τ →
      (∀ q, ASDAdjoint.AdjointFiber.toEnd _ (τ q) =
        (w.map q).toContinuousLinearMap.comp
          ((ASDAdjoint.AdjointFiber.toEnd _ (σ q)).comp (w.map q).symm.toContinuousLinearMap)) →
      ∀ (q : P) (v : Tan q),
        let K := (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val U q v)).comp
          (w.map q).symm.toContinuousLinearMap;
        let Q := ASDAdjoint.AdjointFiber.toEnd _ (τ q);
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val τ q v) =
          (w.map q).toContinuousLinearMap.comp
            ((ASDAdjoint.AdjointFiber.toEnd _ (Dref.val σ q v)).comp (w.map q).symm.toContinuousLinearMap) +
          (K.comp Q - Q.comp K) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : MeasurableSpace P := borel P
  intro E J g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ w U hU σ τ hσ hτ hV q v K Q
  let C := ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val U q v)
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨s,hs,hsq⟩ := original_global_smooth_rank_two_section_with_value E q x
  let wS (p : P) := (w.map p).symm (s p)
  have hwS : ASDAdjoint.SmoothOriginalSection E wS := w.inverse_smooth.comp hs
  let zS (p : P) := ASDAdjoint.AdjointFiber.toEnd _ (σ p) (wS p)
  have hzS : ASDAdjoint.SmoothOriginalSection E zS := (J.inclusion_smooth.comp hσ).clm_bundle_apply hwS
  let Qs (p : P) := ASDAdjoint.AdjointFiber.toEnd _ (τ p) (s p)
  have hQs : Qs = fun p => w.map p (zS p) := by
    funext p
    exact congrArg (fun f : E.Fiber p →L[ℂ] E.Fiber p => f (s p)) (hV p)
  have hwId : (fun p => w.map p (wS p)) = s :=
    funext fun p => (w.map p).apply_symm_apply _
  have hC₁ : A Qs q v = C (zS q) + w.map q (A zS q v) := by
    rw [hQs]
    exact sub_eq_iff_eq_add.mp (S.nativeEnd.property.2 U zS hU hzS q v).symm
  have hC₂ : w.map q (A wS q v) = A s q v - C (wS q) := by
    have h := S.nativeEnd.property.2 U wS hU hwS q v
    change C (wS q) = A (fun p => w.map p (wS p)) q v - w.map q (A wS q v) at h
    rw [hwId] at h
    exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact eq_sub_iff_add_eq.mp h))
  have hDσ : A zS q v = ASDAdjoint.AdjointFiber.toEnd _ (D.val σ q v) (wS q) +
      ASDAdjoint.AdjointFiber.toEnd _ (σ q) (A wS q v) := by
    exact sub_eq_iff_eq_add.mp (D.property.2 σ wS hσ hwS q v).symm
  have hDτ := D.property.2 τ s hτ hs q v
  change ASDAdjoint.AdjointFiber.toEnd _ (D.val τ q v) (s q) =
    A Qs q v - Q (A s q v) at hDτ
  have hTerm : w.map q (ASDAdjoint.AdjointFiber.toEnd _ (σ q) (A wS q v)) =
      Q (w.map q (A wS q v)) := by
    have h := congrArg (fun f : E.Fiber q →L[ℂ] E.Fiber q => f (w.map q (A wS q v))) (hV q)
    change Q (w.map q (A wS q v)) =
      w.map q (ASDAdjoint.AdjointFiber.toEnd _ (σ q) ((w.map q).symm (w.map q (A wS q v)))) at h
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.symm
  have hzPos : C (zS q) = K (Q (s q)) := by
    change _ = C ((w.map q).symm (Qs q))
    rw [hQs,ContinuousLinearEquiv.symm_apply_apply]
  rw [← hsq]
  rw [hDτ,hC₁,hDσ,map_add,hTerm,hC₂,map_sub,hzPos]
  change
    K (Q (s q)) + (w.map q (ASDAdjoint.AdjointFiber.toEnd _ (D.val σ q v) (wS q)) +
      (Q (A s q v) - Q (K (s q)))) - Q (A s q v) =
      w.map q (ASDAdjoint.AdjointFiber.toEnd _ (D.val σ q v) (wS q)) +
        (K (Q (s q)) - Q (K (s q)))
  abel



private theorem original_cover_local_adjoint_lift_is_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
      ContDiffOn ℝ ∞ (ASDAdjoint.localLift E C T) (ASDAdjoint.OffAxisSource (G := G) ν C.chart) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C T hT x hx
  let O : TopologicalSpace.Opens (Model 4) := ⟨ASDAdjoint.OffAxisSource (G := G) ν C.chart,C.offAxis_open⟩
  let z : O := ⟨x,hx⟩
  have hs : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,AdModel) ∞
      (fun p : O => ASDAdjoint.localLift E C T p.val) := by
    have h := original_actual_cover_adjoint_coefficient_of_smooth_native_section E J C T hT
    convert h using 1
    funext p
    exact dite_eq_left p.property
  exact (contMDiffAt_subtype_iff.mp (hs z)).contDiffAt.contDiffWithinAt

set_option maxHeartbeats 1800000 in
private theorem global_adjoint_smooth_section_with_value :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  ∀ (q : P) (x : ASDAdjoint.Fiber E q),
    ∃ σ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J σ ∧ σ q = x := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro E J g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ q x
  let Ad := ASDAdjoint.AdjointModel
  let AV := ASDAdjoint.Fiber E
  let e := trivializationAt Ad AV q
  let z := e.continuousLinearMapAt ℝ q x
  let X (p : P) : AV p := e.symmL ℝ p z
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt Ad AV q
  have hX : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Ad)) ∞
      (fun p => (⟨p,X p⟩ : TotalSpace Ad AV)) e.baseSet := by
    apply (e.contMDiffOn_section_iff e.open_baseSet subset_rfl).mpr
    apply contMDiffOn_const.congr
    intro p hp
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp]
    exact e.continuousLinearMapAt_symmL hp z
  obtain ⟨σ,hσ,hEq⟩ := original_local_smooth_section_has_global_germ (F := Ad) (V := AV)
    e.baseSet e.open_baseSet q hq X hX
  have hAt : q ∈ {p : P | σ p = X p} := mem_of_mem_nhds hEq
  exact ⟨σ,hσ,(show σ q = X q from hAt).trans (e.symmL_continuousLinearMapAt hq x)⟩

set_option maxHeartbeats 3500000 in
private theorem literal_cover_gauge_logarithmic_derivative :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  let T := CovariantSobolev.Tensor (n := 4) (V := V);
  ∀ (C : ASDAdjoint.OrbifoldChart E ν omega) (w : ASDConfiguration.SmoothGauge E),
    let X := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E w);
    CovariantSobolev.SmoothTensor F X →
    ASDWeightedGauge.OrbifoldSmoothGaugeInChart E C w →
    ∀ B : Model 4 → Model 4 →L[ℝ] AdOperator,
      ASDAdjoint.CoverConnectionCondition E C J Aref Dref B →
      ∃ Z : Model 4 → Model 4 →L[ℝ] AdModel,
        ContDiffOn ℝ ∞ Z (ASDGeometry.uniformizingSource G ν C.chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Model 4),
          let q := ASDAdjoint.coverPoint ν C.chart z;
          let U : ASDWeightedGauge.EndSection E := fun p => (w.map p).toContinuousLinearMap;
          ASDAdjoint.AdjointFiber.toEnd _ (Z z.val v) =
            (C.unitaryFrame z).conjStarAlgEquiv
              ((ASDAdjoint.FrobeniusEnd.toEnd _
                (S.nativeEnd.val U q (ASDAdjoint.coverTangent ν C.chart z v))).comp
                  (w.map q).symm.toContinuousLinearMap) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : MeasurableSpace P := borel P
  intro E J g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ T C w X hX hOrb B hB
  obtain ⟨f,hf,hfRead,hfUnit,_⟩ := hOrb
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let O := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let U₀ : ASDWeightedGauge.EndSection E := fun q => (w.map q).toContinuousLinearMap
  have hU₀ : ASDWeightedGauge.SmoothEndSection E H U₀ :=
    gauge_zero_tensor_gives_smooth_end_section S X hX
  let M (z : Model 4) := model_conjugation (f z)
  let N (z : Model 4) := model_conjugation (model_adjoint_operator (f z))
  have hM : ContDiffOn ℝ ∞ M U := model_conjugation_smooth.comp_contDiffOn hf
  have hN : ContDiffOn ℝ ∞ N U := model_conjugation_smooth.comp_contDiffOn
    (model_adjoint_operator.contDiff.comp_contDiffOn hf)
  let Cmp := ContinuousLinearMap.compL ℝ AdModel AdModel AdModel
  let dM (z : Model 4) := fderiv ℝ M z
  -- Use the original cover adjoint connection to differentiate conjugation by the gauge.
  let Γ (z : Model 4) : Model 4 →L[ℝ] AdOperator :=
    dM z + (Cmp.flip (M z)).comp (B z) - (Cmp (M z)).comp (B z)
  have hdM : ContDiffOn ℝ ∞ dM U := hM.fderiv_of_isOpen C.uniformizing_open (by simp)
  have hCmpFlip := real_bilinear_flip_contDiff Cmp
  have hCmp : ContDiff ℝ ∞ (Cmp : AdOperator →L[ℝ] AdOperator →L[ℝ] AdOperator) :=
    ContinuousLinearMap.contDiff Cmp
  have hP₁ := (hCmpFlip.comp_contDiffOn hM).clm_comp hB.1
  have hP₂ := (hCmp.comp_contDiffOn hM).clm_comp hB.1
  have hΓ : ContDiffOn ℝ ∞ Γ U := (hdM.add hP₁).sub hP₂
  obtain ⟨L,hL⟩ := model_ad_has_smooth_left_inverse
  -- Recover the actual logarithmic derivative after composing with inverse conjugation.
  let W (z : Model 4) := (Cmp.flip (N z)).comp (Γ z)
  have hW : ContDiffOn ℝ ∞ W U := (hCmpFlip.comp_contDiffOn hN).clm_comp hΓ
  let Z (z : Model 4) := L.comp (W z)
  have hZ : ContDiffOn ℝ ∞ Z U := contDiffOn_const.clm_comp hW
  refine ⟨Z,hZ,?_⟩
  intro z v q U'
  let v₀ := ASDAdjoint.coverTangent ν C.chart z v
  let Q := C.fiberIsometry z
  let Eop := E.Fiber q →L[ℂ] E.Fiber q
  let into := (C.unitaryFrame z).conjStarAlgEquiv
  let K : Eop := (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val U₀ q v₀)).comp
    (w.map q).symm.toContinuousLinearMap
  have hK := derivative_of_smooth_gauge_is_adjoint S w hU₀ q v₀
  let κ : ASDAdjoint.Fiber E q := ⟨K,hK⟩
  have hFrame (Y : ASDAdjoint.Fiber E q) :
      ASDAdjoint.AdjointFiber.toEnd _ (Q Y) = into (ASDAdjoint.AdjointFiber.toEnd _ Y) :=
    C.frame_conjugation z Y
  have hFrameU (z : O) :
      (C.unitaryFrame z).conjStarAlgEquiv ((w.map (ASDAdjoint.coverPoint ν C.chart z)).toContinuousLinearMap) = f z.val := by
    apply ContinuousLinearMap.ext
    intro x
    exact (hfRead z x).symm
  have hFrameInv (z : O) :
      (C.unitaryFrame z).conjStarAlgEquiv ((w.map (ASDAdjoint.coverPoint ν C.chart z)).symm.toContinuousLinearMap) =
        (f z.val).adjoint := by
    let e := (w.map (ASDAdjoint.coverPoint ν C.chart z))
    have hA : e.toContinuousLinearMap.adjoint = e.symm.toContinuousLinearMap := by
      symm
      apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      intro a b
      have h := w.hermitian (ASDAdjoint.coverPoint ν C.chart z) (e.symm a) b
      change inner ℂ (e (e.symm a)) (e b) = inner ℂ (e.symm a) b at h
      rw [ContinuousLinearEquiv.apply_symm_apply] at h
      exact h.symm
    rw [← hA]
    change (C.unitaryFrame z).conjStarAlgEquiv
      (star (w.map (ASDAdjoint.coverPoint ν C.chart z)).toContinuousLinearMap) = _
    rw [map_star,hFrameU,ContinuousLinearMap.star_eq_adjoint]
  have hΓval : Γ z.val v = (model_ad (Q κ)).comp (M z.val) := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨σ,hσ,hσq⟩ := global_adjoint_smooth_section_with_value S q (Q.symm x)
    obtain ⟨τ,hτ,hτRead⟩ := actual_smooth_gauge_conjugates_adjoint_sections S w hX σ hσ
    let Fσ := ASDAdjoint.localLift E C σ
    let Fτ := ASDAdjoint.localLift E C τ
    have hValσ (z : O) : Fσ z.val = C.fiberIsometry z (σ (ASDAdjoint.coverPoint ν C.chart z)) :=
      dite_eq_left z.property
    have hValτ (z : O) : Fτ z.val = C.fiberIsometry z (τ (ASDAdjoint.coverPoint ν C.chart z)) :=
      dite_eq_left z.property
    have hApply (z : O) : Fτ z.val = M z.val (Fσ z.val) := by
      rw [hValσ,hValτ]
      apply Subtype.ext
      change ASDAdjoint.AdjointFiber.toEnd _ (C.fiberIsometry z (τ _)) =
        ASDAdjoint.AdjointFiber.toEnd _ (model_conjugation (f z.val) (C.fiberIsometry z (σ _)))
      rw [model_conjugation_value _ (fun a b => (hfUnit z.val z.property.1 a b).1)]
      have hC (a : ASDAdjoint.Fiber E (ASDAdjoint.coverPoint ν C.chart z)) :
          ASDAdjoint.AdjointFiber.toEnd _ (C.fiberIsometry z a) =
            (C.unitaryFrame z).conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd _ a) :=
        C.frame_conjugation z a
      simp only [hC]
      let q' := ASDAdjoint.coverPoint ν C.chart z
      let e := (C.unitaryFrame z).conjStarAlgEquiv
      let U := (w.map q').toContinuousLinearMap
      let V := (w.map q').symm.toContinuousLinearMap
      let R := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q') (σ q')
      have he := congrArg (fun A : E.Fiber q' →L[ℂ] E.Fiber q' => e A) (hτRead q')
      change e (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q') (τ q')) =
        f z.val * (e R * (f z.val).adjoint)
      have hU' : e U = f z.val := hFrameU z
      have hV' : e V = (f z.val).adjoint := hFrameInv z
      calc
        _ = e (U * (R * V)) := he
        _ = _ := by rw [map_mul,map_mul,hU',hV']
    have hFσ : ContDiffOn ℝ ∞ Fσ O := original_cover_local_adjoint_lift_is_smooth E J C σ hσ
    have hDm : DifferentiableAt ℝ M z.val :=
      (hM.contDiffAt (C.uniformizing_open.mem_nhds z.property.1)).differentiableAt (by simp)
    have hDσ : DifferentiableAt ℝ Fσ z.val :=
      (hFσ.contDiffAt (C.offAxis_open.mem_nhds z.property)).differentiableAt (by simp)
    have hGerm : Fτ =ᶠ[𝓝 z.val] (fun y => M y (Fσ y)) := by
      filter_upwards [C.offAxis_open.mem_nhds z.property] with y hy
      exact hApply ⟨y,hy⟩
    have hderiv : fderiv ℝ Fτ z.val v =
        M z.val (fderiv ℝ Fσ z.val v) + dM z.val v (Fσ z.val) := by
      simpa only [fderiv_clm_apply hDm hDσ,add_apply,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,dM] using
        congrArg (fun L : Model 4 →L[ℝ] AdModel => L v) (hGerm.fderiv_eq (𝕜 := ℝ))
    have hσD := hB.2.2 σ hσ z v
    have hτD := hB.2.2 τ hτ z v
    rw [fderivWithin_of_isOpen C.offAxis_open z.property] at hσD hτD
    have hSD : Q (D.val τ q v₀) = M z.val (Q (D.val σ q v₀)) +
        model_ad (Q κ) (Q (τ q)) := by
      apply Subtype.ext
      change ASDAdjoint.AdjointFiber.toEnd _ (Q (D.val τ q v₀)) =
        ASDAdjoint.AdjointFiber.toEnd _ (M z.val (Q (D.val σ q v₀))) +
          ASDAdjoint.AdjointFiber.toEnd _ (model_ad (Q κ) (Q (τ q)))
      rw [hFrame]
      have hNative := same_gauge_induced_adjoint_connection_rule S w hU₀ σ τ hσ hτ hτRead q v₀
      rw [hNative,map_add,map_sub,model_ad_end]
      rw [show ASDAdjoint.AdjointFiber.toEnd _ (M z.val (Q (D.val σ q v₀))) =
          (f z.val).comp ((ASDAdjoint.AdjointFiber.toEnd _ (Q (D.val σ q v₀))).comp (f z.val).adjoint) from
        model_conjugation_value _ (fun a b => (hfUnit z.val z.property.1 a b).1) _]
      simp_rw [hFrame]
      change into (_ * (_ * _)) + (into (_ * _) - into (_ * _)) = _
      simp only [map_mul]
      let R := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (D.val σ q v₀)
      let Y := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (τ q)
      change into (w.map q).toContinuousLinearMap * (into R * into (w.map q).symm.toContinuousLinearMap) +
          (into K * into Y - into Y * into K) =
        f z.val * (into R * (f z.val).adjoint) + (into K * into Y - into Y * into K)
      have hUq : into (w.map q).toContinuousLinearMap = f z.val := hFrameU z
      have hIq : into (w.map q).symm.toContinuousLinearMap = (f z.val).adjoint := hFrameInv z
      rw [hUq,hIq]
    have hX : Fσ z.val = x := by
      rw [hValσ z,hσq,Q.apply_symm_apply]
    have hY : Fτ z.val = M z.val x := (hApply z).trans (congrArg (M z.val) hX)
    change fderiv ℝ Fσ z.val v + B z.val v (Fσ z.val) = _ at hσD
    change fderiv ℝ Fτ z.val v + B z.val v (Fτ z.val) = _ at hτD
    rw [hX] at hσD
    rw [hY,hderiv,hX] at hτD
    rw [← hValτ z,hY,← hσD,← hτD,map_add] at hSD
    change dM z.val v x + B z.val v (M z.val x) - M z.val (B z.val v x) =
      model_ad (Q κ) (M z.val x)
    apply sub_eq_iff_eq_add.mpr
    calc
      _ = (M z.val (fderiv ℝ Fσ z.val v) + dM z.val v x + B z.val v (M z.val x)) -
          M z.val (fderiv ℝ Fσ z.val v) := by abel
      _ = _ := by rw [hSD]; abel
  have hRec : W z.val v = model_ad (Q κ) := by
    apply ContinuousLinearMap.ext
    intro x
    change Γ z.val v (N z.val x) = model_ad (Q κ) x
    rw [hΓval,ContinuousLinearMap.comp_apply]
    exact congrArg (model_ad (Q κ))
      (model_conjugation_inverse_right (f z.val) (fun a b => (hfUnit z.val z.property.1 a b).1) x)
  have hz : Z z.val v = Q κ := by
    change L (W z.val v) = _
    rw [hRec,hL]
  rw [hz,hFrame]
  rfl



set_option maxHeartbeats 3400000 in
private theorem smooth_native_displacement_has_actual_orbifold_lift :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  let Ad := ASDAdjoint.AdjointModel;
  let T := CovariantSobolev.Tensor (n := 4) (V := V);
  S.GeometryConditions →
  ∀ (w : ASDConfiguration.SmoothGauge E),
    let X := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E w);
    CovariantSobolev.SmoothTensor F X →
    ASDWeightedGauge.OrbifoldSmoothGauge E S.atlas w →
    ∀ (a : ASDAdjoint.CovariantTensor E 1) (t : T 1),
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 a →
      CovariantSobolev.SmoothTensor F t →
      (∀ (q : P) (v : Tan q) (s : E.Fiber q),
        let U : ASDWeightedGauge.EndSection E := fun p => (w.map p).toContinuousLinearMap;
        ASDAdjoint.FrobeniusEnd.toEnd _ (t q (fun _ => v)) s =
          w.map q (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) ((w.map q).symm s)) -
          ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val U q v) ((w.map q).symm s)) →
      ∃ b : ASDAdjoint.CovariantTensor E 1,
        CovariantSobolev.SmoothTensor Ad b ∧ ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 b ∧
        t = fun q => ((ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL).compContinuousMultilinearMap (b q) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : MeasurableSpace P := borel P
  intro E J g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ Ad T hGeom w X hX hWO a t hOrb ht hEq
  let U₀ : ASDWeightedGauge.EndSection E := fun p => (w.map p).toContinuousLinearMap
  have hU₀ : ASDWeightedGauge.SmoothEndSection E H U₀ :=
    gauge_zero_tensor_gives_smooth_end_section S X hX
  have hMem (q : P) (args : Fin 1 → Tan q) :
      t q args ∈ ASDAdjoint.adjointSubmodule (E.Fiber q) := by
    let v := args 0
    have hArgs : (fun _ : Fin 1 => v) = args := funext fun i => congrArg args (Subsingleton.elim 0 i)
    let W := complex_isometry_of_preserves_inner (w.map q) (w.hermitian q)
    let C := W.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd _ (a q args))
    let D₁ := (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val U₀ q v)).comp
      (w.map q).symm.toContinuousLinearMap
    have hC := conjugate_mem W (a q args)
    have hD := derivative_of_smooth_gauge_is_adjoint S w hU₀ q v
    have hValue : t q args = C - D₁ := by
      apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
      apply ContinuousLinearMap.ext
      intro s
      have he := hEq q v s
      rw [hArgs] at he
      exact he
    rw [hValue]
    exact (ASDAdjoint.adjointSubmodule (E.Fiber q)).sub_mem hC hD
  let b : ASDAdjoint.CovariantTensor E 1 := fun q =>
    (t q).codRestrict (ASDAdjoint.adjointSubmodule (E.Fiber q)) (hMem q)
  obtain ⟨hb,hIncl⟩ := same_end_tensor_restricts_smoothly_to_adjoint S 1 t ht hMem
  refine ⟨b,hb,?_,hIncl⟩
  intro s
  let C := S.atlas.charts s
  let V₀ := ASDGeometry.uniformizingSource G ν C.chart
  let O := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  obtain ⟨B,hB⟩ := hGeom.coverConnection s
  obtain ⟨f,hf,hfRead,hfUnit,_⟩ := hWO s
  obtain ⟨p,hp,hpRead,_⟩ := hOrb s
  obtain ⟨K,hK,hKRead⟩ := literal_cover_gauge_logarithmic_derivative S C w hX (hWO s) B hB
  let curry := continuousMultilinearCurryFin1 ℝ (Model 4) Ad
  let f₁ (z : Model 4) := (model_conjugation (f z)).comp (curry (p z)) - K z
  let f₂ (z : Model 4) := curry.symm (f₁ z)
  have hf₁ : ContDiffOn ℝ ∞ f₁ V₀ :=
    ((model_conjugation_smooth.comp_contDiffOn hf).clm_comp
      (curry.toContinuousLinearEquiv.contDiff.comp_contDiffOn hp)).sub hK
  have hf₂ : ContDiffOn ℝ ∞ f₂ V₀ :=
    curry.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hf₁
  -- The off-axis agreement determines the deck law on the full uniformizing source.
  apply original_smooth_native_tensor_lift_is_orbifold E C 1 b f₂ hf₂
  intro z v
  let q := ASDAdjoint.coverPoint ν C.chart z
  let x := ASDAdjoint.coverTangent ν C.chart z (v 0)
  let vv : Fin 1 → Tan q := fun i => ASDAdjoint.coverTangent ν C.chart z (v i)
  have hArgs : (fun _ : Fin 1 => x) = vv := funext fun i => congrArg vv (Subsingleton.elim 0 i)
  have hpv : (curry (p z.val)) (v 0) = C.fiberIsometry z (a q vv) := by
    rw [continuousMultilinearCurryFin1_apply]
    have e : Fin.snoc (0 : Fin 0 → Model 4) (v 0) = v := by
      funext i
      have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
      rw [hi,Fin.snoc_zero]
    rw [e]
    exact hpRead z v
  have hf₂read : f₂ z.val v = model_conjugation (f z.val) (C.fiberIsometry z (a q vv)) -
      K z.val (v 0) := by
    change curry.symm (f₁ z.val) v = _
    rw [continuousMultilinearCurryFin1_symm_apply]
    change model_conjugation (f z.val) (curry (p z.val) (v 0)) - K z.val (v 0) = _
    rw [hpv]
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd _ (f₂ z.val v) =
    ASDAdjoint.AdjointFiber.toEnd _ (C.fiberIsometry z (b q vv))
  rw [hf₂read]
  change ASDAdjoint.AdjointFiber.toEnd _ (model_conjugation (f z.val) (C.fiberIsometry z (a q vv))) -
    ASDAdjoint.AdjointFiber.toEnd _ (K z.val (v 0)) = _
  rw [model_conjugation_value _ (fun v w => (hfUnit z.val z.property.1 v w).1), hKRead]
  let into := (C.unitaryFrame z).conjStarAlgEquiv
  let L := (w.map q).toContinuousLinearMap
  let LInv := (w.map q).symm.toContinuousLinearMap
  have hF : into L = f z.val := by
    apply ContinuousLinearMap.ext
    intro y
    exact (hfRead z y).symm
  have hFInv : into LInv = (f z.val).adjoint := by
    have hh : LInv = L.adjoint := by
      apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      intro v₁ v₂
      have he := w.hermitian q ((w.map q).symm v₁) v₂
      change inner ℂ ((w.map q) ((w.map q).symm v₁)) ((w.map q) v₂) =
        inner ℂ ((w.map q).symm v₁) v₂ at he
      rw [ContinuousLinearEquiv.apply_symm_apply] at he
      exact he.symm
    rw [hh]
    change into (star L) = _
    rw [map_star,hF,ContinuousLinearMap.star_eq_adjoint]
  have hNative : ASDAdjoint.AdjointFiber.toEnd _ (b q vv) =
      L.comp ((ASDAdjoint.AdjointFiber.toEnd _ (a q vv)).comp LInv) -
      (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val U₀ q x)).comp LInv := by
    apply ContinuousLinearMap.ext
    intro y
    have he := hEq q x y
    rw [hArgs] at he
    exact he
  let R := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (a q vv)
  let bEnd := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (b q vv)
  let W := (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (S.nativeEnd.val U₀ q x)).comp LInv
  have hA : ASDAdjoint.AdjointFiber.toEnd _ (C.fiberIsometry z (a q vv)) = into R :=
    C.frame_conjugation z (a q vv)
  have hBA : ASDAdjoint.AdjointFiber.toEnd _ (C.fiberIsometry z (b q vv)) = into bEnd :=
    C.frame_conjugation z (b q vv)
  rw [hA,hBA]
  change f z.val * (into R * (f z.val).adjoint) - into W = into bEnd
  rw [show bEnd = L * (R * LInv) - W from hNative,map_sub,← hFInv,← hF,map_mul,map_mul]

private theorem smooth_gauge_first_tensor_is_literal_native_connection :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  ∀ (w : ASDConfiguration.SmoothGauge E),
    let X := ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E w);
    ∀ (hX : CovariantSobolev.SmoothTensor F X) (q : P) (v : Tan q),
      EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val X hX q (fun _ => v) =
        S.nativeEnd.val (fun p => (w.map p).toContinuousLinearMap) q v := by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J g A D μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan _ _ w X hX q v
  have e := congrFun (EndHigherCovariantJets.endFirstTensor_full_value E H g S.nativeEnd.val X hX q)
    (fun _ : Fin 1 => v)
  rw [e]
  change S.nativeEnd.val (fun p => (w.map p).toContinuousLinearMap) q
    (FiberBundle.extend (Model 4) v q) - (∑ _ : Fin 0, _) = _
  simp only [FiberBundle.extend_apply_self,Finset.univ_eq_empty,Finset.sum_empty,sub_zero]



set_option maxHeartbeats 3400000 in
theorem the_original_gauge_admits_its_literal_unique_action_on_original_connections :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  let Ad := ASDAdjoint.AdjointModel;
  let AdV := ASDAdjoint.Fiber E;
  let AdMap := Ad →L[ℝ] Ad;
  (∀ a : P,
    @Measurable P AdMap (borel P) (borel AdMap)
      (fun q => ((trivializationAt Ad AdV q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Ad AdV a).symmL ℝ q)) ∧
    @Measurable P AdMap (borel P) (borel AdMap)
      (fun q => ((trivializationAt Ad AdV a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Ad AdV q).symmL ℝ q))) →
  let m := S.order;
  let Config := ASDClosedGraph.Configuration E J S.atlas g μ S.reference S.nativeAdjoint m;
  let Gauge := S.Gauge;
  let W := ASDWeightedGauge.WeakJets E m;
  let Realizes := fun (a : Config) (aa : ASDAdjoint.CovariantTensor E 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref S.nativeAdjoint 1 (m - 1)
      (fun _ => 1) a aa;
  ∃ act : Gauge → Config → Config,
    (∀ u a, ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference S.nativeAdjoint
      S.nativeEnd (fun _ => 1) u a (act u a)) ∧
    (∀ (u : Gauge) (a b : Config),
      ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference S.nativeAdjoint
        S.nativeEnd (fun _ => 1) u a b → b = act u a) ∧
    (∀ (u : Gauge) (a : Config) (aa bb : ASDAdjoint.CovariantTensor E 1) (T : W),
      Realizes a aa → Realizes (act u a) bb →
      ASDWeightedGauge.WeakJetRealization E H g μ Aref S.nativeEnd m u.val.1 u.val.2 T →
      ∀ hm : 0 < m, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (bb q (fun _ => v)) s =
          u.val.1.map q
            (ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) ((u.val.1.map q).symm s)) -
          ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1,by omega⟩ q (fun _ => v)) ((u.val.1.map q).symm s)) ∧
    ASDWeightedGauge.OriginalActionGoal E H S.atlas g μ m J S.reference S.nativeAdjoint S.nativeEnd
 := by
  classical
  intro K disk ν omega S
  dsimp only
  intro hGeom hTan hEnd hAdj
  apply literal_action_of_existence S hGeom hTan hEnd
  intro u a
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  let H := S.endGeometry
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  letI : MeasurableSpace P := borel P
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let DE := S.nativeEnd
  let m := S.order
  let GCore := ASDWeightedGauge.SmoothCore E H S.atlas g μ Aref DE m
  let CCore := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 (m-1)
  let CGraph := ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 (m-1)
  obtain ⟨un,hu⟩ := EndGaugeClosureSequences.gaugeJetSet_sequence E H S.atlas g μ Aref DE m u
  have ha : a.val ∈ closure (range CGraph) := a.property
  obtain ⟨x,hx,hxLim⟩ := mem_closure_iff_seq_limit.mp ha
  choose an han using hx
  have hAn : Tendsto (fun n => CGraph (an n)) atTop (𝓝 a.val) :=
    hxLim.congr (fun n => (han n).symm)
  obtain ⟨t,ht,htLim,hFormula⟩ := same_core_end_action_converges S hGeom hTan hEnd
    (fun a => (hAdj a).1) u un hu a an hAn
  choose bn hbSmooth hbOrb hbValue using fun n =>
    smooth_native_displacement_has_actual_orbifold_lift S hGeom (un n).val (un n).property.2.1
      (un n).property.1 (an n).val.val (t n) (an n).property (ht n) (hFormula n)
  apply paired_config_closure_from_measured_native_action S hGeom u un hu a an hAn
    bn hbSmooth hbOrb
  · intro k hk
    apply (same_adjoint_end_measured_slots S hTan hEnd (fun a => (hAdj a).1) 1 bn hbSmooth k).mp
    have hEq : (fun n => CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g DE.val
      ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
      (fun q => ((ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL).compContinuousMultilinearMap (bn n q)) k) =
      (fun n => CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g DE.val
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1) (t n) k) := by
      funext n
      rw [← hbValue n]
    rw [hEq]
    exact htLim k hk
  · intro n q v s w X D
    rw [show D q (fun _ => v) = _ from smooth_gauge_first_tensor_is_literal_native_connection
      S (un n).val (un n).property.2.1 q v]
    have h := hFormula n q v (w.map q s)
    dsimp only at h
    have hArg : ((un n).val.map q).symm (w.map q s) = s :=
      (w.map q).symm_apply_apply s
    rw [hArg] at h
    have hValue : ASDAdjoint.AdjointFiber.toEnd _ (bn n q (fun _ => v)) (w.map q s) =
        ASDAdjoint.FrobeniusEnd.toEnd _ (t n q (fun _ => v)) (w.map q s) := by
      rw [hbValue n]
      rfl
    rw [hValue,h]
    abel


end KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
