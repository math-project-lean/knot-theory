import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAnchorScalarCoulomb
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Topology.Constructions
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalSobolev
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryConjugation
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndAdjointGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeSobolevLocalization

import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndPlateauLocalization
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalH1L4
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientDeletedAxisH1L4

import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientRegionalH1L4Slabs
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalH1L4

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 100000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

universe u v

section OriginalNativeAdjointCommutatorLeibniz
set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1600000 in
theorem original_smooth_adjoint_section_acts_on_original_smooth_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (s : ASDAdjoint.OriginalSection E), ASDAdjoint.SmoothOriginalSection E s →
      ASDAdjoint.SmoothOriginalSection E (fun q => ASDAdjoint.AdjointFiber.toEnd _ (T q) (s q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := original_actual_SU2_bundle_smooth E
  intro T hT s hs
  have hEnd := J.inclusion_smooth.comp hT
  exact hEnd.clm_bundle_apply hs

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 2600000 in
theorem original_native_induced_adjoint_derivative_of_smooth_commutator
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (B C : ASDAdjoint.Section E),
      ASDAdjoint.SmoothSection E J B → ASDAdjoint.SmoothSection E J C →
      ASDAdjoint.SmoothSection E J (fun q => originalAdjointCommutator (E.Fiber q) (B q) (C q)) →
    ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      D.val (fun p => originalAdjointCommutator (E.Fiber p) (B p) (C p)) q v =
        originalAdjointCommutator (E.Fiber q) (D.val B q v) (C q)+
          originalAdjointCommutator (E.Fiber q) (B q) (D.val C q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A D B C hB hC hBC q v
  let act (T : ASDAdjoint.Section E) (s : ASDAdjoint.OriginalSection E) : ASDAdjoint.OriginalSection E :=
    fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p) (s p)
  let β : ASDAdjoint.Section E := fun p => originalAdjointCommutator (E.Fiber p) (B p) (C p)
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨s,hs,hsw⟩ := original_global_smooth_SU2_section_with_value E q w
  have hBs : ASDAdjoint.SmoothOriginalSection E (act B s) :=
    original_smooth_adjoint_section_acts_on_original_smooth_section E J B hB s hs
  have hCs : ASDAdjoint.SmoothOriginalSection E (act C s) :=
    original_smooth_adjoint_section_acts_on_original_smooth_section E J C hC s hs
  have hBCs : ASDAdjoint.SmoothOriginalSection E (act B (act C s)) :=
    original_smooth_adjoint_section_acts_on_original_smooth_section E J B hB (act C s) hCs
  have hCBs : ASDAdjoint.SmoothOriginalSection E (act C (act B s)) :=
    original_smooth_adjoint_section_acts_on_original_smooth_section E J C hC (act B s) hBs
  have hadd := A.isCovariantDerivativeOnUniv.add (x := q)
    (hBCs.contMDiffAt.mdifferentiableAt (by simp)) (hCBs.neg_section.contMDiffAt.mdifferentiableAt (by simp))
  have hneg := A.isCovariantDerivativeOnUniv.smul_const (x := q) (-1 : ℝ)
    (hCBs.contMDiffAt.mdifferentiableAt (by simp))
  have hneg' : A (-act C (act B s)) q = -(A (act C (act B s)) q) := by
    apply ContinuousLinearMap.ext
    intro u
    have hv := congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q => L u) hneg
    simpa only [neg_one_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply] using hv
  have hsub : A (act B (act C s)-act C (act B s)) q =
      A (act B (act C s)) q-A (act C (act B s)) q := by
    calc
      _ = A (act B (act C s)+ -act C (act B s)) q := by rw [sub_eq_add_neg]
      _ = A (act B (act C s)) q+A (-act C (act B s)) q := hadd
      _ = A (act B (act C s)) q+ -A (act C (act B s)) q := by rw [hneg']
      _ = _ := (sub_eq_add_neg _ _).symm
  have hsubv := congrArg (fun L : TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q => L v) hsub
  simp only [ContinuousLinearMap.sub_apply] at hsubv
  have hDact : A (act β s) q v = A (act B (act C s)) q v-A (act C (act B s)) q v := by
    change A (act B (act C s)-act C (act B s)) q v = _
    exact hsubv
  have hβ := D.property.2 β s hBC hs q v
  change ASDAdjoint.AdjointFiber.toEnd _ (D.val β q v) (s q) =
    A (act β s) q v-ASDAdjoint.AdjointFiber.toEnd _ (β q) (A s q v) at hβ
  rw [hDact,original_adjoint_commutator_toEnd_apply] at hβ
  have hBcs := D.property.2 B (act C s) hB hCs q v
  have hCbs := D.property.2 C (act B s) hC hBs q v
  have hBsval := D.property.2 B s hB hs q v
  have hCsval := D.property.2 C s hC hs q v
  simp only [ASDAdjoint.derivativeAction] at hBcs hCbs hBsval hCsval
  change ASDAdjoint.AdjointFiber.toEnd _ (D.val β q v) w =
    ASDAdjoint.AdjointFiber.toEnd _ (D.val B q v) (ASDAdjoint.AdjointFiber.toEnd _ (C q) w)-
      ASDAdjoint.AdjointFiber.toEnd _ (C q) (ASDAdjoint.AdjointFiber.toEnd _ (D.val B q v) w)+
        (ASDAdjoint.AdjointFiber.toEnd _ (B q) (ASDAdjoint.AdjointFiber.toEnd _ (D.val C q v) w)-
          ASDAdjoint.AdjointFiber.toEnd _ (D.val C q v) (ASDAdjoint.AdjointFiber.toEnd _ (B q) w))
  rw [← hsw,hβ,hBcs,hCbs,hBsval,hCsval]
  simp only [map_sub]
  dsimp only [act] at *
  abel

#print axioms original_smooth_adjoint_section_acts_on_original_smooth_section
#print axioms original_native_induced_adjoint_derivative_of_smooth_commutator
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_INDUCED_ADJOINT_CONNECTION_COMMUTATOR_LEIBNIZ_FROM_ORIGINAL_SMOOTH_SECTION_ACTION_INCLUSION_AND_DEFINING_INDUCED_CONNECTION_PROPERTY_NO_ASSUMED_DERIVATION_IDENTITY_NOT_YET_GENERAL_COMMUTATOR_SMOOTHNESS_OR_SCALAR_SECOND_JET_LEIBNIZ_BOUND_NOT_PASS"
end OriginalNativeAdjointCommutatorLeibniz


section OriginalNativeSmoothCommutator
set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1800000 in
theorem original_actual_fixed_native_adjoint_coordinates_preserve_commutator
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (a q : ASDGeometry.Complement G)
      (hq : q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet)
      (B C : ASDAdjoint.Fiber E q),
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearEquivAt ℝ q hq
        (originalAdjointCommutator (E.Fiber q) B C) =
      originalAdjointCommutator ASDSectors.SU2Model
        ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearEquivAt ℝ q hq B)
        ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearEquivAt ℝ q hq C) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a q hq B C
  simp only [original_actual_native_adjoint_trivialization_equals_unitary_conjugation]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  let U := J.unitaryFrame a q hq
  change U (ASDAdjoint.AdjointFiber.toEnd _ B (ASDAdjoint.AdjointFiber.toEnd _ C (U.symm x))-
      ASDAdjoint.AdjointFiber.toEnd _ C (ASDAdjoint.AdjointFiber.toEnd _ B (U.symm x))) =
    U (ASDAdjoint.AdjointFiber.toEnd _ B (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ C (U.symm x)))))-
      U (ASDAdjoint.AdjointFiber.toEnd _ C (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ B (U.symm x)))))
  simp only [map_sub,LinearIsometryEquiv.symm_apply_apply]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2500000 in
theorem original_native_smooth_adjoint_commutator_is_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (B C : ASDAdjoint.Section E),
      ASDAdjoint.SmoothSection E J B → ASDAdjoint.SmoothSection E J C →
      ASDAdjoint.SmoothSection E J (fun q => originalAdjointCommutator (E.Fiber q) (B q) (C q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro B C hB hC
  intro a
  apply (contMDiffAt_section a).mpr
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  have hb := (contMDiffAt_section a).mp (hB a)
  have hc := (contMDiffAt_section a).mp (hC a)
  have hbilin := ((originalAdjointCommutatorFamily ASDSectors.SU2Model).contMDiffAt.comp a hb).clm_apply hc
  apply hbilin.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a)] with q hq
  exact original_actual_fixed_native_adjoint_coordinates_preserve_commutator E J a q hq (B q) (C q)

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 2000000 in
theorem original_native_induced_adjoint_commutator_Leibniz
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (B C : ASDAdjoint.Section E),
      ASDAdjoint.SmoothSection E J B → ASDAdjoint.SmoothSection E J C →
    ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      D.val (fun p => originalAdjointCommutator (E.Fiber p) (B p) (C p)) q v =
        originalAdjointCommutator (E.Fiber q) (D.val B q v) (C q)+
          originalAdjointCommutator (E.Fiber q) (B q) (D.val C q v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A D B C hB hC q v
  exact original_native_induced_adjoint_derivative_of_smooth_commutator E J A D B C hB hC
    (original_native_smooth_adjoint_commutator_is_smooth E J B C hB hC) q v

#print axioms original_actual_fixed_native_adjoint_coordinates_preserve_commutator
#print axioms original_native_smooth_adjoint_commutator_is_smooth
#print axioms original_native_induced_adjoint_commutator_Leibniz
run_cmd Lean.logInfo "AGY30:ACTUAL_SAME_NATIVE_ADJOINT_GEOMETRY_SMOOTH_COMMUTATOR_CLOSURE_FROM_LITERAL_UNITARY_FRAME_COORDINATES_AND_INDUCED_CONNECTION_LEIBNIZ_NO_EXTRA_BRACKET_SMOOTHNESS_OR_DERIVATION_ASSUMPTION_NOT_SECOND_SCALAR_JET_L2_LY_INVERSE_YET_NOT_PASS"
end OriginalNativeSmoothCommutator


section OriginalModelMatrixCommutator
set_option maxHeartbeats 600000 in
theorem original_model_matrix_is_actual_end_matrix (T : ASDAdjoint.AdjointModel) :
    ASDAdjoint.modelMatrix T =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
          (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model T).toLinearMap := by
  ext i j
  simp [ASDAdjoint.modelMatrix,LinearMap.toMatrix_apply]

set_option maxHeartbeats 1000000 in
theorem original_model_matrix_literal_commutator (A B : ASDAdjoint.AdjointModel) :
    ASDAdjoint.modelMatrix (originalAdjointCommutator ASDSectors.SU2Model A B) =
      ASDAdjoint.modelMatrix A*ASDAdjoint.modelMatrix B-ASDAdjoint.modelMatrix B*ASDAdjoint.modelMatrix A := by
  rw [original_model_matrix_is_actual_end_matrix,original_model_matrix_is_actual_end_matrix A,
    original_model_matrix_is_actual_end_matrix B]
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      ((ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A).toLinearMap*
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B).toLinearMap-
       (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model B).toLinearMap*
        (ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model A).toLinearMap) = _
  rw [map_sub,LinearMap.toMatrix_mul,LinearMap.toMatrix_mul]

#print axioms original_model_matrix_is_actual_end_matrix
#print axioms original_model_matrix_literal_commutator
run_cmd do
  let env ← Lean.getEnv
  for n in [`KnotHolonomy.ProofExecution20261113.AdjointModelIdentification.modelIdentification,
      `KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.bracketCoordinates,
      `KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toMatrix_bracketCoordinates,
      `LinearMap.exists_leftInverse_of_injective,`LinearMap.leftInverse] do
    Lean.logInfo m!"AGY30:ACTUAL_MODEL_RECONSTRUCTION_API:{n}:{env.contains n}:NOT_PASS"
end OriginalModelMatrixCommutator


section OriginalLiteralAdjointModelCoefficientRecovery
open KnotHolonomy.Dots.Development.SingularAnalysis

set_option maxHeartbeats 1000000 in
theorem original_hilbert_su2_bracket_has_zero_common_kernel
    (p : SU2HilbertTrace.HilbertSU2)
    (h : ∀ q, SU2HilbertTrace.bracketCoordinates p q = 0) : p = 0 := by
  have h0 := congrArg (fun x : SU2HilbertTrace.HilbertSU2 => x.snd)
    (h (WithLp.toLp 2 ((1 : ℝ),(0 : ℂ))))
  change (2 : ℂ)*Complex.I*((p.fst : ℂ)*0-(1 : ℂ)*p.snd) = 0 at h0
  have h0' : (2 : ℂ)*Complex.I*(-p.snd) = 0 := by
    simpa only [mul_zero,one_mul,zero_sub] using h0
  have hI : (2 : ℂ)*Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hsnd : p.snd = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left hI)
  have h1 := congrArg (fun x : SU2HilbertTrace.HilbertSU2 => x.snd)
    (h (WithLp.toLp 2 ((0 : ℝ),(1 : ℂ))))
  change (2 : ℂ)*Complex.I*((p.fst : ℂ)*1-(0 : ℂ)*p.snd) = 0 at h1
  have h1' : (2 : ℂ)*Complex.I*(p.fst : ℂ) = 0 := by
    simpa only [mul_one,zero_mul,sub_zero] using h1
  have hfst' : (p.fst : ℂ) = 0 := (mul_eq_zero.mp h1').resolve_left hI
  have hfst : p.fst = 0 := by exact_mod_cast hfst'
  apply WithLp.ofLp_injective
  exact Prod.ext hfst hsnd

set_option maxHeartbeats 1400000 in
theorem original_literal_model_identification_preserves_commutator
    (e : ASDAdjoint.ModelIdentification) (A B : ASDAdjoint.AdjointModel) :
    e.val (originalAdjointCommutator ASDSectors.SU2Model A B) =
      SU2HilbertTrace.bracketCoordinates (e.val A) (e.val B) := by
  apply SU2HilbertTrace.toActual.injective
  apply Subtype.val_injective
  change SU2HilbertTrace.toMatrix (e.val (originalAdjointCommutator ASDSectors.SU2Model A B)) =
    SU2HilbertTrace.toMatrix (SU2HilbertTrace.bracketCoordinates (e.val A) (e.val B))
  rw [e.property,SU2HilbertTrace.toMatrix_bracketCoordinates,e.property,e.property,
    original_model_matrix_literal_commutator]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1800000 in
theorem original_model_adjoint_commutator_family_injective_from_literal_identification
    (e : ASDAdjoint.ModelIdentification) :
    Function.Injective (originalAdjointCommutatorFamily ASDSectors.SU2Model) := by
  have hker : ∀ A : ASDAdjoint.AdjointModel,
      (∀ B, originalAdjointCommutator ASDSectors.SU2Model A B = 0) → A = 0 := by
    intro A hA
    have hp : e.val A = 0 := original_hilbert_su2_bracket_has_zero_common_kernel (e.val A) (fun q => by
      have hq := original_literal_model_identification_preserves_commutator e A (e.val.symm q)
      rw [e.val.apply_symm_apply,hA,map_zero] at hq
      exact hq.symm)
    apply e.val.injective
    simpa only [map_zero] using hp
  intro A B hAB
  have hd : originalAdjointCommutatorFamily ASDSectors.SU2Model (A-B) = 0 := by
    rw [map_sub,hAB,sub_self]
  have hz := hker (A-B) (fun T => by
    have ht := congrArg (fun L : ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel => L T) hd
    exact ht)
  exact sub_eq_zero.mp hz

def originalModelAdjointCoefficientRecovery :
    (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel) →L[ℝ] ASDAdjoint.AdjointModel :=
  (originalAdjointCommutatorFamily ASDSectors.SU2Model).toLinearMap.leftInverse.toContinuousLinearMap

theorem originalModelAdjointCoefficientRecovery_full_value :
    originalModelAdjointCoefficientRecovery =
      (originalAdjointCommutatorFamily ASDSectors.SU2Model).toLinearMap.leftInverse.toContinuousLinearMap := rfl

theorem original_model_adjoint_coefficient_recovery_value
    (e : ASDAdjoint.ModelIdentification) (A : ASDAdjoint.AdjointModel) :
    originalModelAdjointCoefficientRecovery (originalAdjointCommutatorFamily ASDSectors.SU2Model A) = A := by
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr
    (original_model_adjoint_commutator_family_injective_from_literal_identification e)) A

#print axioms original_hilbert_su2_bracket_has_zero_common_kernel
#print axioms original_literal_model_identification_preserves_commutator
#print axioms original_model_adjoint_commutator_family_injective_from_literal_identification
#print axioms originalModelAdjointCoefficientRecovery
#print axioms original_model_adjoint_coefficient_recovery_value
run_cmd Lean.logInfo "AGY30:LITERAL_SU2_MODEL_COMMUTATOR_IS_FAITHFUL_AND_FIXED_LINEAR_COEFFICIENT_RECOVERY_WORKS_FOR_THE_SAME_LITERAL_MODEL_IDENTIFICATION_EXISTING_MODEL_DATA_PARENT_IMPORT_REQUEST_PENDING_NOT_CLAIMING_ACTUAL_UNCONDITIONAL_RAW_COEFFICIENT_SMOOTHNESS_OR_INVERSE_NOT_PASS"
end OriginalLiteralAdjointModelCoefficientRecovery


section OriginalFiniteBasisOperatorAssembly
universe w z
def originalFiniteBasisOperatorAssembly
    {ι : Type u} [Fintype ι]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Basis ι ℝ E) : (ι → F) →L[ℝ] (E →L[ℝ] F) := by
  let L : (ι → F) →ₗ[ℝ] (E →L[ℝ] F) := {
    toFun := fun v => (b.constr ℝ v).toContinuousLinearMap
    map_add' := by
      intro v w
      apply ContinuousLinearMap.ext
      intro x
      change b.constr ℝ (v+w) x = b.constr ℝ v x+b.constr ℝ w x
      rw [map_add]
      rfl
    map_smul' := by
      intro c v
      apply ContinuousLinearMap.ext
      intro x
      change b.constr ℝ (c•v) x = c•b.constr ℝ v x
      rw [map_smul]
      rfl }
  exact L.toContinuousLinearMap

theorem originalFiniteBasisOperatorAssembly_full_value
    {ι : Type u} [Fintype ι]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Basis ι ℝ E) (v : ι → F) (x : E) :
    originalFiniteBasisOperatorAssembly b v x = ∑ i : ι, b.repr x i • v i := by
  exact b.constr_apply_fintype ℝ v x

theorem originalFiniteBasisOperatorAssembly_basis_value
    {ι : Type u} [Fintype ι]
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (b : Basis ι ℝ E) (v : ι → F) (i : ι) :
    originalFiniteBasisOperatorAssembly b v (b i) = v i := b.constr_basis ℝ v i

#print axioms originalFiniteBasisOperatorAssembly
#print axioms originalFiniteBasisOperatorAssembly_full_value
end OriginalFiniteBasisOperatorAssembly


section OriginalNativeCoefficientSmoothnessFromCommutators
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2600000 in
theorem original_global_smooth_adjoint_section_with_fixed_frame_coordinate_germ
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (a : ASDGeometry.Complement G) (ξ : ASDAdjoint.AdjointModel),
    ∃ T : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J T ∧
      ∀ᶠ q in 𝓝 a, (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
        (⟨q,T q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))).2 = ξ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a ξ
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let σ : ASDAdjoint.Section E := fun q => e.symm q ξ
  have hlocal : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun q => (⟨q,σ q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) e.baseSet := by
    intro q hq
    apply ((e.contMDiffAt_section_iff hq).mpr ?_).contMDiffWithinAt
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
    change (e (⟨x,e.symm x ξ⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))).2 = ξ
    exact congrArg Prod.snd (e.apply_mk_symm hx ξ)
  obtain ⟨T,hT,hgerm⟩ := original_local_smooth_section_has_global_germ
    (F := ASDAdjoint.AdjointModel) (V := ASDAdjoint.Fiber E) e.baseSet e.open_baseSet a
      (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a) σ hlocal
  refine ⟨T,hT,?_⟩
  filter_upwards [hgerm,e.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a)] with q hq hbase
  rw [hq]
  change (e (⟨q,e.symm q ξ⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))).2 = ξ
  exact congrArg Prod.snd (e.apply_mk_symm hbase ξ)

set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 5000000 in
theorem original_native_adjoint_coefficient_smooth_from_its_actual_smooth_commutators
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (eModel : ASDAdjoint.ModelIdentification) (S : ASDAdjoint.Section E),
      (∀ T : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J T →
        ASDAdjoint.SmoothSection E J (fun q => originalAdjointCommutator (E.Fiber q) (S q) (T q))) →
      ASDAdjoint.SmoothSection E J S := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro eModel S hComm
  classical
  intro a
  apply (contMDiffAt_section a).mpr
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let b := Module.finBasis ℝ ASDAdjoint.AdjointModel
  have hFrame (i : Fin (Module.finrank ℝ ASDAdjoint.AdjointModel)) :=
    original_global_smooth_adjoint_section_with_fixed_frame_coordinate_germ E J a (b i)
  choose T hT hTcoord using hFrame
  let γ := fun q (i : Fin (Module.finrank ℝ ASDAdjoint.AdjointModel)) =>
    (e (⟨q,originalAdjointCommutator (E.Fiber q) (S q) (T i q)⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))).2
  have hPi : ContMDiffAt (𝓡 4) 𝓘(ℝ,Fin (Module.finrank ℝ ASDAdjoint.AdjointModel) → ASDAdjoint.AdjointModel) ∞ γ a :=
    contMDiffAt_pi_space.mpr (fun i => (contMDiffAt_section a).mp ((hComm (T i) (hT i)) a))
  let Aop := originalFiniteBasisOperatorAssembly (F := ASDAdjoint.AdjointModel) b
  have hAssemble := Aop.contMDiffAt.comp a hPi
  have hRecover := originalModelAdjointCoefficientRecovery.contMDiffAt.comp a hAssemble
  apply hRecover.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a),
    Filter.eventually_all.mpr hTcoord] with q hq hcoords
  have hlin : (Aop (γ q)).toLinearMap =
      (originalAdjointCommutatorFamily ASDSectors.SU2Model
        ((e (⟨q,S q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))).2)).toLinearMap := by
    apply b.ext
    intro i
    change Aop (γ q) (b i) = _
    rw [show Aop (γ q) (b i) = γ q i from originalFiniteBasisOperatorAssembly_basis_value b (γ q) i]
    have hc := original_actual_fixed_native_adjoint_coordinates_preserve_commutator E J a q hq (S q) (T i q)
    change γ q i = originalAdjointCommutatorFamily ASDSectors.SU2Model
      ((e (⟨q,S q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))).2)
      ((e (⟨q,T i q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))).2) at hc
    rw [hcoords i] at hc
    exact hc
  have hMat : Aop (γ q) = originalAdjointCommutatorFamily ASDSectors.SU2Model
      ((e (⟨q,S q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))).2) := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : ASDAdjoint.AdjointModel →ₗ[ℝ] ASDAdjoint.AdjointModel => L v) hlin
  change (e (⟨q,S q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))).2 =
    originalModelAdjointCoefficientRecovery (Aop (γ q))
  rw [hMat]
  exact (original_model_adjoint_coefficient_recovery_value eModel _).symm

#print axioms original_global_smooth_adjoint_section_with_fixed_frame_coordinate_germ
#print axioms original_native_adjoint_coefficient_smooth_from_its_actual_smooth_commutators
run_cmd Lean.logInfo "AGY30:NATIVE_ADJOINT_SECTION_SMOOTHNESS_RECOVERED_FROM_ACTUAL_SMOOTH_COMMUTATORS_USING_GLOBAL_SMOOTH_FIXED_FRAME_GERMS_AND_LITERAL_MODEL_RECOVERY_EXISTING_MODEL_DATA_PARENT_IMPORT_REQUEST_PENDING_NOT_YET_ACTUAL_AREF_SMOOTHNESS_OR_SCALAR_LY_INVERSE_NOT_PASS"
end OriginalNativeCoefficientSmoothnessFromCommutators


section OriginalNativeConnectionDifferenceCoefficientSmooth
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2400000 in
theorem original_native_directional_adjoint_derivative_of_smooth_section_is_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (σ : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J σ →
    ∀ (Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ASDAdjoint.SmoothSection E J (fun q => D.val σ q (Y q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A D σ hσ Y hY
  have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ((∞ : ℕ∞ω)+1)
      (fun q => (⟨q,σ q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) Set.univ := by
    simpa using hσ.contMDiffOn
  have hDOn := D.property.1.contMDiff.contMDiff hσOn
  have hD : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4 →L[ℝ] ASDAdjoint.AdjointModel)) ∞
      (fun q => (⟨q,D.val σ q⟩ : TotalSpace (Model 4 →L[ℝ] ASDAdjoint.AdjointModel)
        (fun q => TangentSpace (𝓡 4) q →L[ℝ] ASDAdjoint.Fiber E q))) :=
    contMDiffOn_univ.mp hDOn
  exact hD.clm_bundle_apply hY

set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 3200000 in
theorem original_actual_adjoint_connection_difference_has_smooth_directional_coefficient
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (eModel : ASDAdjoint.ModelIdentification) (Aref : E.NativeConnection)
      (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
      (Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ASDAdjoint.SmoothSection E J (fun q => a q (fun _ => Y q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro eModel Aref Dref a DA Y hY
  apply original_native_adjoint_coefficient_smooth_from_its_actual_smooth_commutators E J eModel
    (fun q => a q (fun _ => Y q))
  intro T hT
  have hA := original_native_directional_adjoint_derivative_of_smooth_section_is_smooth
    E J (ASDAdjoint.addToConnection E Aref a) DA T hT Y hY
  have hR := original_native_directional_adjoint_derivative_of_smooth_section_is_smooth
    E J Aref Dref T hT Y hY
  have he : (fun q => originalAdjointCommutator (E.Fiber q) (a q (fun _ => Y q)) (T q)) =
      (fun q => DA.val T q (Y q))-(fun q => Dref.val T q (Y q)) := by
    funext q
    apply eq_sub_iff_add_eq.mpr
    exact (add_comm _ _).trans
      (original_actual_native_adjoint_perturbation_value E J Aref a Dref DA T hT q (Y q)).symm
  rw [he]
  exact hA.sub_section hR

#print axioms original_native_directional_adjoint_derivative_of_smooth_section_is_smooth
#print axioms original_actual_adjoint_connection_difference_has_smooth_directional_coefficient
run_cmd Lean.logInfo "AGY30:ORIGINAL_NATIVE_SMOOTH_INDUCED_DA_AND_DREF_RECOVER_AREF_DIRECTIONAL_COEFFICIENT_SMOOTHNESS_FROM_THEIR_LITERAL_DIFFERENCE_NOT_ASSUMED_AREF_SMOOTH_EXISTING_LITERAL_MODEL_DATA_PARENT_IMPORT_PENDING_NOT_FULL_NATIVE_TENSOR_SMOOTHNESS_PHYSICAL_DERIVATIVE_IDENTIFICATION_OR_SCALAR_LY_INVERSE_NOT_PASS"
end OriginalNativeConnectionDifferenceCoefficientSmooth


section OriginalNativeConnectionDifferenceOneFormSmooth
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 3600000 in
theorem original_actual_adjoint_connection_difference_oneform_is_native_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (eModel : ASDAdjoint.ModelIdentification) (Aref : E.NativeConnection)
      (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a)),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro eModel Aref Dref a DA
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J a).mpr
  intro U hU Y hY q hq
  obtain ⟨Z,hZ,hgerm⟩ := original_local_smooth_section_has_global_germ
    (F := Model 4) (V := TangentSpace (𝓡 4) (M := ASDGeometry.Complement G))
      U hU q hq (Y 0) (hY 0)
  have hc := original_actual_adjoint_connection_difference_has_smooth_directional_coefficient
    E J eModel Aref Dref a DA Z hZ
  apply ((hc q).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hgerm] with x hx
  have hv : (fun _ : Fin 1 => Z x) = (fun j : Fin 1 => Y j x) := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact hx
  exact congrArg (fun v => (⟨x,a x v⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) hv.symm

#print axioms original_actual_adjoint_connection_difference_oneform_is_native_smooth
run_cmd Lean.logInfo "AGY30:ORIGINAL_AREF_NATIVE_ONEFORM_SMOOTHNESS_DERIVED_FROM_SAME_TWO_GIVEN_SMOOTH_INDUCED_ADJOINT_CONNECTIONS_WITH_LITERAL_MODEL_IDENTIFICATION_NO_ASSUMED_AREF_SMOOTHNESS_OR_EXTRA_SOBOLEV_ORDER_MODEL_PARENT_IMPORT_PENDING_NOT_PHYSICAL_HIGHER_JET_IDENTIFICATION_OR_SCALAR_LY_INVERSE_NOT_PASS"
end OriginalNativeConnectionDifferenceOneFormSmooth


section OriginalOneFormFirstNativeJetValue
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2600000 in
theorem original_adjoint_oneform_first_native_jet_on_two_smooth_fields
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (a : ASDAdjoint.CovariantTensor E 1)
      (ha : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a)
      (X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
    ∀ q : ASDGeometry.Complement G,
      AdjointHigherCovariantJets.smoothJetTensor E J g A D a ha 1 q ![X q,Y q] =
        D.val (fun p => a p (fun _ => Y p)) q (X q)-
          a q (fun _ => CovariantSobolev.leviCivitaFormula g Y X q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D a ha X Y hX hY q
  let Fields : Fin 2 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) := ![X,Y]
  have hFields (i : Fin 2) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,Fields i p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) Set.univ := by
    fin_cases i
    · exact hX.contMDiffOn
    · exact hY.contMDiffOn
  have he := AdjointHigherCovariantJets.iteratedCovariantJet_eq_smoothJetTensor_on E J g A D a ha
    1 Set.univ isOpen_univ Fields hFields q (Set.mem_univ q)
  have hSlots : (fun i : Fin 2 => Fields i q) = ![X q,Y q] := by
    funext i
    fin_cases i <;> rfl
  change CovariantSobolev.iteratedCovariantJet ASDAdjoint.AdjointModel g D.val a 1 Fields q =
    AdjointHigherCovariantJets.smoothJetTensor E J g A D a ha 1 q (fun i : Fin 2 => Fields i q) at he
  rw [hSlots] at he
  have htail : (fun i : Fin 1 => Fields i.succ) = (fun _ : Fin 1 => Y) := by
    funext i
    fin_cases i
    rfl
  have hzero : Fields 0 = X := rfl
  have htailValue (i : Fin 1) : Fields i.succ = Y := by
    fin_cases i
    rfl
  have hupdate : Function.update (fun _ : Fin 1 => Y) 0 (CovariantSobolev.leviCivitaFormula g Y X) =
      (fun _ : Fin 1 => CovariantSobolev.leviCivitaFormula g Y X) := by
    funext i
    fin_cases i
    simp
  have h := he.symm
  change AdjointHigherCovariantJets.smoothJetTensor E J g A D a ha 1 q ![X q,Y q] =
    D.val (fun p => a p (fun i : Fin 1 => Fields i.succ p)) q (Fields 0 q)-
      ∑ i : Fin 1, a q (fun j : Fin 1 =>
        Function.update (fun i : Fin 1 => Fields i.succ) i
          (CovariantSobolev.leviCivitaFormula g (Fields i.succ) (Fields 0)) j q) at h
  simp only [htailValue,hzero,Fin.sum_univ_one,hupdate] at h
  exact h

#print axioms original_adjoint_oneform_first_native_jet_on_two_smooth_fields
end OriginalOneFormFirstNativeJetValue


section OriginalScalarSecondJetFullCovariantLeibniz
set_option synthInstance.maxHeartbeats 250000 in
set_option maxHeartbeats 4200000 in
theorem original_actual_scalar_second_native_jet_difference_full_covariant_Leibniz
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (eModel : ASDAdjoint.ModelIdentification) (g : ASDGeometry.Metric G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a)),
    let ha := original_actual_adjoint_connection_difference_oneform_is_native_smooth E J eModel Aref Dref a DA;
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
    ∀ p : ASDGeometry.Complement G,
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g DA.val T 2 p ![X p,Y p]-
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g Dref.val T 2 p ![X p,Y p] =
        originalAdjointCommutator (E.Fiber p)
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref a ha 1 p ![X p,Y p]) (T p 0)+
        originalAdjointCommutator (E.Fiber p) (a p (fun _ => Y p))
          (Dref.val (fun q => T q 0) p (X p))+
        originalAdjointCommutator (E.Fiber p) (a p (fun _ => X p))
          (Dref.val (fun q => T q 0) p (Y p))+
        originalAdjointCommutator (E.Fiber p) (a p (fun _ => X p))
          (originalAdjointCommutator (E.Fiber p) (a p (fun _ => Y p)) (T p 0)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro eModel g Aref Dref a DA
  dsimp only
  intro T hT X Y hX hY p
  let ha := original_actual_adjoint_connection_difference_oneform_is_native_smooth E J eModel Aref Dref a DA
  have hYcoeff := original_actual_adjoint_connection_difference_has_smooth_directional_coefficient
    E J eModel Aref Dref a DA Y hY
  have hσ := original_smooth_scalar_tensor_section E J T hT
  have hLeib := original_native_induced_adjoint_commutator_Leibniz E J Aref Dref
    (fun q => a q (fun _ => Y q)) (fun q => T q 0) hYcoeff hσ p (X p)
  have hfirst := original_adjoint_oneform_first_native_jet_on_two_smooth_fields
    E J g Aref Dref a ha X Y hX hY p
  have hda : Dref.val (fun q => a q (fun _ => Y q)) p (X p) =
      AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref a ha 1 p ![X p,Y p]+
        a p (fun _ => CovariantSobolev.leviCivitaFormula g Y X p) :=
    sub_eq_iff_eq_add.mp hfirst.symm
  have hsecond := original_actual_scalar_second_native_jet_connection_difference_value
    E J g Aref Dref a DA T hT X Y hX hY p
  rw [hLeib,hda] at hsecond
  have hAdd := congrArg (fun L : ASDAdjoint.Fiber E p →L[ℝ] ASDAdjoint.Fiber E p => L (T p 0))
    ((originalAdjointCommutatorFamily (E.Fiber p)).map_add
      (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref a ha 1 p ![X p,Y p])
      (a p (fun _ => CovariantSobolev.leviCivitaFormula g Y X p)))
  simp only [ContinuousLinearMap.add_apply] at hAdd
  change originalAdjointCommutator (E.Fiber p)
      (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref a ha 1 p ![X p,Y p]+
        a p (fun _ => CovariantSobolev.leviCivitaFormula g Y X p)) (T p 0) =
    originalAdjointCommutator (E.Fiber p)
      (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref a ha 1 p ![X p,Y p]) (T p 0)+
    originalAdjointCommutator (E.Fiber p)
      (a p (fun _ => CovariantSobolev.leviCivitaFormula g Y X p)) (T p 0) at hAdd
  rw [hAdd] at hsecond
  exact hsecond.trans (by abel)

#print axioms original_actual_scalar_second_native_jet_difference_full_covariant_Leibniz
run_cmd Lean.logInfo "AGY30:ACTUAL_SCALAR_SECOND_NATIVE_JET_DIFFERENCE_IS_DREF_A_COMMUTATOR_PLUS_BOTH_MIXED_TERMS_PLUS_QUADRATIC_COMMUTATOR_ORIGINAL_LC_CORRECTION_CANCELS_BY_DERIVED_SAME_NATIVE_LEIBNIZ_AND_AREF_SMOOTHNESS_LITERAL_MODEL_PARENT_IMPORT_PENDING_NOT_YET_GLOBAL_L2_LY_BOUNDED_OPERATOR_PHYSICAL_GREEN_INVERSE_NOT_PASS"
end OriginalScalarSecondJetFullCovariantLeibniz


-- The single full theorem fixed in CONTRACT.json is still under construction.
end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
