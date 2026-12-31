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

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

universe u v

section OriginalConnectionPerturbationDerivativeAction

set_option maxHeartbeats 300000 in
/-- Affine perturbation of the original connection changes its actual
induced derivative by the literal endomorphism commutator on every
original test section. No smoothness or comparison operator is assumed
for this algebraic identity. -/
theorem original_connection_perturbation_derivative_action
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (A : E.NativeConnection) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (a : ASDAdjoint.CovariantTensor E 1) (T : ASDAdjoint.Section E)
      (s : ASDAdjoint.OriginalSection E) (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      ASDAdjoint.derivativeAction E (ASDAdjoint.addToConnection E A a) T s q v =
        ASDAdjoint.derivativeAction E A T s q v+
        ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v))
          (ASDAdjoint.AdjointFiber.toEnd _ (T q) (s q))-
        ASDAdjoint.AdjointFiber.toEnd _ (T q)
          (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) (s q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a T s q v
  simp only [ASDAdjoint.derivativeAction,ASDAdjoint.addToConnection_apply,map_add]
  abel

#print axioms original_connection_perturbation_derivative_action
set_option maxHeartbeats 300000 in
/-- The actual two accepted native adjoint connections satisfy the same
commutator action, by their defining equality with the original bundle
derivatives. No chosen replacement connection is introduced. -/
theorem original_actual_induced_perturbation_action
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (A : E.NativeConnection) (a : ASDAdjoint.CovariantTensor E 1)
    (Dref : ASDAdjoint.NativeAdjointConnection E J A)
    (Da : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E A a)) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (T : ASDAdjoint.Section E) (s : ASDAdjoint.OriginalSection E),
      ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E s →
    ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      ASDAdjoint.AdjointFiber.toEnd _ (Da.val T q v) (s q) =
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) (s q)+
        ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v))
          (ASDAdjoint.AdjointFiber.toEnd _ (T q) (s q))-
        ASDAdjoint.AdjointFiber.toEnd _ (T q)
          (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) (s q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T s hT hs q v
  rw [Da.property.2 T s hT hs q v,original_connection_perturbation_derivative_action,
    ← Dref.property.2 T s hT hs q v]

#print axioms original_actual_induced_perturbation_action
run_cmd Lean.logInfo "AGY30:ORIGINAL_AFFINE_CONNECTION_PERTURBATION_HAS_LITERAL_NATIVE_DERIVATIVE_ACTION_COMMUTATOR_ON_SAME_BUNDLE_TEST_SECTIONS_NOT_BOUNDED_AC_OPERATOR_NOT_PASS"
end OriginalConnectionPerturbationDerivativeAction

section OriginalAdjointFiberCommutator
variable (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

/-- Literal composition commutator in the SAME traceless skew-Hermitian
adjoint fiber, with its given normalized Frobenius norm. -/
def originalAdjointCommutator (A B : ASDAdjoint.AdjointFiber V) : ASDAdjoint.AdjointFiber V := by
  let A0 := ASDAdjoint.AdjointFiber.toEnd V A
  let B0 := ASDAdjoint.AdjointFiber.toEnd V B
  have hA : star A0 = -A0 := by
    have h := A.property.1
    change star A0 = -A0 at h
    exact h
  have hB : star B0 = -B0 := by
    have h := B.property.1
    change star B0 = -B0 at h
    exact h
  refine ⟨(A0.comp B0-B0.comp A0 : ASDAdjoint.FrobeniusEnd V),?_,?_⟩
  · change star (A0*B0-B0*A0) = -(A0*B0-B0*A0)
    rw [star_sub,star_mul,star_mul,hA,hB]
    simp only [neg_mul_neg,neg_sub]
  · change LinearMap.trace ℂ V
      (A0.toLinearMap*B0.toLinearMap-B0.toLinearMap*A0.toLinearMap) = 0
    rw [map_sub,LinearMap.trace_mul_comm,sub_self]

theorem original_adjoint_commutator_toEnd_apply (A B : ASDAdjoint.AdjointFiber V) (x : V) :
    ASDAdjoint.AdjointFiber.toEnd V (originalAdjointCommutator V A B) x =
      ASDAdjoint.AdjointFiber.toEnd V A (ASDAdjoint.AdjointFiber.toEnd V B x)-
        ASDAdjoint.AdjointFiber.toEnd V B (ASDAdjoint.AdjointFiber.toEnd V A x) := rfl

#print axioms originalAdjointCommutator
run_cmd Lean.logInfo "AGY30:LITERAL_NATIVE_ENDOMORPHISM_COMMUTATOR_LIES_IN_SAME_TRACELESS_SKEW_HERMITIAN_ADJOINT_FIBER_WITH_UNCHANGED_FROBENIUS_NORM_NOT_OPERATOR_ESTIMATE_NOT_PASS"
end OriginalAdjointFiberCommutator

section OriginalSmoothSU2TestSectionValues

set_option maxHeartbeats 300000 in
/-- The actual restricted original SU2 bundle retains its actual
ambient smooth vector-bundle structure under the same open inclusion. -/
theorem original_actual_SU2_bundle_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffVectorBundle ∞ ASDSectors.SU2Model E.Fiber (𝓡 4) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let f : C^∞⟮𝓡 4, ASDGeometry.Complement G; 𝓡 4, Completion.Ambient disk⟯ :=
    ⟨Subtype.val,contMDiff_subtype_val⟩
  exact ContMDiffVectorBundle.pullback ASDSectors.SU2Model E.AmbientFiber (𝓡 4) f

set_option maxHeartbeats 600000 in
/-- Every vector of the actual original SU2 fiber is the exact value
of a globally smooth original test section on the same complement. -/
theorem original_global_smooth_SU2_section_with_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (q : ASDGeometry.Complement G) (v : E.Fiber q),
      ∃ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s ∧ s q = v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := original_actual_SU2_bundle_smooth E
  intro q v
  obtain ⟨U,hU,hs⟩ := FiberBundle.exists_contMDiffOn_extend (𝓡 4) ASDSectors.SU2Model v (k := ∞)
  have hq : q ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨s,hs,hgerm⟩ := original_local_smooth_section_has_global_germ
    (F := ASDSectors.SU2Model) (V := E.Fiber) (interior U) isOpen_interior q hq
    (FiberBundle.extend ASDSectors.SU2Model v) (hs.mono interior_subset)
  have hpoint : q ∈ {p : ASDGeometry.Complement G | s p = FiberBundle.extend ASDSectors.SU2Model v p} :=
    mem_of_mem_nhds hgerm
  exact ⟨s,hs,hpoint.trans (FiberBundle.extend_apply_self _ _)⟩

#print axioms original_actual_SU2_bundle_smooth
#print axioms original_global_smooth_SU2_section_with_value
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_SU2_BUNDLE_SMOOTH_PULLBACK_AND_GLOBAL_NATIVE_TEST_SECTION_WITH_EVERY_ACTUAL_FIBER_VALUE_NOT_PASS"
end OriginalSmoothSU2TestSectionValues

section OriginalNativeAdjointPerturbationValue

set_option maxHeartbeats 600000 in
/-- The actual induced derivative differs from the actual reference
derivative by the same native adjoint commutator, as a fiber value. -/
theorem original_actual_native_adjoint_perturbation_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (A : E.NativeConnection) (a : ASDAdjoint.CovariantTensor E 1)
    (Dref : ASDAdjoint.NativeAdjointConnection E J A)
    (Da : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E A a)) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ T : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J T →
    ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      Da.val T q v = Dref.val T q v+originalAdjointCommutator (E.Fiber q) (a q (fun _ => v)) (T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT q v
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨s,hs,hsw⟩ := original_global_smooth_SU2_section_with_value E q w
  have h := original_actual_induced_perturbation_action E J A a Dref Da T s hT hs q v
  change ASDAdjoint.AdjointFiber.toEnd _ (Da.val T q v) w =
    ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) w+
      ASDAdjoint.AdjointFiber.toEnd _ (originalAdjointCommutator (E.Fiber q) (a q (fun _ => v)) (T q)) w
  rw [original_adjoint_commutator_toEnd_apply]
  calc
    _ = ASDAdjoint.AdjointFiber.toEnd _ (Dref.val T q v) w+
        ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) (ASDAdjoint.AdjointFiber.toEnd _ (T q) w)-
        ASDAdjoint.AdjointFiber.toEnd _ (T q) (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) w) := by
      simpa only [hsw] using h
    _ = _ := by abel

#print axioms original_actual_native_adjoint_perturbation_value
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_INDUCED_ADJOINT_CONNECTION_EQUALS_SAME_REFERENCE_DERIVATIVE_PLUS_LITERAL_ADJOINT_COMMUTATOR_AS_ORIGINAL_FIBER_VALUE_NOT_BOUNDED_L0_OR_FREDHOLM_NOT_PASS"
end OriginalNativeAdjointPerturbationValue

section OriginalAdjointCommutatorBoundedBilinearValue
variable (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

-- Memoize the existing normalized Frobenius instances; no norm or
-- scalar action on the original fiber is replaced.
local instance originalAdjointFiberNormedAddCommGroup : NormedAddCommGroup (ASDAdjoint.AdjointFiber V) := inferInstance
local instance originalAdjointFiberRealNormedSpace : NormedSpace ℝ (ASDAdjoint.AdjointFiber V) := inferInstance
local instance originalAdjointFiberEndNormedAddCommGroup :
    NormedAddCommGroup (ASDAdjoint.AdjointFiber V →L[ℝ] ASDAdjoint.AdjointFiber V) := inferInstance
local instance originalAdjointFiberEndRealNormedSpace :
    NormedSpace ℝ (ASDAdjoint.AdjointFiber V →L[ℝ] ASDAdjoint.AdjointFiber V) := inferInstance

def originalAdjointCommutatorLinear : ASDAdjoint.AdjointFiber V →ₗ[ℝ]
    ASDAdjoint.AdjointFiber V →ₗ[ℝ] ASDAdjoint.AdjointFiber V := by
  let R := ASDAdjoint.AdjointFiber.endInclusion V
  exact {
    toFun A := {
      toFun := originalAdjointCommutator V A
      map_add' B C := by
        apply Subtype.ext
        change (R A).comp (R (B+C))-(R (B+C)).comp (R A) =
          ((R A).comp (R B)-(R B).comp (R A))+((R A).comp (R C)-(R C).comp (R A))
        rw [R.map_add]
        simp only [ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp]
        abel
      map_smul' c B := by
        apply Subtype.ext
        change (R A).comp (R (c • B))-(R (c • B)).comp (R A) =
          c • ((R A).comp (R B)-(R B).comp (R A))
        rw [R.map_smul]
        rw [← IsScalarTower.algebraMap_smul ℂ c (R B),
          ← IsScalarTower.algebraMap_smul ℂ c ((R A).comp (R B)-(R B).comp (R A))]
        simp only [ContinuousLinearMap.comp_smul,ContinuousLinearMap.smul_comp,smul_sub] }
    map_add' A B := by
      apply LinearMap.ext
      intro C
      apply Subtype.ext
      change (R (A+B)).comp (R C)-(R C).comp (R (A+B)) =
        ((R A).comp (R C)-(R C).comp (R A))+((R B).comp (R C)-(R C).comp (R B))
      rw [R.map_add]
      simp only [ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp]
      abel
    map_smul' c A := by
      apply LinearMap.ext
      intro B
      apply Subtype.ext
      change (R (c • A)).comp (R B)-(R B).comp (R (c • A)) =
        c • ((R A).comp (R B)-(R B).comp (R A))
      rw [R.map_smul]
      rw [← IsScalarTower.algebraMap_smul ℂ c (R A),
        ← IsScalarTower.algebraMap_smul ℂ c ((R A).comp (R B)-(R B).comp (R A))]
      simp only [ContinuousLinearMap.comp_add,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,smul_sub] }

def originalAdjointCommutatorFamily : ASDAdjoint.AdjointFiber V →L[ℝ]
    ASDAdjoint.AdjointFiber V →L[ℝ] ASDAdjoint.AdjointFiber V := by
  let L : ASDAdjoint.AdjointFiber V →ₗ[ℝ] ASDAdjoint.AdjointFiber V →L[ℝ] ASDAdjoint.AdjointFiber V := {
    toFun A := (originalAdjointCommutatorLinear V A).toContinuousLinearMap
    map_add' A B := by
      apply ContinuousLinearMap.ext
      intro C
      exact congrArg (fun f : ASDAdjoint.AdjointFiber V →ₗ[ℝ] ASDAdjoint.AdjointFiber V => f C)
        ((originalAdjointCommutatorLinear V).map_add A B)
    map_smul' c A := by
      apply ContinuousLinearMap.ext
      intro B
      exact congrArg (fun f : ASDAdjoint.AdjointFiber V →ₗ[ℝ] ASDAdjoint.AdjointFiber V => f B)
        ((originalAdjointCommutatorLinear V).map_smul c A) }
  exact L.toContinuousLinearMap

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 300000 in
theorem original_adjoint_commutator_norm_bound (A B : ASDAdjoint.AdjointFiber V) :
    ‖originalAdjointCommutator V A B‖ ≤ ‖originalAdjointCommutatorFamily V‖*‖A‖*‖B‖ := by
  let F := originalAdjointCommutatorFamily V
  change ‖F A B‖ ≤ ‖F‖*‖A‖*‖B‖
  exact ((F A).le_opNorm B).trans
    (mul_le_mul_of_nonneg_right (F.le_opNorm A) (norm_nonneg B))

#print axioms originalAdjointCommutatorFamily
#print axioms original_adjoint_commutator_norm_bound
run_cmd Lean.logInfo "AGY30:SAME_NATIVE_ADJOINT_COMMUTATOR_IS_BOUNDED_REAL_BILINEAR_WITH_ITS_ACTUAL_FROBENIUS_FIBER_NORMS_NOT_GLOBAL_FIELD_ESTIMATE_NOT_PASS"
end OriginalAdjointCommutatorBoundedBilinearValue

-- Reuse the existing B38 proof bodies in this owned namespace: that
-- module is not exposed by the fixed literal import context.
namespace OriginalAdjointUnitaryConjugation
variable {V : Type u} {W : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] [CompleteSpace W]

private theorem trace_conj (U : V ≃ₗᵢ[ℂ] W) (T : V →L[ℂ] V) :
    LinearMap.trace ℂ W (U.conjStarAlgEquiv T).toLinearMap = LinearMap.trace ℂ V T.toLinearMap := by
  have hc : (U.conjStarAlgEquiv T).toLinearMap = U.toLinearEquiv.conj T.toLinearMap := by
    ext x
    rfl
  rw [hc,LinearMap.trace_conj']

private theorem conjugate_mem (U : V ≃ₗᵢ[ℂ] W) (T : ASDAdjoint.AdjointFiber V) :
    U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V T) ∈ ASDAdjoint.adjointSubmodule W := by
  have ht : star T.val = -T.val := skewAdjoint.mem_iff.mp T.property.1
  change star (ASDAdjoint.AdjointFiber.toEnd V T) = -(ASDAdjoint.AdjointFiber.toEnd V T) at ht
  have hz : LinearMap.trace ℂ V (ASDAdjoint.AdjointFiber.toEnd V T).toLinearMap = 0 := T.property.2
  constructor
  · change star (U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V T)) =
      -(U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V T))
    rw [← map_star,ht,map_neg]
  · change LinearMap.trace ℂ W (U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V T)).toLinearMap = 0
    rw [trace_conj,hz]

private def conjugateLinearEquiv (U : V ≃ₗᵢ[ℂ] W) :
    ASDAdjoint.AdjointFiber V ≃ₗ[ℝ] ASDAdjoint.AdjointFiber W where
  toFun T := ⟨U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V T),conjugate_mem U T⟩
  invFun T := ⟨U.symm.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd W T),conjugate_mem U.symm T⟩
  left_inv T := by
    apply Subtype.ext
    exact U.conjStarAlgEquiv.symm_apply_apply T.val
  right_inv T := by
    apply Subtype.ext
    exact U.conjStarAlgEquiv.apply_symm_apply T.val
  map_add' A B := by
    apply Subtype.ext
    exact map_add U.conjStarAlgEquiv A.val B.val
  map_smul' r A := by
    apply Subtype.ext
    change U.conjStarAlgEquiv (r • A.val) = r • U.conjStarAlgEquiv A.val
    rw [← IsScalarTower.algebraMap_smul ℂ r A.val,map_smul]
    exact IsScalarTower.algebraMap_smul ℂ r _

private theorem conjugate_norm (U : V ≃ₗᵢ[ℂ] W) (T : ASDAdjoint.AdjointFiber V) :
    ‖conjugateLinearEquiv U T‖ = ‖T‖ := by
  have hstar : (U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V T)).adjoint =
      U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V T).adjoint := by
    simpa only [ContinuousLinearMap.star_eq_adjoint] using
      (map_star U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V T)).symm
  have hcomp : (U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V T)).adjoint.comp
      (U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V T)) =
      U.conjStarAlgEquiv ((ASDAdjoint.AdjointFiber.toEnd V T).adjoint.comp (ASDAdjoint.AdjointFiber.toEnd V T)) := by
    rw [hstar]
    simpa only [ContinuousLinearMap.mul_def] using
      (map_mul U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V T).adjoint (ASDAdjoint.AdjointFiber.toEnd V T)).symm
  have hs : ‖conjugateLinearEquiv U T‖^2 = ‖T‖^2 := by
    rw [ASDAdjoint.AdjointFiber.norm_sq_trace,ASDAdjoint.AdjointFiber.norm_sq_trace]
    change (1/2 : ℝ)*(LinearMap.trace ℂ W
      (((U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V T)).adjoint.comp
        (U.conjStarAlgEquiv (ASDAdjoint.AdjointFiber.toEnd V T))).toLinearMap)).re = _
    rw [hcomp,trace_conj]
  nlinarith [norm_nonneg (conjugateLinearEquiv U T),norm_nonneg T]

def adjointConjugation {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (q : ASDGeometry.Complement G)
    (U : E.Fiber q ≃ₗᵢ[ℂ] ASDSectors.SU2Model) : ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel where
  toLinearEquiv := conjugateLinearEquiv U
  norm_map' := conjugate_norm U

#print axioms adjointConjugation
end OriginalAdjointUnitaryConjugation

section OriginalUnitaryCommutatorNormTransport

set_option maxHeartbeats 600000 in
theorem original_actual_unitary_adjoint_conjugation_preserves_commutator
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (q : ASDGeometry.Complement G)
    (U : E.Fiber q ≃ₗᵢ[ℂ] ASDSectors.SU2Model) (A B : ASDAdjoint.Fiber E q) :
    OriginalAdjointUnitaryConjugation.adjointConjugation E q U (originalAdjointCommutator (E.Fiber q) A B) =
      originalAdjointCommutator ASDSectors.SU2Model
        (OriginalAdjointUnitaryConjugation.adjointConjugation E q U A)
        (OriginalAdjointUnitaryConjugation.adjointConjugation E q U B) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change U (ASDAdjoint.AdjointFiber.toEnd _ A (ASDAdjoint.AdjointFiber.toEnd _ B (U.symm x))-
      ASDAdjoint.AdjointFiber.toEnd _ B (ASDAdjoint.AdjointFiber.toEnd _ A (U.symm x))) =
    U (ASDAdjoint.AdjointFiber.toEnd _ A (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ B (U.symm x)))))-
      U (ASDAdjoint.AdjointFiber.toEnd _ B (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ A (U.symm x)))))
  simp only [map_sub,LinearIsometryEquiv.symm_apply_apply]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The actual original unitary frames supply one model constant for
the native commutator on every original fiber. Its norm is unchanged. -/
theorem original_native_adjoint_commutator_has_same_model_norm_bound
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (q : ASDGeometry.Complement G)
    (U : E.Fiber q ≃ₗᵢ[ℂ] ASDSectors.SU2Model) (A B : ASDAdjoint.Fiber E q) :
    ‖originalAdjointCommutator (E.Fiber q) A B‖ ≤
      ‖originalAdjointCommutatorFamily ASDSectors.SU2Model‖*‖A‖*‖B‖ := by
  let e := OriginalAdjointUnitaryConjugation.adjointConjugation E q U
  calc
    _ = ‖e (originalAdjointCommutator (E.Fiber q) A B)‖ := (e.norm_map _).symm
    _ = ‖originalAdjointCommutator ASDSectors.SU2Model (e A) (e B)‖ :=
      congrArg norm (original_actual_unitary_adjoint_conjugation_preserves_commutator E q U A B)
    _ ≤ ‖originalAdjointCommutatorFamily ASDSectors.SU2Model‖*‖e A‖*‖e B‖ :=
      original_adjoint_commutator_norm_bound ASDSectors.SU2Model (e A) (e B)
    _ = _ := by rw [e.norm_map,e.norm_map]

#print axioms original_native_adjoint_commutator_has_same_model_norm_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_UNITARY_FRAME_CONJUGATION_PRESERVES_LITERAL_NATIVE_COMMUTATOR_AND_SUPPLIES_ONE_SAME_MODEL_NORM_CONSTANT_FOR_ALL_ORIGINAL_FIBERS_NOT_GLOBAL_AREF_BOUND_NOT_PASS"
end OriginalUnitaryCommutatorNormTransport

section OriginalActualInducedPerturbationPointBound

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- Actual native connection differences obey a pointwise bound with
ONE fixed original SU2 model constant. No native tangent norm or
unproved global bound for the perturbation field is introduced. -/
theorem original_actual_native_adjoint_perturbation_point_bound
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (A : E.NativeConnection) (a : ASDAdjoint.CovariantTensor E 1)
    (Dref : ASDAdjoint.NativeAdjointConnection E J A)
    (Da : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E A a)) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ T : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J T →
    ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      ‖Da.val T q v-Dref.val T q v‖ ≤
        ‖originalAdjointCommutatorFamily ASDSectors.SU2Model‖*‖a q (fun _ => v)‖*‖T q‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT q v
  rw [original_actual_native_adjoint_perturbation_value E J A a Dref Da T hT q v,add_sub_cancel_left]
  exact original_native_adjoint_commutator_has_same_model_norm_bound E q
    (J.unitaryFrame q q (mem_baseSet_trivializationAt _ _ q)) (a q (fun _ => v)) (T q)

#print axioms original_actual_native_adjoint_perturbation_point_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_ADJOINT_PERTURBATION_HAS_ONE_FIXED_ORIGINAL_SU2_MODEL_POINTWISE_CONSTANT_NO_GLOBAL_PERTURBATION_BOUND_ASSUMED_NOT_PASS"
end OriginalActualInducedPerturbationPointBound

section SameOriginalRawReferenceWeightedGradientSupply

set_option maxHeartbeats 900000 in
/-- The original data supply the actual physical reference gradient
of phi*u on the same scalar carrier; the derivative-coefficient bounds
are outputs of the same body/end and full-axis construction. -/
theorem same_original_raw_supplies_bounded_reference_weighted_gradient
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    (∀ a : ASDGeometry.Complement S.completion,
      @Measurable (ASDGeometry.Complement S.completion) (Model 4 →L[ℝ] Model 4) (borel _) (borel _)
        (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ q))) →
    (∀ s : Completion.Surface disk, ∃ F : Model 4 → ℝ,
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        F z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        F (ASDAdjoint.deckCoordinates ν k z) = F z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < F z)) →
    ∀ (region : Bool → Set (ASDGeometry.Complement S.completion)),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 2)
      (read : X → ASDAdjoint.CovariantTensor S.bundle 0),
      (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 2 S.weight (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ N1 : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 1) 2 S.measure,
      ∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 2,
        (fun p => N1 (enc.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 2 a)) p) =ᵐ[S.measure]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
            ASDDomains.coefficientBasis (fun _ => 1) (fun q => S.weight q • a.val.val q) 1 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hframe hF region hopen hread X _ _ enc read hPhys hlin
  obtain ⟨B,hB,ha,hb,hc,hBa,hBb,hCb⟩ :=
    same_original_raw_supplies_actual_normalized_weight_coefficients S hS hW hframe hF region hopen hread
  have hn : ∀ p, S.weight p ≠ 0 := fun p => ne_of_gt (hW.1.2.1 p).1
  have hφnorm (p : ASDGeometry.Complement S.completion) : ‖S.weight p‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (hW.1.2.1 p).1]
    exact (hW.1.2.1 p).2
  exact original_reference_weighted_gradient_from_actual_weight_coefficients S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume S.weight hW.1.1 hn ha
    ⟨1,B,zero_le_one,hB.le,hφnorm,hBa⟩ 2 (by decide) X enc read hPhys hlin

#print axioms same_original_raw_supplies_bounded_reference_weighted_gradient
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_FULL_AXIS_AND_END_DATA_SUPPLY_BOUNDED_ACTUAL_PHYSICAL_REFERENCE_GRADIENT_ON_ORIGINAL_SCALAR_H2_CARRIER_NOT_AC_COMPLETION_NOT_PASS"
end SameOriginalRawReferenceWeightedGradientSupply

section ActualPreferredAdjointUnitaryCoordinates
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem original_adjoint_unitary_conjugation_toEnd_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (q : ASDGeometry.Complement G)
    (U : E.Fiber q ≃ₗᵢ[ℂ] ASDSectors.SU2Model) (T : ASDAdjoint.Fiber E q) :
    ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model
      (OriginalAdjointUnitaryConjugation.adjointConjugation E q U T) = ASDAdjoint.conjugateInFrame E q U T := by
  ext x
  rfl

set_option maxHeartbeats 300000 in
/-- The actual preferred adjoint coordinates of the contract are the
literal unitary conjugation fixed by its own Geometry field. -/
theorem original_actual_preferred_adjoint_coordinates_eq_unitary
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (q : ASDGeometry.Complement G) (T : ASDAdjoint.Fiber E q),
      CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q T =
        OriginalAdjointUnitaryConjugation.adjointConjugation E q
          (J.unitaryFrame q q (mem_baseSet_trivializationAt _ _ q)) T := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q T
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model
      (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q T) =
    ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model
      (OriginalAdjointUnitaryConjugation.adjointConjugation E q
        (J.unitaryFrame q q (mem_baseSet_trivializationAt _ _ q)) T)
  rw [original_adjoint_unitary_conjugation_toEnd_value]
  exact J.frame_conjugation q q (mem_baseSet_trivializationAt _ _ q) T

theorem original_actual_preferred_adjoint_coordinates_norm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (q : ASDGeometry.Complement G) (T : ASDAdjoint.Fiber E q),
      ‖CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q T‖ = ‖T‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q T
  rw [original_actual_preferred_adjoint_coordinates_eq_unitary E J q T]
  exact (OriginalAdjointUnitaryConjugation.adjointConjugation E q _).norm_map T

def originalPreferredAdjointFiberIsometry
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ q : ASDGeometry.Complement G, ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q
  exact { toLinearEquiv := (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q).toLinearEquiv
          norm_map' := original_actual_preferred_adjoint_coordinates_norm E J q }

set_option maxHeartbeats 300000 in
theorem original_actual_preferred_adjoint_coordinates_preserve_commutator
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (q : ASDGeometry.Complement G) (A B : ASDAdjoint.Fiber E q),
      CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
        (originalAdjointCommutator (E.Fiber q) A B) =
      originalAdjointCommutator ASDSectors.SU2Model
        (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q A)
        (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q B) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q A B
  simp only [original_actual_preferred_adjoint_coordinates_eq_unitary E J q]
  exact original_actual_unitary_adjoint_conjugation_preserves_commutator E q _ A B

theorem original_actual_adjoint_fiber_gram_is_same_model_gram
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (q : ASDGeometry.Complement G),
      CovariantSobolev.fiberGram ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) b q = Matrix.gram ℝ b := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r b q
  ext i j
  change inner ℝ ((CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q).symm (b i))
      ((CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q).symm (b j)) = inner ℝ (b i) (b j)
  exact (originalPreferredAdjointFiberIsometry E J q).symm.inner_map_map (b i) (b j)

theorem original_actual_adjoint_metric_coefficient_same_model_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (q : ASDGeometry.Complement G) (T : ASDAdjoint.Fiber E q) (i : Fin r),
      CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) b q T i =
        ∑ j : Fin r, CFC.sqrt (Matrix.gram ℝ b) i j*
          b.repr (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q T) j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r b q T i
  simp only [CovariantSobolev.metricFiberCoefficient,original_actual_adjoint_fiber_gram_is_same_model_gram E J]

#print axioms originalPreferredAdjointFiberIsometry
#print axioms original_actual_preferred_adjoint_coordinates_preserve_commutator
#print axioms original_actual_adjoint_metric_coefficient_same_model_value
run_cmd Lean.logInfo "AGY30:ACTUAL_PREFERRED_ADJOINT_COORDINATES_ARE_THE_SAME_UNITARY_CONJUGATION_AND_PRESERVE_ACTUAL_FROBENIUS_NORM_AND_COMMUTATOR_NOT_GLOBAL_FIELD_ESTIMATE_NOT_PASS"
end ActualPreferredAdjointUnitaryCoordinates

section OriginalFixedModelScalarCoefficientEquivalence
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Keep exactly the original empty scalar tensor slot, including its
literal value in the finite coefficient index. -/
def originalEmptyScalarIndexEquiv (r : ℕ) :
    (Fin r → ℝ) ≃ₗ[ℝ] CovariantSobolev.JetValue (n := 4) (r := r) 0 0 where
  toFun v := WithLp.toLp 2 (fun idx => v idx.2)
  invFun v := fun i => v (Fin.elim0,i)
  left_inv v := rfl
  right_inv v := by
    apply PiLp.ext
    intro idx
    change v (Fin.elim0,idx.2) = v idx
    exact congrArg v (Prod.ext
      (Subsingleton.elim (Fin.elim0 : Fin 0 → Fin 4) (show Fin 0 → Fin 4 from idx.1)) rfl)
  map_add' v w := rfl
  map_smul' c v := rfl

set_option maxHeartbeats 300000 in
/-- The original positive model Gram square root is invertible, with
its genuine matrix inverse supplying the inverse linear map. -/
def originalModelGramSquareRootEquiv {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) : (Fin r → ℝ) ≃ₗ[ℝ] Fin r → ℝ := by
  let S : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt (Matrix.gram ℝ b)
  have hG : (Matrix.gram ℝ b).PosDef := Matrix.posDef_gram_of_linearIndependent b.linearIndependent
  have hS : IsUnit S := (CFC.isUnit_sqrt_iff _ hG.posSemidef.nonneg).2 hG.isUnit
  have hd : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  exact {
    __ := S.mulVecLin
    invFun := (S⁻¹).mulVec
    left_inv v := by
      change S⁻¹ *ᵥ (S *ᵥ v) = v
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul S hd,Matrix.one_mulVec]
    right_inv v := by
      change S *ᵥ (S⁻¹ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv S hd,Matrix.one_mulVec] }

/-- This is the SAME fixed CFC square-root readout formula used by the
original coefficient basis, as an actual continuous linear equivalence. -/
def originalAdjointModelScalarCoefficientEquiv {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    ASDAdjoint.AdjointModel ≃L[ℝ] CovariantSobolev.JetValue (n := 4) (r := r) 0 0 :=
  ((b.equivFun.trans (originalModelGramSquareRootEquiv b)).trans (originalEmptyScalarIndexEquiv r)).toContinuousLinearEquiv

theorem original_adjoint_model_scalar_coefficient_equiv_value {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (T : ASDAdjoint.AdjointModel)
    (idx : (Fin 0 → Fin 4) × Fin r) :
    originalAdjointModelScalarCoefficientEquiv b T idx =
      ∑ j : Fin r, CFC.sqrt (Matrix.gram ℝ b) idx.2 j*b.repr T j := rfl

#print axioms originalAdjointModelScalarCoefficientEquiv
run_cmd Lean.logInfo "AGY30:SAME_FIXED_MODEL_CFC_SCALAR_COEFFICIENT_FORMULA_IS_ACTUAL_CONTINUOUS_LINEAR_EQUIVALENCE_WITH_SAME_EMPTY_TENSOR_SLOT_AND_TRUE_MATRIX_INVERSE_NOT_PASS"
end OriginalFixedModelScalarCoefficientEquivalence

section OriginalFixedModelCoefficientCommutator
open scoped MatrixOrder Matrix.Norms.L2Operator

def originalModelCoefficientCommutatorFamily {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    CovariantSobolev.JetValue (n := 4) (r := r) 0 0 →L[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := r) 0 0 →L[ℝ]
        CovariantSobolev.JetValue (n := 4) (r := r) 0 0 := by
  let e := originalAdjointModelScalarCoefficientEquiv b
  let F := originalAdjointCommutatorFamily ASDSectors.SU2Model
  let L : CovariantSobolev.JetValue (n := 4) (r := r) 0 0 →ₗ[ℝ]
      (CovariantSobolev.JetValue (n := 4) (r := r) 0 0 →L[ℝ]
        CovariantSobolev.JetValue (n := 4) (r := r) 0 0) := {
    toFun a := e.toContinuousLinearMap.comp ((F (e.symm a)).comp e.symm.toContinuousLinearMap)
    map_add' a c := by
      apply ContinuousLinearMap.ext
      intro v
      change e (F (e.symm (a+c)) (e.symm v)) = e (F (e.symm a) (e.symm v))+e (F (e.symm c) (e.symm v))
      simp only [map_add,ContinuousLinearMap.add_apply]
    map_smul' t a := by
      apply ContinuousLinearMap.ext
      intro v
      change e (F (e.symm (t • a)) (e.symm v)) = t • e (F (e.symm a) (e.symm v))
      simp only [map_smul,ContinuousLinearMap.smul_apply] }
  exact L.toContinuousLinearMap

theorem original_model_coefficient_commutator_family_value {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (a c : CovariantSobolev.JetValue (n := 4) (r := r) 0 0) :
    originalModelCoefficientCommutatorFamily b a c =
      originalAdjointModelScalarCoefficientEquiv b
        (originalAdjointCommutator ASDSectors.SU2Model
          ((originalAdjointModelScalarCoefficientEquiv b).symm a)
          ((originalAdjointModelScalarCoefficientEquiv b).symm c)) := rfl

set_option maxHeartbeats 600000 in
/-- The genuine original scalar zero jet is exactly the fixed model
CFC readout of its actual preferred adjoint coordinates. -/
theorem original_actual_scalar_zero_jet_is_same_model_coefficient
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (T : ASDAdjoint.CovariantTensor E 0) (q : ASDGeometry.Complement G),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val b (fun _ => 1) T 0 q =
        originalAdjointModelScalarCoefficientEquiv b
          (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q (T q 0)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r b g A D T q
  apply PiLp.ext
  intro idx
  rw [original_adjoint_model_scalar_coefficient_equiv_value]
  simp only [CovariantSobolev.weightedJet,CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
    CovariantSobolev.tensorRank,PiLp.toLp_apply,one_mul,FiberBundle.extend_apply_self]
  rw [show (fun i : Fin 0 => CovariantSobolev.metricFrame g q (idx.1 i)) = 0 from Subsingleton.elim _ _]
  exact original_actual_adjoint_metric_coefficient_same_model_value E J b q (T q 0) idx.2

#print axioms originalModelCoefficientCommutatorFamily
#print axioms original_actual_scalar_zero_jet_is_same_model_coefficient
run_cmd Lean.logInfo "AGY30:SAME_FIXED_MODEL_CFC_COEFFICIENT_COMMUTATOR_IS_BOUNDED_BILINEAR_AND_ORIGINAL_SCALAR_ZERO_JET_HAS_ITS_LITERAL_MODEL_VALUE_NOT_GLOBAL_AREF_BOUND_NOT_PASS"
end OriginalFixedModelCoefficientCommutator

section OriginalFirstJetAdjointCoefficientFamily

def originalScalarFirstCoefficientBlock (r : ℕ) (i : Fin 4) :
    CovariantSobolev.JetValue (n := 4) (r := r) 0 1 →L[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := r) 0 0 := by
  let L : CovariantSobolev.JetValue (n := 4) (r := r) 0 1 →ₗ[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := r) 0 0 := {
    toFun a := WithLp.toLp 2 (fun idx => a ((fun _ => i),idx.2))
    map_add' a b := rfl
    map_smul' c a := rfl }
  exact L.toContinuousLinearMap

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The actual finite coefficient operation of a one-form acting on a
scalar by the adjoint commutator, in the SAME fixed CFC scalar readout. -/
def originalFirstJetAdjointCommutatorFamily {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    CovariantSobolev.JetValue (n := 4) (r := r) 0 1 →L[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := r) 0 0 →L[ℝ]
        CovariantSobolev.JetValue (n := 4) (r := r) 0 1 := by
  let C := originalModelCoefficientCommutatorFamily b
  let M (a : CovariantSobolev.JetValue (n := 4) (r := r) 0 1) :
      CovariantSobolev.JetValue (n := 4) (r := r) 0 0 →ₗ[ℝ]
        CovariantSobolev.JetValue (n := 4) (r := r) 0 1 := {
    toFun v := WithLp.toLp 2 (fun idx => C (originalScalarFirstCoefficientBlock r (idx.1 (0 : Fin 1)) a) v (Fin.elim0,idx.2))
    map_add' u v := by
      apply PiLp.ext
      intro idx
      change C (originalScalarFirstCoefficientBlock r (idx.1 (0 : Fin 1)) a) (u+v) (Fin.elim0,idx.2) = _
      simp only [map_add,PiLp.add_apply]
    map_smul' c v := by
      apply PiLp.ext
      intro idx
      change C (originalScalarFirstCoefficientBlock r (idx.1 (0 : Fin 1)) a) (c • v) (Fin.elim0,idx.2) = _
      simp only [map_smul,PiLp.smul_apply,RingHom.id_apply] }
  let L : CovariantSobolev.JetValue (n := 4) (r := r) 0 1 →ₗ[ℝ]
      (CovariantSobolev.JetValue (n := 4) (r := r) 0 0 →L[ℝ]
        CovariantSobolev.JetValue (n := 4) (r := r) 0 1) := {
    toFun a := (M a).toContinuousLinearMap
    map_add' a d := by
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro idx
      change C (originalScalarFirstCoefficientBlock r (idx.1 (0 : Fin 1)) (a+d)) v (Fin.elim0,idx.2) =
        C (originalScalarFirstCoefficientBlock r (idx.1 (0 : Fin 1)) a) v (Fin.elim0,idx.2)+
          C (originalScalarFirstCoefficientBlock r (idx.1 (0 : Fin 1)) d) v (Fin.elim0,idx.2)
      simp only [map_add,ContinuousLinearMap.add_apply,PiLp.add_apply]
    map_smul' c a := by
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro idx
      change C (originalScalarFirstCoefficientBlock r (idx.1 (0 : Fin 1)) (c • a)) v (Fin.elim0,idx.2) =
        c • C (originalScalarFirstCoefficientBlock r (idx.1 (0 : Fin 1)) a) v (Fin.elim0,idx.2)
      simp only [map_smul,ContinuousLinearMap.smul_apply,PiLp.smul_apply,RingHom.id_apply] }
  exact L.toContinuousLinearMap

theorem original_first_jet_adjoint_commutator_family_value {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (a : CovariantSobolev.JetValue (n := 4) (r := r) 0 1)
    (v : CovariantSobolev.JetValue (n := 4) (r := r) 0 0)
    (idx : (Fin 1 → Fin 4) × Fin r) :
    originalFirstJetAdjointCommutatorFamily b a v idx =
      originalModelCoefficientCommutatorFamily b (originalScalarFirstCoefficientBlock r (idx.1 (0 : Fin 1)) a) v
        (Fin.elim0,idx.2) := rfl

#print axioms originalFirstJetAdjointCommutatorFamily
run_cmd Lean.logInfo "AGY30:ACTUAL_FIXED_CFC_ONE_FORM_COEFFICIENT_ADJOINT_ACTION_IS_BOUNDED_BILINEAR_IN_ITS_SAME_ORIGINAL_FINITE_JET_COORDINATES_NOT_GLOBAL_AREF_BOUND_NOT_PASS"
end OriginalFirstJetAdjointCoefficientFamily

section OriginalActualFirstJetCoefficientValues
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 300000 in
theorem original_actual_scalar_first_jet_native_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (T : ASDAdjoint.CovariantTensor E 0) (q : ASDGeometry.Complement G)
      (v : Fin 1 → TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 q v = D.val (fun p => T p 0) q (v 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T q v
  simp [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,CovariantSobolev.covariantStep,
    CovariantSobolev.tensorRank,FiberBundle.extend_apply_self]
  apply congrArg (fun σ : ASDAdjoint.Section E => D.val σ q (v 0))
  funext p
  exact congrArg (T p) (Subsingleton.elim _ _)

set_option maxHeartbeats 600000 in
theorem original_actual_scalar_first_jet_is_same_model_coefficient
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (g : ASDGeometry.Metric G) (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (T : ASDAdjoint.CovariantTensor E 0) (q : ASDGeometry.Complement G) (idx : (Fin 1 → Fin 4) × Fin r),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val b (fun _ => 1) T 1 q idx =
        originalAdjointModelScalarCoefficientEquiv b
          (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
            (D.val (fun p => T p 0) q (CovariantSobolev.metricFrame g q (idx.1 (0 : Fin 1))))) (Fin.elim0,idx.2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r b g A D T q idx
  rw [original_adjoint_model_scalar_coefficient_equiv_value]
  change 1*CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel b q
    (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 q
      (fun j => CovariantSobolev.metricFrame g q (idx.1 j))) idx.2 = _
  rw [one_mul,original_actual_scalar_first_jet_native_value E J g A D T q]
  exact original_actual_adjoint_metric_coefficient_same_model_value E J b q _ idx.2

set_option maxHeartbeats 600000 in
theorem original_actual_one_form_zero_coefficient_block_model_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (g : ASDGeometry.Metric G) (a : ASDAdjoint.CovariantTensor E 1) (q : ASDGeometry.Complement G) (i : Fin 4),
      originalScalarFirstCoefficientBlock r i
        (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a q) =
      originalAdjointModelScalarCoefficientEquiv b
        (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
          (a q (fun _ => CovariantSobolev.metricFrame g q i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r b g a q i
  apply PiLp.ext
  intro idx
  rw [original_adjoint_model_scalar_coefficient_equiv_value]
  change 1*CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel b q
    (a q (fun _ => CovariantSobolev.metricFrame g q i)) idx.2 = _
  rw [one_mul]
  exact original_actual_adjoint_metric_coefficient_same_model_value E J b q _ idx.2

set_option maxHeartbeats 900000 in
/-- The actual native induced-connection perturbation has the exact
bounded finite model coefficient operation on the same original jets. -/
theorem original_actual_first_jet_perturbation_coefficient_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection) (a : ASDAdjoint.CovariantTensor E 1)
    (Dref : ASDAdjoint.NativeAdjointConnection E J A)
    (Da : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E A a)) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ q : ASDGeometry.Complement G,
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Da.val b (fun _ => 1) T 1 q =
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val b (fun _ => 1) T 1 q+
        originalFirstJetAdjointCommutatorFamily b
          (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) a q)
          (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val b (fun _ => 1) T 0 q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r b T hT q
  apply PiLp.ext
  intro idx
  rw [PiLp.add_apply,original_actual_scalar_first_jet_is_same_model_coefficient E J b g _ Da,
    original_actual_scalar_first_jet_is_same_model_coefficient E J b g A Dref,
    original_first_jet_adjoint_commutator_family_value,
    original_actual_one_form_zero_coefficient_block_model_value E J b g a q,
    original_actual_scalar_zero_jet_is_same_model_coefficient E J b g A Dref,
    original_model_coefficient_commutator_family_value]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [← original_actual_preferred_adjoint_coordinates_preserve_commutator E J q]
  have h := original_actual_native_adjoint_perturbation_value E J A a Dref Da
    (fun p => T p 0) (original_smooth_scalar_tensor_section E J T hT) q
      (CovariantSobolev.metricFrame g q (idx.1 (0 : Fin 1)))
  have hc := congrArg (fun v : ASDAdjoint.Fiber E q =>
    originalAdjointModelScalarCoefficientEquiv b
      (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q v) (Fin.elim0,idx.2)) h
  simpa only [map_add,PiLp.add_apply] using hc

#print axioms original_actual_first_jet_perturbation_coefficient_value
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_INDUCED_FIRST_JET_PERTURBATION_HAS_LITERAL_SAME_ORIGINAL_WEIGHTED_JET_AND_FIXED_MODEL_COEFFICIENT_BILINEAR_VALUE_NOT_GLOBAL_BOUNDED_AC_OPERATOR_NOT_PASS"
end OriginalActualFirstJetCoefficientValues

section OriginalBoundedAdjointCoefficientActionL2

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 300000 in
/-- Actual measurable bounded one-form coefficients give their
bounded L2 adjoint action, using the same fixed finite coefficient
formula. Global Sobolev control of aRef remains a separate obligation. -/
theorem original_bounded_first_jet_adjoint_coefficient_L2_operator
    {P : Type u} [MeasurableSpace P] (μ : Measure P) {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (a : P → CovariantSobolev.JetValue (n := 4) (r := r) 0 1)
    (ha : AEStronglyMeasurable a μ) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ q, ‖a q‖ ≤ B) :
    ∃ R : Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 0) 2 μ →L[ℝ]
        Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 1) 2 μ,
      ‖R‖ ≤ ‖originalFirstJetAdjointCommutatorFamily b‖*B ∧
      ∀ u, (fun q => R u q) =ᵐ[μ] fun q => originalFirstJetAdjointCommutatorFamily b (a q) (u q) := by
  let F := originalFirstJetAdjointCommutatorFamily b
  have hm : AEStronglyMeasurable (fun q => F (a q)) μ :=
    F.continuous.comp_aestronglyMeasurable ha
  have hn (q : P) : ‖F (a q)‖ ≤ ‖F‖*B :=
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb q) (norm_nonneg F))
  exact bounded_real_operator_L2_multiplier μ (fun q => F (a q)) hm
    (‖F‖*B) (mul_nonneg (norm_nonneg F) hB) hn

#print axioms original_bounded_first_jet_adjoint_coefficient_L2_operator
run_cmd Lean.logInfo "AGY30:ACTUAL_FIXED_COEFFICIENT_ONE_FORM_ADJOINT_ACTION_HAS_BOUNDED_L2_OPERATOR_WITH_LITERAL_AE_VALUES_GIVEN_COEFFICIENT_BOUND_NOT_RAW_AREF_SOBOL_EV_ESTIMATE_NOT_PASS"
end OriginalBoundedAdjointCoefficientActionL2

section OriginalBoundedPhysicalZerothCoefficient

set_option maxHeartbeats 600000 in
/-- Bounded actual rescaling gives the physical zeroth coefficient on
the SAME supplied carrier, for all elements and with literal core
values. This uses PhysicalRealization exactly in its original direction. -/
theorem original_bounded_physical_zeroth_coefficient_extension
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree k : ℕ)
      (φ : ASDGeometry.Complement G → ℝ), (∀ p, φ p ≠ 0) → Measurable φ →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖φ p‖ ≤ C) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev E J atlas g μ A D degree k)
      (read : X → ASDAdjoint.CovariantTensor E degree),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ A D degree k φ (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ U : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) degree 0) 2 μ,
      (∀ x, (fun p => U x p) =ᵐ[μ] CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) (read x)) ∧
      (∀ a : ASDDomains.OrbifoldCore E J atlas g μ A D degree k,
        (fun p => U (enc.symm (ASDDomains.ofCore E J atlas g μ A D degree k a)) p) =ᵐ[μ]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
            (fun _ => 1) (fun q => φ q • a.val.val q) 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D hμ degree k φ hn hφ hbd X _ _ enc read hPhys hlin
  obtain ⟨C,hC,hCb⟩ := hbd
  obtain ⟨Z,hZi,hZval,hZread⟩ := original_carrier_zeroJet_clm E J atlas g μ A D hμ degree k φ hn
    X enc read hPhys hlin
  obtain ⟨M,hMnorm,hMval⟩ := bounded_real_scalar_L2_multiplier μ
    (F := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree 0) φ hφ C hC hCb
  refine ⟨M.comp Z,fun x => (hMval (Z x)).trans (hZread x).symm,?_⟩
  intro a
  let x := enc.symm (ASDDomains.ofCore E J atlas g μ A D degree k a)
  have hZcore : (fun p => Z x p) =ᵐ[μ]
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) a.val.val 0 := by
    have he : Z x = (a.val.property.2 (0 : Fin (k+1))).toLp
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
          (fun _ => 1) a.val.val 0) := by
      rw [hZval]
      change ASDDomains.zeroJet E J atlas g μ A D degree k (enc (enc.symm _)) = _
      rw [enc.apply_symm_apply]
      rfl
    exact he.symm ▸ (a.val.property.2 (0 : Fin (k+1))).coeFn_toLp
  filter_upwards [hMval (Z x),hZcore] with p hm hz
  change M (Z x) p = _
  rw [hm,hz]
  exact (original_zero_jet_variable_scalar_mul E J g A D φ degree a.val.val p).symm

#print axioms original_bounded_physical_zeroth_coefficient_extension
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_CARRIER_HAS_BOUNDED_PHYSICAL_ZEROTH_COEFFICIENT_FOR_ALL_ELEMENTS_AND_LITERAL_RESCALED_CORE_VALUES_NOT_HIGHER_NATIVE_JET_IDENTIFICATION_NOT_PASS"
end OriginalBoundedPhysicalZerothCoefficient

section OriginalInducedWeightedScalarGradientAssembly

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- Given the actual perturbation coefficient bound, construct the
bounded physical induced gradient on the SAME original scalar H2
carrier and identify its literal original-core values. -/
theorem original_actual_induced_weighted_gradient_from_bounded_perturbation
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J A)
      (a : ASDAdjoint.CovariantTensor E 1)
      (Da : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E A a))
      (hμ : ASDGeometry.MetricVolumeCondition G g μ)
      (φ : ASDGeometry.Complement G → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ),
      (∀ p, φ p ≠ 0) →
    let dφ := fun p => fun i : Fin 4 => mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame g p i);
      Measurable dφ →
      (∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ (∀ p, ‖φ p‖ ≤ C) ∧ ∀ p, ‖dφ p‖ ≤ B) →
    let ac := CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) a;
      AEStronglyMeasurable ac μ → (∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖ac p‖ ≤ B) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev E J atlas g μ A Dref 0 2)
      (read : X → ASDAdjoint.CovariantTensor E 0),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ A Dref 0 2 φ (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ N : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 1) 2 μ,
      ∀ t : ASDDomains.OrbifoldCore E J atlas g μ A Dref 0 2,
        (fun p => N (enc.symm (ASDDomains.ofCore E J atlas g μ A Dref 0 2 t)) p) =ᵐ[μ]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Da.val ASDDomains.coefficientBasis
            (fun _ => 1) (fun q => φ q • t.val.val q) 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν omega atlas g μ A Dref a Da hμ φ hφ hn dφ hdφ hbd ac hac hab X _ _ enc read hPhys hlin
  obtain ⟨C,B,hC,hB,hCb,hBb⟩ := hbd
  obtain ⟨Ba,hBa,hBab⟩ := hab
  obtain ⟨Nref,hNref⟩ := original_reference_weighted_gradient_from_actual_weight_coefficients E J atlas g μ A Dref
    hμ φ hφ hn hdφ ⟨C,B,hC,hB,hCb,hBb⟩ 2 (by decide) X enc read hPhys hlin
  obtain ⟨U,hUphys,hUcore⟩ := original_bounded_physical_zeroth_coefficient_extension E J atlas g μ A Dref
    hμ 0 2 φ hn hφ.continuous.measurable ⟨C,hC,hCb⟩ X enc read hPhys hlin
  obtain ⟨R,hRnorm,hRval⟩ := original_bounded_first_jet_adjoint_coefficient_L2_operator μ
    ASDDomains.coefficientBasis ac hac Ba hBa hBab
  let N := Nref+R.comp U
  refine ⟨N,?_⟩
  intro t
  let x := enc.symm (ASDDomains.ofCore E J atlas g μ A Dref 0 2 t)
  filter_upwards [hNref t,hUcore t,hRval (U x),Lp.coeFn_add (Nref x) (R (U x))]
    with p h1 h0 hr hadd
  change (Nref x+R (U x)) p = _
  change (Nref x+R (U x)) p = Nref x p+R (U x) p at hadd
  rw [hadd,h1,hr,h0]
  exact (original_actual_first_jet_perturbation_coefficient_value E J g A a Dref Da
    ASDDomains.coefficientBasis (fun q => φ q • t.val.val q)
      (original_smooth_scalar_mul_tensor E J φ hφ 0 t.val.val t.val.property.1) p).symm

#print axioms original_actual_induced_weighted_gradient_from_bounded_perturbation
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_H2_CARRIER_HAS_BOUNDED_ACTUAL_INDUCED_PHYSICAL_GRADIENT_WITH_LITERAL_ORIGINAL_CORE_VALUES_GIVEN_ACTUAL_PERTURBATION_COEFFICIENT_BOUND_NOT_RAW_HIGH_SOBOLEV_CONTROL_NOT_PASS"
end OriginalInducedWeightedScalarGradientAssembly

section OriginalEuclideanCoordinateFTC

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A literal directional derivative in the standard four coordinate
directions, without a choice of manifold frame. -/
def originalCoordinateDerivative (i : Fin 4) (f : (Fin 4 → ℝ) → F)
    (x : Fin 4 → ℝ) : F := fderiv ℝ f x (Pi.single i 1)

theorem original_coordinate_derivative_smooth {f : (Fin 4 → ℝ) → F}
    (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (originalCoordinateDerivative i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem original_coordinate_derivative_compact_support {f : (Fin 4 → ℝ) → F}
    (hf : HasCompactSupport f) (i : Fin 4) :
    HasCompactSupport (originalCoordinateDerivative i f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ (Pi.single i 1))

set_option maxHeartbeats 300000 in
/-- The actual coordinate-line FTC bound on the entire line. -/
theorem original_coordinate_line_enorm_bound {f : (Fin 4 → ℝ) → F}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i : Fin 4) (x : Fin 4 → ℝ) :
    ‖f x‖ₑ ≤ ∫⁻ t : ℝ, ‖originalCoordinateDerivative i f (Function.update x i t)‖ₑ := by
  have hs : ContDiff ℝ 1 (fun t : ℝ => f (Function.update x i t)) :=
    (hf.of_le (by simp)).comp (contDiff_update 1 x i)
  have hcs : HasCompactSupport (fun t : ℝ => f (Function.update x i t)) :=
    hc.comp_isClosedEmbedding (isClosedEmbedding_update x i)
  have hd (t : ℝ) : deriv (fun s : ℝ => f (Function.update x i s)) t =
      originalCoordinateDerivative i f (Function.update x i t) := by
    exact (((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_update x i t)).deriv
  have h := (HasCompactSupport.enorm_le_lintegral_Ici_deriv hs hcs (x i)).trans
    (lintegral_mono' Measure.restrict_le_self (le_refl _))
  simpa only [Function.update_eq_self,hd] using h

/-- The same ordered mixed derivative appearing after four actual FTC
steps. It is not a separately supplied derivative estimate. -/
def originalFourCoordinateMixedDerivative (f : (Fin 4 → ℝ) → F) :
    (Fin 4 → ℝ) → F :=
  originalCoordinateDerivative 3 (originalCoordinateDerivative 2
    (originalCoordinateDerivative 1 (originalCoordinateDerivative 0 f)))

theorem original_four_coordinate_mixed_derivative_smooth {f : (Fin 4 → ℝ) → F}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (originalFourCoordinateMixedDerivative f) := by
  exact original_coordinate_derivative_smooth
    (original_coordinate_derivative_smooth (original_coordinate_derivative_smooth
      (original_coordinate_derivative_smooth hf 0) 1) 2) 3

theorem original_four_coordinate_mixed_derivative_compact_support {f : (Fin 4 → ℝ) → F}
    (hc : HasCompactSupport f) : HasCompactSupport (originalFourCoordinateMixedDerivative f) := by
  exact original_coordinate_derivative_compact_support
    (original_coordinate_derivative_compact_support (original_coordinate_derivative_compact_support
      (original_coordinate_derivative_compact_support hc 0) 1) 2) 3

set_option maxHeartbeats 600000 in
/-- A genuine four-dimensional pointwise bound obtained by applying the
one-dimensional FTC successively in every coordinate. Conversion to the
same global Sobolev norm is a separate, still unfinished step. -/
theorem original_four_coordinate_grid_enorm_bound {f : (Fin 4 → ℝ) → F}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Fin 4 → ℝ) :
    ‖f x‖ₑ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, ∫⁻ t3 : ℝ,
      ‖originalFourCoordinateMixedDerivative f ![t0,t1,t2,t3]‖ₑ := by
  let f0 := originalCoordinateDerivative 0 f
  let f1 := originalCoordinateDerivative 1 f0
  let f2 := originalCoordinateDerivative 2 f1
  have hs0 := original_coordinate_derivative_smooth hf 0
  have hs1 := original_coordinate_derivative_smooth hs0 1
  have hs2 := original_coordinate_derivative_smooth hs1 2
  have hc0 := original_coordinate_derivative_compact_support hc 0
  have hc1 := original_coordinate_derivative_compact_support hc0 1
  have hc2 := original_coordinate_derivative_compact_support hc1 2
  calc
    ‖f x‖ₑ ≤ ∫⁻ t0 : ℝ, ‖f0 (Function.update x 0 t0)‖ₑ :=
      original_coordinate_line_enorm_bound hf hc 0 x
    _ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ,
        ‖f1 (Function.update (Function.update x 0 t0) 1 t1)‖ₑ := by
      apply lintegral_mono
      intro t0
      exact original_coordinate_line_enorm_bound hs0 hc0 1 (Function.update x 0 t0)
    _ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ,
        ‖f2 (Function.update (Function.update (Function.update x 0 t0) 1 t1) 2 t2)‖ₑ := by
      apply lintegral_mono
      intro t0
      apply lintegral_mono
      intro t1
      exact original_coordinate_line_enorm_bound hs1 hc1 2 (Function.update (Function.update x 0 t0) 1 t1)
    _ ≤ ∫⁻ t0 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, ∫⁻ t3 : ℝ,
        ‖originalFourCoordinateMixedDerivative f ![t0,t1,t2,t3]‖ₑ := by
      apply lintegral_mono
      intro t0
      apply lintegral_mono
      intro t1
      apply lintegral_mono
      intro t2
      have h := original_coordinate_line_enorm_bound hs2 hc2 3
        (Function.update (Function.update (Function.update x 0 t0) 1 t1) 2 t2)
      refine h.trans_eq (lintegral_congr fun t3 => ?_)
      congr 2
      funext i
      fin_cases i <;> simp

#print axioms original_four_coordinate_grid_enorm_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_SMOOTH_COMPACT_FOUR_COORDINATE_GRID_POINTWISE_BOUND_BY_ORDERED_MIXED_DERIVATIVE_FTC_NOT_GLOBAL_ORIGINAL_SOBOLEV_SUP_BOUND_NOT_PASS"
end OriginalEuclideanCoordinateFTC


section OriginalEuclideanGridFubini

/-- Iterated integration on the actual finite real coordinate product. -/
def originalPiIteratedLIntegral : (n : ℕ) → ((Fin n → ℝ) → ℝ≥0∞) → ℝ≥0∞
  | 0,g => g Fin.elim0
  | n+1,g => ∫⁻ t : ℝ, originalPiIteratedLIntegral n (fun y => g (Fin.cons t y))

set_option maxHeartbeats 300000 in
theorem original_pi_lintegral_cons {n : ℕ} (g : (Fin (n+1) → ℝ) → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ x, g x) = ∫⁻ t : ℝ, ∫⁻ y : Fin n → ℝ, g (Fin.cons t y) := by
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : (∫⁻ z : ℝ × (Fin n → ℝ), g (Fin.cons z.1 z.2)) = ∫⁻ x, g x := by
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero,Fin.zero_succAbove,Function.comp_def,Equiv.coe_fn_mk,cast_eq] using hp.lintegral_comp hg
  rw [← he]
  exact lintegral_prod _ (hg.comp (continuous_fst.finCons continuous_snd).measurable).aemeasurable

theorem original_pi_lintegral_is_iterated (n : ℕ) (g : (Fin n → ℝ) → ℝ≥0∞)
    (hg : Measurable g) : (∫⁻ x, g x) = originalPiIteratedLIntegral n g := by
  induction n with
  | zero =>
    rw [Measure.volume_pi_eq_dirac (Fin.elim0 : Fin 0 → ℝ)]
    exact lintegral_dirac' _ hg
  | succ n ih =>
    rw [original_pi_lintegral_cons g hg]
    exact lintegral_congr fun t => ih (fun y => g (Fin.cons t y))
      (hg.comp (continuous_const.finCons continuous_id).measurable)

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 300000 in
theorem original_four_coordinate_grid_bound_is_full_volume_integral
    {f : (Fin 4 → ℝ) → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : Fin 4 → ℝ) :
    ‖f x‖ₑ ≤ ∫⁻ y : Fin 4 → ℝ, ‖originalFourCoordinateMixedDerivative f y‖ₑ := by
  have hm : Measurable (fun y => ‖originalFourCoordinateMixedDerivative f y‖ₑ) :=
    (original_four_coordinate_mixed_derivative_smooth hf).continuous.enorm.measurable
  rw [original_pi_lintegral_is_iterated 4 _ hm]
  exact original_four_coordinate_grid_enorm_bound hf hc x

#print axioms original_four_coordinate_grid_bound_is_full_volume_integral
run_cmd Lean.logInfo "AGY30:FOUR_COORDINATE_FTC_GRID_IS_SAME_ACTUAL_FOUR_DIMENSIONAL_VOLUME_INTEGRAL_NOT_GLOBAL_ORIGINAL_SOBOLEV_SUP_BOUND_NOT_PASS"
end OriginalEuclideanGridFubini

section OriginalEuclideanMixedFourthDerivative
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 300000 in
theorem original_coordinate_derivative_of_iterated_fderiv
    {f : (Fin 4 → ℝ) → F} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (m : Fin n → (Fin 4 → ℝ)) (i : Fin 4) (x : Fin 4 → ℝ) :
    originalCoordinateDerivative i (fun y => iteratedFDeriv ℝ n f y m) x =
      iteratedFDeriv ℝ (n+1) f x (Fin.cons (Pi.single i 1) m) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
    ((hf.iteratedFDeriv_right (m := 1) (by simp)).differentiable one_ne_zero).differentiableAt
  simpa only [originalCoordinateDerivative,Fin.cons_zero,Fin.tail_cons] using
    (hd.iteratedFDeriv_succ_apply_left' (m := Fin.cons (Pi.single i 1) m)).symm

set_option maxHeartbeats 600000 in
theorem original_four_coordinate_mixed_derivative_is_actual_fourth_fderiv
    {f : (Fin 4 → ℝ) → F} (hf : ContDiff ℝ ∞ f) (x : Fin 4 → ℝ) :
    originalFourCoordinateMixedDerivative f x = iteratedFDeriv ℝ 4 f x
      ![Pi.single 3 1,Pi.single 2 1,Pi.single 1 1,Pi.single 0 1] := by
  have h0 : originalCoordinateDerivative 0 f =
      fun y => iteratedFDeriv ℝ 1 f y ![Pi.single 0 1] := by
    funext y
    exact (iteratedFDeriv_one_apply (f := f) (x := y) ![Pi.single 0 1]).symm
  have h1 : originalCoordinateDerivative 1 (originalCoordinateDerivative 0 f) =
      fun y => iteratedFDeriv ℝ 2 f y ![Pi.single 1 1,Pi.single 0 1] := by
    rw [h0]
    funext y
    exact original_coordinate_derivative_of_iterated_fderiv hf 1 ![Pi.single 0 1] 1 y
  have h2 : originalCoordinateDerivative 2 (originalCoordinateDerivative 1
      (originalCoordinateDerivative 0 f)) =
      fun y => iteratedFDeriv ℝ 3 f y ![Pi.single 2 1,Pi.single 1 1,Pi.single 0 1] := by
    rw [h1]
    funext y
    exact original_coordinate_derivative_of_iterated_fderiv hf 2 ![Pi.single 1 1,Pi.single 0 1] 2 y
  change originalCoordinateDerivative 3 _ x = _
  rw [h2]
  exact original_coordinate_derivative_of_iterated_fderiv hf 3
    ![Pi.single 2 1,Pi.single 1 1,Pi.single 0 1] 3 x

set_option maxHeartbeats 300000 in
theorem original_four_coordinate_mixed_derivative_norm_bound
    {f : (Fin 4 → ℝ) → F} (hf : ContDiff ℝ ∞ f) (x : Fin 4 → ℝ) :
    ‖originalFourCoordinateMixedDerivative f x‖ ≤ ‖iteratedFDeriv ℝ 4 f x‖ := by
  rw [original_four_coordinate_mixed_derivative_is_actual_fourth_fderiv hf]
  have h := (iteratedFDeriv ℝ 4 f x).le_opNorm
    ![Pi.single 3 1,Pi.single 2 1,Pi.single 1 1,Pi.single 0 1]
  simpa [Fin.prod_univ_succ,Pi.norm_single] using h

#print axioms original_four_coordinate_mixed_derivative_is_actual_fourth_fderiv
#print axioms original_four_coordinate_mixed_derivative_norm_bound
run_cmd Lean.logInfo "AGY30:FOUR_COORDINATE_FTC_MIXED_DERIVATIVE_IS_LITERAL_ITERATED_FDERIV4_AND_BOUNDED_BY_ITS_ACTUAL_MULTILINEAR_OPERATOR_NORM_NOT_GLOBAL_ORIGINAL_SOBOLEV_SUP_BOUND_NOT_PASS"
end OriginalEuclideanMixedFourthDerivative


section OriginalEuclideanLocalH4PointBound
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 600000 in
/-- The actual fourth-derivative L2 estimate on one fixed support set.
Both the Lebesgue volume and iterated derivative are the literal original
finite-coordinate ones. Uniform geometric localization is still required
before this is an estimate on the original global Sobolev carrier. -/
theorem original_four_coordinate_local_h4_point_bound
    {f : (Fin 4 → ℝ) → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (K : Set (Fin 4 → ℝ)) (hK : tsupport f ⊆ K) (x : Fin 4 → ℝ) :
    ‖f x‖ₑ ≤ eLpNorm (iteratedFDeriv ℝ 4 f) 2 volume *
      (volume K) ^ (1/2 : ℝ) := by
  have hnorm (y : Fin 4 → ℝ) :
      ‖originalFourCoordinateMixedDerivative f y‖ₑ ≤ ‖iteratedFDeriv ℝ 4 f y‖ₑ := by
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal
      (original_four_coordinate_mixed_derivative_norm_bound hf y)
  have hg : AEStronglyMeasurable (iteratedFDeriv ℝ 4 f) volume :=
    (hf.iteratedFDeriv_right (m := ∞) (by simp)).continuous.aestronglyMeasurable
  have hsup : Function.support (fun y => ‖iteratedFDeriv ℝ 4 f y‖ₑ) ⊆ K := by
    intro y hy
    apply hK
    apply tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := f) 4
    apply subset_closure
    change ‖iteratedFDeriv ℝ 4 f y‖ₑ ≠ 0 at hy
    change iteratedFDeriv ℝ 4 f y ≠ 0
    intro hzero
    apply hy
    simp only [hzero,← ofReal_norm,norm_zero,ENNReal.ofReal_zero]
  calc
    ‖f x‖ₑ ≤ ∫⁻ y : Fin 4 → ℝ, ‖originalFourCoordinateMixedDerivative f y‖ₑ :=
      original_four_coordinate_grid_bound_is_full_volume_integral hf hc x
    _ ≤ ∫⁻ y : Fin 4 → ℝ, ‖iteratedFDeriv ℝ 4 f y‖ₑ := lintegral_mono hnorm
    _ = ∫⁻ y in K, ‖iteratedFDeriv ℝ 4 f y‖ₑ :=
      (setLIntegral_eq_of_support_subset hsup).symm
    _ = eLpNorm (iteratedFDeriv ℝ 4 f) 1 (volume.restrict K) :=
      (eLpNorm_one_eq_lintegral_enorm hg.restrict).symm
    _ ≤ eLpNorm (iteratedFDeriv ℝ 4 f) 2 (volume.restrict K) *
        (volume K) ^ (1/2 : ℝ) := by
      convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
        (by norm_num) hg.restrict using 1 <;> norm_num
    _ ≤ eLpNorm (iteratedFDeriv ℝ 4 f) 2 volume * (volume K) ^ (1/2 : ℝ) :=
      by
        gcongr
        exact Measure.restrict_le_self

#print axioms original_four_coordinate_local_h4_point_bound
run_cmd Lean.logInfo "AGY30:LOCAL_FOUR_COORDINATE_POINTWISE_BOUND_FROM_ACTUAL_FOURTH_DERIVATIVE_L2_AND_FIXED_SUPPORT_VOLUME_NOT_GLOBAL_ORIGINAL_SOBOLEV_SUP_BOUND_NOT_PASS"
end OriginalEuclideanLocalH4PointBound


section OriginalAEBoundedCoefficientMultipliers
universe w w'

set_option maxHeartbeats 300000 in
/-- An essential bound suffices for the same literal coefficient L2 action. -/
theorem bounded_real_operator_L2_multiplier_ae
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type w'} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : P → F →L[ℝ] H) (hQ : AEStronglyMeasurable Q μ)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ᵐ p ∂μ, ‖Q p‖ ≤ M) :
    ∃ R : Lp F 2 μ →L[ℝ] Lp H 2 μ, ‖R‖ ≤ M ∧
      ∀ u, (fun p => R u p) =ᵐ[μ] fun p => Q p (u p) := by
  have hm (u : Lp F 2 μ) : MemLp (fun p => Q p (u p)) 2 μ :=
    (Lp.memLp u).of_le_mul (c := M)
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := H)).continuous.comp_aestronglyMeasurable
        (hQ.prodMk (Lp.aestronglyMeasurable u)))
      (hb.mono fun p hp => ((Q p).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
  let m : Lp F 2 μ → Lp H 2 μ := fun u => (hm u).toLp _
  have hv (u : Lp F 2 μ) : (fun p => m u p) =ᵐ[μ] fun p => Q p (u p) := (hm u).coeFn_toLp
  let q : Lp F 2 μ →ₗ[ℝ] Lp H 2 μ := {
    toFun := m
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [hv (u+v),hv u,hv v,Lp.coeFn_add u v,Lp.coeFn_add (m u) (m v)]
        with p h1 h2 h3 h4 h5
      change m (u+v) p = (m u+m v) p
      simp only [Pi.add_apply] at h4 h5
      rw [h1,h5,h4,map_add,h2,h3]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [hv (c • u),hv u,Lp.coeFn_smul c u,Lp.coeFn_smul c (m u)]
        with p h1 h2 h3 h4
      change m (c • u) p = (c • m u) p
      simp only [Pi.smul_apply] at h3 h4
      rw [h1,h4,h3,map_smul,h2] }
  have hnorm (u : Lp F 2 μ) : ‖q u‖ ≤ M * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv u,hb] with p hp hbp
    rw [show q u p = m u p from rfl,hp]
    exact ((Q p).le_opNorm _).trans (mul_le_mul_of_nonneg_right hbp (norm_nonneg _))
  exact ⟨q.mkContinuous M hnorm,q.mkContinuous_norm_le hM hnorm,hv⟩


#print axioms bounded_real_operator_L2_multiplier_ae
end OriginalAEBoundedCoefficientMultipliers


section OriginalPhysicalCoefficientLpFromActualCarrier

set_option maxHeartbeats 600000 in
/-- The actual physical representative has finite L2 zeroth coefficient
from its SAME original Sobolev carrier and actual bounded rescaling.
No pointwise representative of an Lp class is selected. -/
theorem original_physical_realization_has_actual_coefficient_L2
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (degree k : ℕ) (φ : ASDGeometry.Complement G → ℝ), Measurable φ →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖φ p‖ ≤ C) →
    ∀ (u : ASDDomains.Sobolev E J atlas g μ A D degree k)
      (a : ASDAdjoint.CovariantTensor E degree),
      ASDDomains.PhysicalRealization E J atlas g μ A D degree k φ u a →
      MemLp (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) a) 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D degree k φ hφ hb u a hPhys
  obtain ⟨C,hC,hCb⟩ := hb
  let Z := ASDDomains.zeroJet E J atlas g μ A D degree k u
  have hm : MemLp (fun p => φ p • Z p) 2 μ :=
    (Lp.memLp Z).of_le_mul (c := C)
      (hφ.aestronglyMeasurable.smul (Lp.aestronglyMeasurable Z))
      (Eventually.of_forall fun p => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hCb p) (norm_nonneg _))
  exact (memLp_congr_ae hPhys).mpr hm

set_option maxHeartbeats 300000 in
/-- An essential zeroth-jet bound transports to the literal physical
coefficient via the original PhysicalRealization equation. -/
theorem original_physical_realization_transports_essential_coefficient_bound
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (degree k : ℕ) (φ : ASDGeometry.Complement G → ℝ)
      (u : ASDDomains.Sobolev E J atlas g μ A D degree k)
      (a : ASDAdjoint.CovariantTensor E degree),
      ASDDomains.PhysicalRealization E J atlas g μ A D degree k φ u a →
    ∀ (C B : ℝ), (∀ p, ‖φ p‖ ≤ C) →
      (∀ᵐ p ∂μ, ‖ASDDomains.zeroJet E J atlas g μ A D degree k u p‖ ≤ B) →
      ∀ᵐ p ∂μ, ‖CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) a p‖ ≤ C*B := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D degree k φ u a hPhys C B hC hB
  filter_upwards [hPhys,hB] with p hp hb
  rw [hp,norm_smul]
  exact mul_le_mul (hC p) hb (norm_nonneg _) ((norm_nonneg _).trans (hC p))

#print axioms original_physical_realization_has_actual_coefficient_L2
#print axioms original_physical_realization_transports_essential_coefficient_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_PHYSICAL_REALIZATION_SUPPLIES_ACTUAL_COEFFICIENT_L2_AND_TRANSPORTS_ESSENTIAL_BOUNDS_WITH_SAME_WEIGHT_DIRECTION_NOT_HIGH_SOBOLEV_SUP_EMBEDDING_NOT_PASS"
end OriginalPhysicalCoefficientLpFromActualCarrier

section OriginalEssentialBoundedAdjointCoefficientAction

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 300000 in
theorem original_essentially_bounded_first_jet_adjoint_coefficient_L2_operator
    {P : Type u} [MeasurableSpace P] (μ : Measure P) {r : ℕ}
    (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (a : P → CovariantSobolev.JetValue (n := 4) (r := r) 0 1)
    (ha : AEStronglyMeasurable a μ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ᵐ q ∂μ, ‖a q‖ ≤ B) :
    ∃ R : Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 0) 2 μ →L[ℝ]
        Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 1) 2 μ,
      ‖R‖ ≤ ‖originalFirstJetAdjointCommutatorFamily b‖*B ∧
      ∀ u, (fun q => R u q) =ᵐ[μ] fun q => originalFirstJetAdjointCommutatorFamily b (a q) (u q) := by
  let F := originalFirstJetAdjointCommutatorFamily b
  have hm : AEStronglyMeasurable (fun q => F (a q)) μ :=
    F.continuous.comp_aestronglyMeasurable ha
  have hn : ∀ᵐ q ∂μ, ‖F (a q)‖ ≤ ‖F‖*B := hb.mono fun q hq =>
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg F))
  exact bounded_real_operator_L2_multiplier_ae μ (fun q => F (a q)) hm
    (‖F‖*B) (mul_nonneg (norm_nonneg F) hB) hn

#print axioms original_essentially_bounded_first_jet_adjoint_coefficient_L2_operator
end OriginalEssentialBoundedAdjointCoefficientAction


section OriginalEuclideanLocalH4RealBound
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 300000 in
theorem original_four_coordinate_local_h4_essential_sup_bound
    {f : (Fin 4 → ℝ) → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (K : Set (Fin 4 → ℝ)) (hK : tsupport f ⊆ K) :
    eLpNorm f ∞ volume ≤ eLpNorm (iteratedFDeriv ℝ 4 f) 2 volume *
      (volume K) ^ (1/2 : ℝ) := by
  rw [eLpNorm_exponent_top hf.continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_enorm_bound
    (Eventually.of_forall fun x => original_four_coordinate_local_h4_point_bound hf hc K hK x)

set_option maxHeartbeats 600000 in
/-- On a fixed compact support set the Euclidean H4-to-point bound has
a genuine finite real constant, independent of the function. -/
theorem original_four_coordinate_local_h4_real_point_bound
    (K : Set (Fin 4 → ℝ)) (hK : IsCompact K)
    {f : (Fin 4 → ℝ) → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ K) (x : Fin 4 → ℝ) :
    ‖f x‖ ≤ (volume K).toReal ^ (1/2 : ℝ) *
      (eLpNorm (iteratedFDeriv ℝ 4 f) 2 volume).toReal := by
  have hg : Continuous (iteratedFDeriv ℝ 4 f) :=
    (hf.iteratedFDeriv_right (m := ∞) (by simp)).continuous
  have hgc : HasCompactSupport (iteratedFDeriv ℝ 4 f) :=
    hc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := f) 4)
  have hm : MemLp (iteratedFDeriv ℝ 4 f) 2 volume := hg.memLp_of_hasCompactSupport hgc
  have hn : eLpNorm (iteratedFDeriv ℝ 4 f) 2 volume *
      (volume K) ^ (1/2 : ℝ) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top hm.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) hK.measure_lt_top.ne)
  have h := ENNReal.toReal_mono hn (original_four_coordinate_local_h4_point_bound hf hc K hs x)
  simpa only [toReal_enorm,ENNReal.toReal_mul,← ENNReal.toReal_rpow,mul_comm] using h

#print axioms original_four_coordinate_local_h4_real_point_bound
run_cmd Lean.logInfo "AGY30:FIXED_COMPACT_SUPPORT_EUCLIDEAN_H4_POINT_ESTIMATE_HAS_ACTUAL_FINITE_REAL_VOLUME_CONSTANT_AND_ESSENTIAL_SUP_BOUND_NOT_GLOBAL_RAW_EMBEDDING_NOT_PASS"
end OriginalEuclideanLocalH4RealBound


section OriginalEssentialBoundedInducedGradientAssembly

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- The same actual induced physical gradient requires only an essential
coefficient bound; no continuity upgrade of the chosen Lp representative. -/
theorem original_actual_induced_weighted_gradient_from_essentially_bounded_perturbation
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J A)
      (a : ASDAdjoint.CovariantTensor E 1)
      (Da : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E A a))
      (hμ : ASDGeometry.MetricVolumeCondition G g μ)
      (φ : ASDGeometry.Complement G → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ),
      (∀ p, φ p ≠ 0) →
    let dφ := fun p => fun i : Fin 4 => mvfderiv (𝓡 4) φ p (CovariantSobolev.metricFrame g p i);
      Measurable dφ →
      (∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ (∀ p, ‖φ p‖ ≤ C) ∧ ∀ p, ‖dφ p‖ ≤ B) →
    let ac := CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) a;
      AEStronglyMeasurable ac μ → (∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ p ∂μ, ‖ac p‖ ≤ B) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev E J atlas g μ A Dref 0 2)
      (read : X → ASDAdjoint.CovariantTensor E 0),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ A Dref 0 2 φ (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ N : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 1) 2 μ,
      ∀ t : ASDDomains.OrbifoldCore E J atlas g μ A Dref 0 2,
        (fun p => N (enc.symm (ASDDomains.ofCore E J atlas g μ A Dref 0 2 t)) p) =ᵐ[μ]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Da.val ASDDomains.coefficientBasis
            (fun _ => 1) (fun q => φ q • t.val.val q) 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν omega atlas g μ A Dref a Da hμ φ hφ hn dφ hdφ hbd ac hac hab X _ _ enc read hPhys hlin
  obtain ⟨C,B,hC,hB,hCb,hBb⟩ := hbd
  obtain ⟨Ba,hBa,hBab⟩ := hab
  obtain ⟨Nref,hNref⟩ := original_reference_weighted_gradient_from_actual_weight_coefficients E J atlas g μ A Dref
    hμ φ hφ hn hdφ ⟨C,B,hC,hB,hCb,hBb⟩ 2 (by decide) X enc read hPhys hlin
  obtain ⟨U,hUphys,hUcore⟩ := original_bounded_physical_zeroth_coefficient_extension E J atlas g μ A Dref
    hμ 0 2 φ hn hφ.continuous.measurable ⟨C,hC,hCb⟩ X enc read hPhys hlin
  obtain ⟨R,hRnorm,hRval⟩ := original_essentially_bounded_first_jet_adjoint_coefficient_L2_operator μ
    ASDDomains.coefficientBasis ac hac Ba hBa hBab
  let N := Nref+R.comp U
  refine ⟨N,?_⟩
  intro t
  let x := enc.symm (ASDDomains.ofCore E J atlas g μ A Dref 0 2 t)
  filter_upwards [hNref t,hUcore t,hRval (U x),Lp.coeFn_add (Nref x) (R (U x))]
    with p h1 h0 hr hadd
  change (Nref x+R (U x)) p = _
  change (Nref x+R (U x)) p = Nref x p+R (U x) p at hadd
  rw [hadd,h1,hr,h0]
  exact (original_actual_first_jet_perturbation_coefficient_value E J g A a Dref Da
    ASDDomains.coefficientBasis (fun q => φ q • t.val.val q)
      (original_smooth_scalar_mul_tensor E J φ hφ 0 t.val.val t.val.property.1) p).symm


#print axioms original_actual_induced_weighted_gradient_from_essentially_bounded_perturbation
end OriginalEssentialBoundedInducedGradientAssembly


section SameOriginalRawPhysicalPerturbationCoefficientSupply

set_option maxHeartbeats 600000 in
/-- The SAME original weighted high-order perturbation supplies its
literal physical coefficient L2, using the actual original weight. -/
theorem same_original_raw_physical_perturbation_has_actual_coefficient_L2
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hW : S.EndWeightConditions (fun e : Bool => e = false)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (aH : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 S.order)
      (aRef : ASDAdjoint.CovariantTensor S.bundle 1),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 S.order S.weight aH aRef →
      MemLp (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) aRef) 2 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro aH aRef hPhys
  have hb (p : ASDGeometry.Complement S.completion) : ‖S.weight p‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (hW.1.2.1 p).1]
    exact (hW.1.2.1 p).2
  exact original_physical_realization_has_actual_coefficient_L2 S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 S.order S.weight
    hW.1.1.continuous.measurable ⟨1,zero_le_one,hb⟩ aH aRef hPhys

#print axioms same_original_raw_physical_perturbation_has_actual_coefficient_L2
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_AH_PHYSICAL_PERTURBATION_SUPPLIES_ITS_LITERAL_ORIGINAL_COEFFICIENT_L2_WITH_NO_EXTRA_MEASURABILITY_OR_NORM_ASSUMPTION_NOT_HIGH_SOBOLEV_SUP_ESTIMATE_NOT_PASS"
end SameOriginalRawPhysicalPerturbationCoefficientSupply


section OriginalActualModelFourLocalH4
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal WithLp coordinate identification with the original
four-dimensional Euclidean model, with its fixed norm. -/
def originalFourCoordinateToModel : (Fin 4 → ℝ) ≃L[ℝ] Model 4 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm

theorem original_four_coordinate_to_model_value (x : Fin 4 → ℝ) :
    originalFourCoordinateToModel x = WithLp.toLp 2 x := rfl

set_option maxHeartbeats 600000 in
/-- The local fourth-derivative estimate on the SAME Euclidean Model 4
and its actual Lebesgue measure. The fixed coordinate norm comparison
is retained explicitly rather than identifying the two domain norms. -/
theorem original_model_four_local_h4_point_bound
    {f : Model 4 → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (K : Set (Model 4)) (hK : IsCompact K) (hs : tsupport f ⊆ K) (x : Model 4) :
    ‖f x‖ₑ ≤ ENNReal.ofReal (‖originalFourCoordinateToModel.toContinuousLinearMap‖ ^ 4) *
      eLpNorm (iteratedFDeriv ℝ 4 f) 2 volume * (volume K) ^ (1/2 : ℝ) := by
  let e := originalFourCoordinateToModel
  let h := f ∘ e
  have hh : ContDiff ℝ ∞ h := hf.comp e.contDiff
  have hhc : HasCompactSupport h := hc.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
  have hKs : tsupport h ⊆ e ⁻¹' K := by
    apply closure_minimal _ (hK.isClosed.preimage e.continuous)
    intro y hy
    exact hs (subset_closure hy)
  have hp : MeasurePreserving e (volume : Measure (Fin 4 → ℝ)) volume :=
    PiLp.volume_preserving_toLp (Fin 4)
  have hvol : volume (e ⁻¹' K) = volume K := hp.measure_preimage hK.measurableSet.nullMeasurableSet
  have hd (y : Fin 4 → ℝ) : ‖iteratedFDeriv ℝ 4 h y‖ ≤
      ‖e.toContinuousLinearMap‖^4 * ‖iteratedFDeriv ℝ 4 f (e y)‖ := by
    rw [show h = f ∘ e.toContinuousLinearMap from rfl,
      e.toContinuousLinearMap.iteratedFDeriv_comp_right hf y (by simp)]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm,ContinuousLinearEquiv.coe_coe] using
      (iteratedFDeriv ℝ 4 f (e y)).norm_compContinuousLinearMap_le
        (fun _ : Fin 4 => e.toContinuousLinearMap)
  have hdm : AEStronglyMeasurable (iteratedFDeriv ℝ 4 h) volume :=
    (hh.iteratedFDeriv_right (m := ∞) (by simp)).continuous.aestronglyMeasurable
  have hfm : AEStronglyMeasurable (iteratedFDeriv ℝ 4 f) volume :=
    (hf.iteratedFDeriv_right (m := ∞) (by simp)).continuous.aestronglyMeasurable
  have hlp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hdm (Eventually.of_forall hd) 2
  have hLpEq : eLpNorm (fun y : Fin 4 → ℝ => iteratedFDeriv ℝ 4 f (e y)) 2 volume =
      eLpNorm (iteratedFDeriv ℝ 4 f) 2 volume := eLpNorm_comp_measurePreserving hfm hp
  rw [hLpEq] at hlp
  have hb := original_four_coordinate_local_h4_point_bound hh hhc (e ⁻¹' K) hKs (e.symm x)
  have hpoint : h (e.symm x) = f x := by simp only [h,Function.comp_apply,e.apply_symm_apply]
  rw [hpoint,hvol] at hb
  exact hb.trans (by gcongr)

#print axioms original_model_four_local_h4_point_bound
run_cmd Lean.logInfo "AGY30:LOCAL_H4_POINT_ESTIMATE_USES_SAME_ORIGINAL_EUCLIDEAN_MODEL4_ACTUAL_LEBESGUE_VOLUME_AND_EXPLICIT_WITHLP_NORM_COMPARISON_NOT_GLOBAL_RAW_SOBOLEV_BOUND_NOT_PASS"
end OriginalActualModelFourLocalH4


section OriginalActualChartInverseFrame
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

def originalChartFrameCoefficients (g : SmoothMetric (n := n) M) (a : M)
    (z : Model n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => ChartSmoothMetricFrame.frameCoeff g a z i j)

/-- The inverse of the actual smooth orthonormal chart frame is the
explicit metric-dual coefficient matrix G*Pᵀ. -/
def originalChartFrameInverseCoefficients (g : SmoothMetric (n := n) M) (a : M)
    (z : Model n) : Matrix (Fin n) (Fin n) ℝ := fun j i =>
  ∑ l : Fin n, CovariantSobolev.chartMetric g a z j l *
    ChartSmoothMetricFrame.frameCoeff g a z i l

set_option maxHeartbeats 300000 in
theorem original_chart_frame_mul_explicit_inverse (g : SmoothMetric (n := n) M)
    (a : M) (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    ((originalChartFrameCoefficients g a z)*(originalChartFrameInverseCoefficients g a z) :
      Matrix (Fin n) (Fin n) ℝ) = 1 := by
  classical
  apply Matrix.ext
  intro i j
  have hp := VaryingMetricGramSchmidt.normalizedFrame_pair
    (extChartAt (𝓡 n) a).target (CovariantSobolev.chartMetric g a)
    (ChartSmoothMetricFrame.actual_sym g a) (ChartSmoothMetricFrame.actual_pos g a) z hz i j
  change (∑ k : Fin n, ChartSmoothMetricFrame.frameCoeff g a z i k *
    ∑ l : Fin n, CovariantSobolev.chartMetric g a z k l *
      ChartSmoothMetricFrame.frameCoeff g a z j l) = if i = j then 1 else 0
  rw [← hp]
  simp only [VaryingMetricGramSchmidt.metricPair,ChartSmoothMetricFrame.frameCoeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem original_chart_explicit_inverse_mul_frame (g : SmoothMetric (n := n) M)
    (a : M) (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    ((originalChartFrameInverseCoefficients g a z)*(originalChartFrameCoefficients g a z) :
      Matrix (Fin n) (Fin n) ℝ) = 1 := by
  classical
  exact mul_eq_one_comm.mp (original_chart_frame_mul_explicit_inverse g a z hz)

theorem original_chart_explicit_inverse_entry_smooth (g : SmoothMetric (n := n) M)
    (a : M) (j i : Fin n) :
    ContDiffOn ℝ ∞ (fun z => originalChartFrameInverseCoefficients g a z j i)
      (extChartAt (𝓡 n) a).target := by
  apply ContDiffOn.sum
  intro l _
  exact (ChartMetricCoefficients.chartMetric_smooth g a j l).mul
    (ChartSmoothMetricFrame.frameCoeff_entry_smooth g a i l)

#print axioms original_chart_explicit_inverse_mul_frame
#print axioms original_chart_explicit_inverse_entry_smooth
run_cmd Lean.logInfo "AGY30:ACTUAL_ORTHONORMAL_CHART_FRAME_HAS_LITERAL_SMOOTH_METRIC_DUAL_INVERSE_IN_BOTH_DIRECTIONS_NOT_GLOBAL_ORIGINAL_SOBOLEV_BOUND_NOT_PASS"
end OriginalActualChartInverseFrame


section OriginalActualTensorChartDerivativeRecovery

private theorem original_sparse_coordinate_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) (c : ℝ) (v : ι → ℝ) :
    (∑ δ : ι, (if δ = a then c else 0)*v δ) = c*v a := by
  rw [Finset.sum_eq_single a]
  · simp only [ite_true]
  · intro δ _ hd
    simp only [hd,ite_false,zero_mul]
  · intro hd
    exact (hd (Finset.mem_univ a)).elim

set_option maxHeartbeats 900000 in
/-- Recover the literal Euclidean coordinate derivative from the SAME
actual covariant tensor chart operator and its actual lower-order matrix.
The coefficients are the explicit smooth metric-dual inverse frame. -/
theorem original_actual_chart_partial_derivative_from_covariant_operator
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ)
      (F : Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r p))
      (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target →
    ∀ (j : Fin 4) (β : Fin p → Fin 4) (c : Fin r),
      (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ j)) (β,c) =
        ∑ i : Fin 4, originalChartFrameInverseCoefficients g a z j i *
          ((AdjointTensorLocalOperator.tensorOperator E J g A D a bF p F z -
            WithLp.toLp 2 ((AdjointTensorLocalOperator.zeroOrderMatrix E J g A D a bF p z).mulVec
              (WithLp.ofLp (F z)))) (Fin.cons i β,c)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p F z hz j β c
  classical
  let P : Matrix (Fin 4) (Fin 4) ℝ := fun i k => ChartSmoothMetricFrame.frameCoeff g a z i k
  let Q := originalChartFrameInverseCoefficients g a z
  let d : Fin 4 → ℝ := fun k => (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ k)) (β,c)
  let B := WithLp.toLp 2 ((AdjointTensorLocalOperator.zeroOrderMatrix E J g A D a bF p z).mulVec
    (WithLp.ofLp (F z)))
  let H := AdjointTensorLocalOperator.tensorOperator E J g A D a bF p F z-B
  let V (k : Fin 4) := WithLp.toLp 2 ((AdjointTensorLocalOperator.principalMatrix G g a r p k z).mulVec
    (WithLp.ofLp (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ k))))
  have hH : H = ∑ k : Fin 4, V k := by
    change (∑ k : Fin 4, V k)+B-B = _
    exact add_sub_cancel_right _ _
  have hv (i : Fin 4) : H (Fin.cons i β,c) = (P.mulVec d) i := by
    rw [hH]
    have hsum : (∑ k : Fin 4, V k) (Fin.cons i β,c) =
        ∑ k : Fin 4, V k (Fin.cons i β,c) := by
      change (EuclideanSpace.proj (𝕜 := ℝ) (Fin.cons i β,c)) (∑ k : Fin 4, V k) = _
      rw [map_sum]
      rfl
    rw [hsum]
    change (∑ k : Fin 4, V k (Fin.cons i β,c)) = ∑ k : Fin 4, P i k*d k
    apply Finset.sum_congr rfl
    intro k _
    change (∑ δ : TensorHSReadout.Index 4 r p,
      (if δ = (β,c) then ChartSmoothMetricFrame.frameCoeff g a z i k else 0) *
        (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ k)) δ) = _
    exact original_sparse_coordinate_sum (β,c) (P i k)
      (WithLp.ofLp (fderiv ℝ F z (EuclideanSpace.basisFun (Fin 4) ℝ k)))
  have hvfun : (fun i : Fin 4 => H (Fin.cons i β,c)) = P.mulVec d := funext hv
  have hQP : Q*P = 1 := original_chart_explicit_inverse_mul_frame g a z hz
  have hback : Q.mulVec (P.mulVec d) = d := by
    rw [Matrix.mulVec_mulVec,hQP,Matrix.one_mulVec]
  change d j = ∑ i : Fin 4, Q j i*H (Fin.cons i β,c)
  calc
    d j = (Q.mulVec (P.mulVec d)) j := (congrFun hback j).symm
    _ = ∑ i : Fin 4, Q j i*H (Fin.cons i β,c) := by rw [← hvfun]; rfl

#print axioms original_actual_chart_partial_derivative_from_covariant_operator
run_cmd Lean.logInfo "AGY30:LITERAL_ORIGINAL_COVARIANT_TENSOR_CHART_OPERATOR_RECOVERS_EVERY_ACTUAL_EUCLIDEAN_COORDINATE_DERIVATIVE_WITH_SMOOTH_FIXED_METRIC_DUAL_COEFFICIENTS_NOT_GLOBAL_H4_BOUND_NOT_PASS"
end OriginalActualTensorChartDerivativeRecovery


section OriginalActualCoreChartJetDerivative

set_option maxHeartbeats 900000 in
/-- Every original core's actual higher native jets satisfy the literal
local coordinate first-order system. Its next component is the SAME
original covariant jet, rather than an independently chosen derivative. -/
theorem original_actual_core_chart_jet_coordinate_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    ∀ {r : ℕ} (a : ASDGeometry.Complement S.completion)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (degree order : ℕ)
      (c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint degree order),
    let f := fun k : ℕ => AdjointTensorChartReadout.localReadout S.bundle S.adjoint
      S.metricData.metric a bF
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 k);
    ∀ (k : ℕ) (z : Model 4), z ∈ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a →
    ∀ (j : Fin 4) (β : Fin (CovariantSobolev.tensorRank degree k) → Fin 4) (t : Fin r),
      (fderiv ℝ (f k) z (EuclideanSpace.basisFun (Fin 4) ℝ j)) (β,t) =
        ∑ i : Fin 4, originalChartFrameInverseCoefficients S.metricData.metric a z j i *
          ((f (k+1) z) (Fin.cons i β,t)-(WithLp.toLp 2
            ((AdjointTensorLocalOperator.zeroOrderMatrix S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint a bF (CovariantSobolev.tensorRank degree k) z).mulVec
                (WithLp.ofLp (f k z)))) (Fin.cons i β,t)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro r a bF degree order c f k z hz j β t
  let T := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 k
  have hT := AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 k
  have h := original_actual_chart_partial_derivative_from_covariant_operator S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint a bF
    (CovariantSobolev.tensorRank degree k) (f k) z hz.1 j β t
  have hop := AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint a bF
    (CovariantSobolev.tensorRank degree k) T hT z hz
  have hn : AdjointTensorLocalOperator.tensorOperator S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint a bF (CovariantSobolev.tensorRank degree k) (f k) z =
      f (k+1) z := by
    rw [hop]
    rfl
  rw [hn] at h
  simpa only [PiLp.sub_apply] using h

#print axioms original_actual_core_chart_jet_coordinate_derivative
run_cmd Lean.logInfo "AGY30:EVERY_SAME_ORIGINAL_ORBIFOLD_CORE_HIGHER_JET_SATISFIES_LITERAL_NATIVE_COVARIANT_LOCAL_COORDINATE_DERIVATIVE_SYSTEM_NOT_GLOBAL_H4_BOUND_NOT_PASS"
end OriginalActualCoreChartJetDerivative


section OriginalActualModelFourCutoffH4
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 300000 in
/-- A smooth scalar cutoff supported inside the actual chart domain
turns a locally smooth coefficient into a globally smooth compactly
supported function, with its literal product values. -/
theorem original_model_four_supported_scalar_product_smooth
    (U : Set (Model 4)) (hU : IsOpen U) (χ : Model 4 → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ U)
    (f : Model 4 → F) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun y => χ y • f y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul ((hf x (hs hx)).contDiffAt (hU.mem_nhds (hs hx)))
  · have heχ : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have he : (fun y => χ y • f y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [heχ] with y hy
      simp only [hy,Pi.zero_apply,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he

set_option maxHeartbeats 600000 in
/-- The actual local Model 4 estimate is applicable to chart functions
smooth only on their genuine open chart domain. -/
theorem original_model_four_cutoff_local_h4_point_bound
    (U : Set (Model 4)) (hU : IsOpen U) (χ : Model 4 → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U)
    (f : Model 4 → F) (hf : ContDiffOn ℝ ∞ f U)
    (x : Model 4) (hχx : χ x = 1) :
    ‖f x‖ₑ ≤ ENNReal.ofReal (‖originalFourCoordinateToModel.toContinuousLinearMap‖ ^ 4) *
      eLpNorm (iteratedFDeriv ℝ 4 (fun y => χ y • f y)) 2 volume *
        (volume (tsupport χ)) ^ (1/2 : ℝ) := by
  have hfχ := original_model_four_supported_scalar_product_smooth U hU χ hχ hs f hf
  have hcχ : HasCompactSupport (fun y => χ y • f y) := hc.smul_right
  have h := original_model_four_local_h4_point_bound hfχ hcχ (tsupport χ) hc
    (tsupport_smul_subset_left χ f) x
  simpa only [hχx,one_smul] using h

#print axioms original_model_four_cutoff_local_h4_point_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_OPEN_CHART_FUNCTION_CUTOFF_HAS_LITERAL_GLOBAL_SMOOTH_COMPACT_EXTENSION_AND_SAME_MODEL4_LOCAL_H4_POINT_ESTIMATE_NOT_GLOBAL_ORIGINAL_SOBOLEV_BOUND_NOT_PASS"
end OriginalActualModelFourCutoffH4


section OriginalL2EssentialBoundClosed
universe w
variable {P : Type u} [MeasurableSpace P] (μ : Measure P)
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 600000 in
/-- A fixed essential norm bound is preserved by actual strong L2
convergence. The positive excess gives a direct L2 proof, with no
pointwise evaluation or continuity assumption on the limiting class. -/
theorem original_L2_limit_preserves_essential_norm_bound
    (f : ℕ → Lp F 2 μ) (u : Lp F 2 μ) (hlim : Tendsto f atTop (𝓝 u))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ B) :
    ∀ᵐ x ∂μ, ‖u x‖ ≤ B := by
  let g : P → ℝ := fun x => max (‖u x‖-B) 0
  have hgc : Continuous (fun v : F => max (‖v‖-B) 0) := by fun_prop
  have hgm : AEStronglyMeasurable g μ := hgc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have hg : MemLp g 2 μ := (Lp.memLp u).of_le hgm (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hB) (norm_nonneg _))
  let G := hg.toLp g
  have hGnorm (n : ℕ) : ‖G‖ ≤ ‖u-f n‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hg.coeFn_toLp,hb n,Lp.coeFn_sub u (f n)] with x hG hbx hsub
    change ‖hg.toLp g x‖ ≤ ‖(u-f n) x‖
    rw [hG,hsub,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    change max (‖u x‖-B) 0 ≤ ‖u x-f n x‖
    apply max_le
    · have ht := norm_add_le (u x-f n x) (f n x)
      rw [sub_add_cancel] at ht
      linarith
    · exact norm_nonneg _
  have ht : Tendsto (fun n => u-f n) atTop (𝓝 (u-u)) := tendsto_const_nhds.sub hlim
  have htn : Tendsto (fun n => ‖u-f n‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using ht.norm
  have hGzero : G = 0 := norm_eq_zero.mp
    (le_antisymm (ge_of_tendsto' htn hGnorm) (norm_nonneg G))
  have hGae : (fun x => G x) =ᵐ[μ] 0 := by
    rw [hGzero]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [hg.coeFn_toLp,hGae] with x hG hz
  have he : max (‖u x‖-B) 0 = 0 := hG.symm.trans hz
  have hn := le_max_left (‖u x‖-B) 0
  rw [he] at hn
  linarith

#print axioms original_L2_limit_preserves_essential_norm_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_STRONG_L2_LIMIT_PRESERVES_ESSENTIAL_COEFFICIENT_BOUND_BY_POSITIVE_EXCESS_NO_POINTWISE_REPRESENTATIVE_EVALUATION_NOT_GLOBAL_RAW_EMBEDDING_NOT_PASS"
end OriginalL2EssentialBoundClosed


section OriginalDenseCoreEssentialBounds
universe w w'
variable {P : Type u} [MeasurableSpace P] (μ : Measure P)
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem original_L2_fixed_essential_bound_set_isClosed (B : ℝ) (hB : 0 ≤ B) :
    IsClosed {u : Lp F 2 μ | ∀ᵐ q ∂μ, ‖u q‖ ≤ B} := by
  apply IsSeqClosed.isClosed
  intro f u hf hu
  exact original_L2_limit_preserves_essential_norm_bound μ f u hu B hB hf

set_option maxHeartbeats 600000 in
/-- A uniform core Sobolev-to-coefficient estimate extends essential
boundedness to the SAME actual carrier through its continuous L2 readout.
The global original-core estimate is an explicit remaining obligation. -/
theorem original_dense_core_bound_supplies_carrier_essential_bound
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Type w'} (core : C → X) (hd : DenseRange core)
    (N : X →L[ℝ] Lp F 2 μ) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ c : C, ∀ᵐ q ∂μ, ‖N (core c) q‖ ≤ A*‖core c‖) (x : X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ q ∂μ, ‖N x q‖ ≤ B := by
  have hx : x ∈ closure (Set.range core) := by rw [hd.closure_range]; trivial
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp hx
  choose c hc using hs
  obtain ⟨M,hM,hMb⟩ := (Metric.isBounded_range_of_tendsto s ht).exists_pos_norm_le
  have hsb (n : ℕ) : ∀ᵐ q ∂μ, ‖N (s n) q‖ ≤ A*M := by
    have h := hb (c n)
    rw [hc n] at h
    exact h.mono fun q hq => hq.trans
      (mul_le_mul_of_nonneg_left (hMb (s n) (Set.mem_range_self n)) hA)
  have hN : Tendsto (fun n => N (s n)) atTop (𝓝 (N x)) := N.continuous.continuousAt.tendsto.comp ht
  refine ⟨A*M,mul_nonneg hA hM.le,?_⟩
  exact original_L2_limit_preserves_essential_norm_bound μ (fun n => N (s n)) (N x)
    hN (A*M) (mul_nonneg hA hM.le) hsb

#print axioms original_dense_core_bound_supplies_carrier_essential_bound
run_cmd Lean.logInfo "AGY30:DENSE_ACTUAL_CORE_UNIFORM_COEFFICIENT_ESTIMATE_EXTENDS_ESSENTIAL_BOUNDEDNESS_TO_SAME_CONTINUOUS_L2_CARRIER_READOUT_NOT_SUPPLY_OF_ORIGINAL_GLOBAL_CORE_ESTIMATE_NOT_PASS"
end OriginalDenseCoreEssentialBounds


section OriginalActualInverseChartCompactDerivatives
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

set_option maxHeartbeats 300000 in
/-- Every ordinary finite derivative of the SAME explicit inverse chart
frame is bounded on each actual compact subset of the chart target. -/
theorem original_chart_explicit_inverse_compact_derivative_bound
    (g : SmoothMetric (n := n) M) (a : M) (K : Set (Model n))
    (hK : IsCompact K) (hs : K ⊆ (extChartAt (𝓡 n) a).target)
    (m : ℕ) (j i : Fin n) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => originalChartFrameInverseCoefficients g a y j i) z‖ ≤ B := by
  have hf := original_chart_explicit_inverse_entry_smooth g a j i
  have hc := ContinuousOn.continuousOn_iteratedFDeriv hf
    (isOpen_extChartAt_target (I := 𝓡 n) a) (k := m) (by simp)
  obtain ⟨b,hb⟩ := hK.bddAbove_image (hc.norm.mono hs)
  refine ⟨max b 0+1,by positivity,?_⟩
  intro z hz
  exact (hb ⟨z,hz,rfl⟩).trans ((le_max_left b 0).trans (by linarith))

#print axioms original_chart_explicit_inverse_compact_derivative_bound
run_cmd Lean.logInfo "AGY30:SAME_EXPLICIT_NATIVE_CHART_FRAME_INVERSE_HAS_ALL_FINITE_ORDINARY_DERIVATIVES_BOUNDED_ON_ACTUAL_COMPACT_TARGET_SUBSETS_NOT_GLOBAL_UNIFORM_CORE_ESTIMATE_NOT_PASS"
end OriginalActualInverseChartCompactDerivatives


section OriginalFiniteCoefficientMatrixFamilies
universe w w'

set_option maxHeartbeats 600000 in
/-- Literal finite coefficient matrices act continuously between the
SAME Euclidean readout spaces. The parameter uses its ordinary finite
Pi norm; neither Euclidean target norm is replaced. -/
def originalFiniteCoefficientMatrixFamily (ι : Type w) (κ : Type w') [Fintype ι] [Fintype κ] :
    (ι → κ → ℝ) →L[ℝ] EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι := by
  let M (a : ι → κ → ℝ) : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι := {
    toFun v := WithLp.toLp 2 (fun i => ∑ j : κ, a i j*v j)
    map_add' u v := by
      apply PiLp.ext
      intro i
      change (∑ j : κ, a i j*(u j+v j)) = (∑ j : κ, a i j*u j)+(∑ j : κ, a i j*v j)
      simp only [mul_add,Finset.sum_add_distrib]
    map_smul' c v := by
      apply PiLp.ext
      intro i
      change (∑ j : κ, a i j*(c*v j)) = c*(∑ j : κ, a i j*v j)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring }
  let L : (ι → κ → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) := {
    toFun a := (M a).toContinuousLinearMap
    map_add' a b := by
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro i
      change (∑ j : κ, (a i j+b i j)*v j) = (∑ j : κ, a i j*v j)+(∑ j : κ, b i j*v j)
      simp only [add_mul,Finset.sum_add_distrib]
    map_smul' c a := by
      apply ContinuousLinearMap.ext
      intro v
      apply PiLp.ext
      intro i
      change (∑ j : κ, (c*a i j)*v j) = c*(∑ j : κ, a i j*v j)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring }
  exact L.toContinuousLinearMap

theorem original_finite_coefficient_matrix_family_value
    (ι : Type w) (κ : Type w') [Fintype ι] [Fintype κ]
    (a : ι → κ → ℝ) (v : EuclideanSpace ℝ κ) (i : ι) :
    originalFiniteCoefficientMatrixFamily ι κ a v i = ∑ j : κ, a i j*v j := rfl

/-- Evaluation of the new first slot of a full tensor readout, in the
same original ordered tensor index. -/
def originalTensorFirstReadoutBlock (n r p : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (TensorHSReadout.Index n r (p+1)) →L[ℝ]
      EuclideanSpace ℝ (TensorHSReadout.Index n r p) := by
  let L : EuclideanSpace ℝ (TensorHSReadout.Index n r (p+1)) →ₗ[ℝ]
      EuclideanSpace ℝ (TensorHSReadout.Index n r p) := {
    toFun v := WithLp.toLp 2 (fun δ => v (Fin.cons i δ.1,δ.2))
    map_add' u v := rfl
    map_smul' c v := rfl }
  exact L.toContinuousLinearMap

theorem original_tensor_first_readout_block_value (n r p : ℕ) (i : Fin n)
    (v : EuclideanSpace ℝ (TensorHSReadout.Index n r (p+1)))
    (δ : TensorHSReadout.Index n r p) :
    originalTensorFirstReadoutBlock n r p i v δ = v (Fin.cons i δ.1,δ.2) := rfl

#print axioms originalFiniteCoefficientMatrixFamily
#print axioms originalTensorFirstReadoutBlock
run_cmd Lean.logInfo "AGY30:LITERAL_FINITE_COORDINATE_MATRIX_ACTION_AND_ORDERED_TENSOR_FIRST_SLOT_BLOCK_ARE_BOUNDED_CONTINUOUS_LINEAR_FAMILIES_IN_SAME_EUCLIDEAN_READOUT_NORMS_NOT_GLOBAL_NATIVE_DERIVATIVE_ESTIMATE_NOT_PASS"
end OriginalFiniteCoefficientMatrixFamilies


section OriginalTensorCoordinateRecoveryFamilies

def originalCoordinateDerivativeSlotLift (n r p : ℕ) (j : Fin n) :
    EuclideanSpace ℝ (TensorHSReadout.Index n r p) →L[ℝ]
      Model n →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index n r p) :=
  ContinuousLinearMap.smulRightL ℝ (Model n) _ (EuclideanSpace.proj (𝕜 := ℝ) j)

theorem original_coordinate_derivative_slot_lift_value (n r p : ℕ) (j : Fin n)
    (v : EuclideanSpace ℝ (TensorHSReadout.Index n r p)) (w : Model n) :
    originalCoordinateDerivativeSlotLift n r p j v w = w j • v := rfl

/-- The literal inverse-frame/connection-coefficient reconstruction
of the coordinate derivative, as a bounded operator on two neighboring
SAME original finite tensor readouts. -/
def originalCoordinateTensorDerivativeRecovery (n r p : ℕ)
    (Q : Fin n → Fin n → ℝ)
    (B : TensorHSReadout.Index n r (p+1) → TensorHSReadout.Index n r p → ℝ) :
    (EuclideanSpace ℝ (TensorHSReadout.Index n r (p+1)) ×
      EuclideanSpace ℝ (TensorHSReadout.Index n r p)) →L[ℝ]
        Model n →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index n r p) := by
  let M := originalFiniteCoefficientMatrixFamily
    (TensorHSReadout.Index n r (p+1)) (TensorHSReadout.Index n r p) B
  let H := ContinuousLinearMap.fst ℝ
      (EuclideanSpace ℝ (TensorHSReadout.Index n r (p+1)))
      (EuclideanSpace ℝ (TensorHSReadout.Index n r p)) -
    M.comp (ContinuousLinearMap.snd ℝ
      (EuclideanSpace ℝ (TensorHSReadout.Index n r (p+1)))
      (EuclideanSpace ℝ (TensorHSReadout.Index n r p)))
  let C := ∑ j : Fin n, ∑ i : Fin n, Q j i •
    (originalCoordinateDerivativeSlotLift n r p j).comp (originalTensorFirstReadoutBlock n r p i)
  exact C.comp H

set_option maxHeartbeats 600000 in
theorem original_coordinate_tensor_derivative_recovery_basis_value
    (n r p : ℕ) (Q : Fin n → Fin n → ℝ)
    (B : TensorHSReadout.Index n r (p+1) → TensorHSReadout.Index n r p → ℝ)
    (u : EuclideanSpace ℝ (TensorHSReadout.Index n r (p+1)))
    (v : EuclideanSpace ℝ (TensorHSReadout.Index n r p)) (j : Fin n) :
    originalCoordinateTensorDerivativeRecovery n r p Q B (u,v)
      (EuclideanSpace.basisFun (Fin n) ℝ j) =
      ∑ i : Fin n, Q j i • originalTensorFirstReadoutBlock n r p i
        (u-originalFiniteCoefficientMatrixFamily
          (TensorHSReadout.Index n r (p+1)) (TensorHSReadout.Index n r p) B v) := by
  classical
  simp [originalCoordinateTensorDerivativeRecovery,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    original_coordinate_derivative_slot_lift_value,EuclideanSpace.basisFun_apply,smul_sub,Finset.sum_sub_distrib]

#print axioms originalCoordinateTensorDerivativeRecovery
#print axioms original_coordinate_tensor_derivative_recovery_basis_value
run_cmd Lean.logInfo "AGY30:LITERAL_TWO_NEIGHBOR_TENSOR_JET_COORDINATE_DERIVATIVE_RECOVERY_IS_A_BOUNDED_OPERATOR_WITH_FIXED_INVERSE_FRAME_AND_ACTUAL_LOWER_MATRIX_NOT_GLOBAL_CORE_ESTIMATE_NOT_PASS"
end OriginalTensorCoordinateRecoveryFamilies


section OriginalTensorCoordinateRecoverySmoothness
universe w

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_coordinate_tensor_derivative_recovery_contDiffOn
    {Z : Type w} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (n r p : ℕ) (U : Set Z)
    (Q : Z → Fin n → Fin n → ℝ)
    (B : Z → TensorHSReadout.Index n r (p+1) → TensorHSReadout.Index n r p → ℝ)
    (hQ : ∀ j i, ContDiffOn ℝ ∞ (fun z => Q z j i) U)
    (hB : ∀ γ δ, ContDiffOn ℝ ∞ (fun z => B z γ δ) U) :
    ContDiffOn ℝ ∞ (fun z => originalCoordinateTensorDerivativeRecovery n r p (Q z) (B z)) U := by
  letI : NormedAddCommGroup (Model n →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index n r p)) := inferInstance
  letI : NormedSpace ℝ (Model n →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index n r p)) := inferInstance
  letI : NormedAddCommGroup (EuclideanSpace ℝ (TensorHSReadout.Index n r (p+1)) →L[ℝ]
      Model n →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index n r p)) := inferInstance
  letI : NormedSpace ℝ (EuclideanSpace ℝ (TensorHSReadout.Index n r (p+1)) →L[ℝ]
      Model n →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index n r p)) := inferInstance
  have hBm : ContDiffOn ℝ ∞ B U := by
    apply contDiffOn_pi.mpr
    intro γ
    apply contDiffOn_pi.mpr
    intro δ
    exact hB γ δ
  have hM : ContDiffOn ℝ ∞ (fun z => originalFiniteCoefficientMatrixFamily
      (TensorHSReadout.Index n r (p+1)) (TensorHSReadout.Index n r p) (B z)) U :=
    (originalFiniteCoefficientMatrixFamily
      (TensorHSReadout.Index n r (p+1)) (TensorHSReadout.Index n r p)).contDiff.comp_contDiffOn hBm
  have hC : ContDiffOn ℝ ∞ (fun z => ∑ j : Fin n, ∑ i : Fin n, Q z j i •
      (originalCoordinateDerivativeSlotLift n r p j).comp (originalTensorFirstReadoutBlock n r p i)) U := by
    apply ContDiffOn.sum
    intro j _
    apply ContDiffOn.sum
    intro i _
    exact (hQ j i).smul contDiffOn_const
  have hH : ContDiffOn ℝ ∞ (fun z => ContinuousLinearMap.fst ℝ
        (EuclideanSpace ℝ (TensorHSReadout.Index n r (p+1)))
        (EuclideanSpace ℝ (TensorHSReadout.Index n r p)) -
      (originalFiniteCoefficientMatrixFamily
        (TensorHSReadout.Index n r (p+1)) (TensorHSReadout.Index n r p) (B z)).comp
          (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (TensorHSReadout.Index n r (p+1)))
            (EuclideanSpace ℝ (TensorHSReadout.Index n r p)))) U :=
    contDiffOn_const.sub (hM.clm_comp contDiffOn_const)
  exact hC.clm_comp hH

#print axioms original_coordinate_tensor_derivative_recovery_contDiffOn
run_cmd Lean.logInfo "AGY30:ACTUAL_FINITE_TENSOR_DERIVATIVE_RECOVERY_OPERATOR_DEPENDS_SMOOTHLY_ON_ITS_LITERAL_INVERSE_FRAME_AND_LOWER_CONNECTION_COEFFICIENTS_NOT_GLOBAL_ORIGINAL_CORE_ESTIMATE_NOT_PASS"
end OriginalTensorCoordinateRecoverySmoothness


section OriginalActualTensorChartRecoveryFamily

def originalActualTensorChartDerivativeRecovery
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ),
      Model 4 → (EuclideanSpace ℝ (TensorHSReadout.Index 4 r (p+1)) ×
        EuclideanSpace ℝ (TensorHSReadout.Index 4 r p)) →L[ℝ]
          Model 4 →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index 4 r p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p z
  exact originalCoordinateTensorDerivativeRecovery 4 r p
    (fun j i => originalChartFrameInverseCoefficients g a z j i)
    (fun γ δ => AdjointTensorLocalOperator.zeroOrderMatrix E J g A D a bF p z γ δ)

set_option maxHeartbeats 900000 in
theorem original_actual_tensor_chart_derivative_recovery_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ),
      ContDiffOn ℝ ∞ (originalActualTensorChartDerivativeRecovery E J g A D a bF p)
        (AdjointTensorChartReadout.chartDomain E J a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p
  apply original_coordinate_tensor_derivative_recovery_contDiffOn
  · intro j i
    exact (original_chart_explicit_inverse_entry_smooth g a j i).mono fun z hz => hz.1
  · intro γ δ
    exact AdjointTensorLocalOperator.zeroOrderMatrix_contDiffOn E J g A D a bF p γ δ

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_actual_tensor_chart_derivative_recovery_compact_bound
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ)
      (C : Set (Model 4)), IsCompact C → C ⊆ AdjointTensorChartReadout.chartDomain E J a →
      ∃ B : ℝ, 0 < B ∧ ∀ z ∈ C,
        ‖originalActualTensorChartDerivativeRecovery E J g A D a bF p z‖ ≤ B := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p C hC hs
  letI : NormedAddCommGroup (Model 4 →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index 4 r p)) := inferInstance
  letI : NormedSpace ℝ (Model 4 →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index 4 r p)) := inferInstance
  letI : NormedAddCommGroup ((EuclideanSpace ℝ (TensorHSReadout.Index 4 r (p+1)) ×
      EuclideanSpace ℝ (TensorHSReadout.Index 4 r p)) →L[ℝ]
        Model 4 →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index 4 r p)) := inferInstance
  have hc := (original_actual_tensor_chart_derivative_recovery_smooth E J g A D a bF p).continuousOn
  obtain ⟨b,hb⟩ := hC.bddAbove_image (hc.norm.mono hs)
  refine ⟨max b 0+1,by positivity,?_⟩
  intro z hz
  have hb0 : b ≤ max b 0+1 := by linarith [le_max_left b 0]
  exact (hb ⟨z,hz,rfl⟩).trans hb0

#print axioms original_actual_tensor_chart_derivative_recovery_smooth
#print axioms original_actual_tensor_chart_derivative_recovery_compact_bound
run_cmd Lean.logInfo "AGY30:SAME_ACTUAL_NATIVE_TENSOR_CHART_DERIVATIVE_RECOVERY_OPERATOR_IS_SMOOTH_AND_COMPACTLY_BOUNDED_FROM_ACTUAL_GEOMETRIC_COEFFICIENTS_NOT_YET_FULL_HIGHER_CORE_ESTIMATE_NOT_PASS"
end OriginalActualTensorChartRecoveryFamily


section OriginalActualTensorChartRecoveryValue

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- The smooth compactly bounded reconstruction is the SAME actual
coordinate derivative of the original tensor, on its genuine chart. -/
theorem original_actual_tensor_chart_derivative_recovery_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (z : Model 4), z ∈ AdjointTensorChartReadout.chartDomain E J a →
      fderiv ℝ (AdjointTensorChartReadout.localReadout E J g a bF T) z =
        originalActualTensorChartDerivativeRecovery E J g A D a bF p z
          (AdjointTensorChartReadout.localReadout E J g a bF
            (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) z,
            AdjointTensorChartReadout.localReadout E J g a bF T z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p T hT z hz
  let f := AdjointTensorChartReadout.localReadout E J g a bF T
  let f1 := AdjointTensorChartReadout.localReadout E J g a bF
    (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT)
  let Q := fun j i : Fin 4 => originalChartFrameInverseCoefficients g a z j i
  let B := fun γ δ => AdjointTensorLocalOperator.zeroOrderMatrix E J g A D a bF p z γ δ
  let R := originalActualTensorChartDerivativeRecovery E J g A D a bF p z
  let M := originalFiniteCoefficientMatrixFamily
    (TensorHSReadout.Index 4 r (p+1)) (TensorHSReadout.Index 4 r p) B
  let H := f1 z-M (f z)
  have hM : M (f z) = WithLp.toLp 2
      ((AdjointTensorLocalOperator.zeroOrderMatrix E J g A D a bF p z).mulVec (WithLp.ofLp (f z))) := rfl
  have hop := AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout E J g A D a bF p T hT z hz
  have hRbasis (j : Fin 4) : R (f1 z,f z) (EuclideanSpace.basisFun (Fin 4) ℝ j) =
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
    apply PiLp.ext
    intro δ
    have hr := original_coordinate_tensor_derivative_recovery_basis_value 4 r p Q B (f1 z) (f z) j
    change R (f1 z,f z) (EuclideanSpace.basisFun (Fin 4) ℝ j) =
      ∑ i : Fin 4, Q j i • originalTensorFirstReadoutBlock 4 r p i H at hr
    rw [hr]
    have he : (∑ i : Fin 4, Q j i • originalTensorFirstReadoutBlock 4 r p i H) δ =
        ∑ i : Fin 4, Q j i*H (Fin.cons i δ.1,δ.2) := by
      change (EuclideanSpace.proj (𝕜 := ℝ) δ)
        (∑ i : Fin 4, Q j i • originalTensorFirstReadoutBlock 4 r p i H) = _
      rw [map_sum]
      rfl
    rw [he]
    have hd := original_actual_chart_partial_derivative_from_covariant_operator E J g A D a bF p f z hz.1
      j δ.1 δ.2
    rw [hop] at hd
    have hH : H = f1 z-WithLp.toLp 2
        ((AdjointTensorLocalOperator.zeroOrderMatrix E J g A D a bF p z).mulVec (WithLp.ofLp (f z))) := by
      rw [show H = f1 z-M (f z) from rfl,hM]
    simpa only [hH] using hd.symm
  apply ContinuousLinearMap.ext
  intro w
  have hw := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr' w
  rw [← hw,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,hRbasis j]

#print axioms original_actual_tensor_chart_derivative_recovery_value
run_cmd Lean.logInfo "AGY30:SMOOTH_COMPACTLY_BOUNDED_ACTUAL_TENSOR_CHART_RECOVERY_OPERATOR_HAS_LITERAL_ORIGINAL_NATIVE_COVARIANT_DERIVATIVE_VALUE_NOT_GLOBAL_HIGHER_CORE_ESTIMATE_NOT_PASS"
end OriginalActualTensorChartRecoveryValue


section OriginalTwoJetCoefficientProductDerivative
universe w w' w'' w'''
variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type w'} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type w''} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type w'''} [NormedAddCommGroup H] [NormedSpace ℝ H]

set_option maxHeartbeats 300000 in
/-- One concrete differentiation step for the coefficient expansion of
an actual neighboring-jet system. The current and next native jet slots
remain in their original spaces and in their exact linear order. -/
theorem original_coefficient_product_derivative_from_two_jet_system
    (C : E → F →L[ℝ] H) (u : E → F) (x v : E)
    (hC : DifferentiableAt ℝ C x) (hu : DifferentiableAt ℝ u x)
    (uNext : G) (R : (G × F) →L[ℝ] E →L[ℝ] F)
    (hR : fderiv ℝ u x = R (uNext,u x)) :
    fderiv ℝ (fun y => C y (u y)) x v =
      ((fderiv ℝ C x v) (u x)+C x (R (0,u x) v))+C x (R (uNext,0) v) := by
  have ht : (uNext,u x) = (0,u x)+(uNext,0) := by ext <;> simp
  rw [fderiv_clm_apply hC hu,hR]
  change C x (R (uNext,u x) v)+(fderiv ℝ C x v) (u x) = _
  rw [ht,map_add,ContinuousLinearMap.add_apply,map_add]
  abel

#print axioms original_coefficient_product_derivative_from_two_jet_system
run_cmd Lean.logInfo "AGY30:ACTUAL_TWO_NEIGHBOR_JET_SYSTEM_GIVES_LITERAL_COEFFICIENT_PRODUCT_DERIVATIVE_STEP_FOR_FINITE_ORDER_EXPANSION_NOT_FULL_ORDER4_CORE_ESTIMATE_NOT_PASS"
end OriginalTwoJetCoefficientProductDerivative


section OriginalActualCompactChartFirstEstimate

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- One actual compact chart constant bounds the ordinary first
derivative of EVERY original smooth tensor by its SAME neighboring
native covariant readouts. The constant is independent of the tensor. -/
theorem original_actual_compact_chart_first_derivative_estimate
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ)
      (C : Set (Model 4)), IsCompact C → C ⊆ AdjointTensorChartReadout.chartDomain E J a →
      ∃ B : ℝ, 0 < B ∧
        ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
          (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (z : Model 4), z ∈ C →
          ‖fderiv ℝ (AdjointTensorChartReadout.localReadout E J g a bF T) z‖ ≤
            B*(‖AdjointTensorChartReadout.localReadout E J g a bF
              (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) z‖+
              ‖AdjointTensorChartReadout.localReadout E J g a bF T z‖) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p C hC hs
  letI : NormedAddCommGroup (Model 4 →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index 4 r p)) := inferInstance
  letI : NormedSpace ℝ (Model 4 →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index 4 r p)) := inferInstance
  letI : NormedAddCommGroup ((EuclideanSpace ℝ (TensorHSReadout.Index 4 r (p+1)) ×
      EuclideanSpace ℝ (TensorHSReadout.Index 4 r p)) →L[ℝ]
        Model 4 →L[ℝ] EuclideanSpace ℝ (TensorHSReadout.Index 4 r p)) := inferInstance
  obtain ⟨B,hB,hBb⟩ := original_actual_tensor_chart_derivative_recovery_compact_bound E J g A D a bF p C hC hs
  refine ⟨B,hB,?_⟩
  intro T hT z hz
  rw [original_actual_tensor_chart_derivative_recovery_value E J g A D a bF p T hT z (hs hz)]
  let u := AdjointTensorChartReadout.localReadout E J g a bF
    (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) z
  let v := AdjointTensorChartReadout.localReadout E J g a bF T z
  have hp : ‖(u,v)‖ ≤ ‖u‖+‖v‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg v)) (le_add_of_nonneg_left (norm_nonneg u))
  exact ((originalActualTensorChartDerivativeRecovery E J g A D a bF p z).le_opNorm (u,v)).trans
    (mul_le_mul (hBb z hz) hp (norm_nonneg (u,v)) hB.le)

#print axioms original_actual_compact_chart_first_derivative_estimate
run_cmd Lean.logInfo "AGY30:ONE_ACTUAL_COMPACT_CHART_CONSTANT_CONTROLS_ALL_ORIGINAL_SMOOTH_TENSOR_FIRST_COORDINATE_DERIVATIVES_BY_SAME_NATIVE_NEIGHBOR_JETS_NOT_FULL_ORDER4_GLOBAL_CORE_ESTIMATE_NOT_PASS"
end OriginalActualCompactChartFirstEstimate


section OriginalGradedJetPrefixMaps
universe w

/-- A finite prefix of the literal graded readout spaces, with the
ordinary existing finite Pi norm. -/
abbrev OriginalJetPrefix (V : ℕ → Type w) (m : ℕ) := ∀ j : Fin (m+1), V j.val

variable (V : ℕ → Type w) [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)]

def originalJetPrefixZero : OriginalJetPrefix V 0 →L[ℝ] V 0 := by
  let L : OriginalJetPrefix V 0 →ₗ[ℝ] V 0 := {
    toFun u := u (0 : Fin 1)
    map_add' u v := rfl
    map_smul' c u := rfl }
  exact L.toContinuousLinearMap

def originalJetPrefixTruncate (m : ℕ) : OriginalJetPrefix V (m+1) →L[ℝ] OriginalJetPrefix V m := by
  let L : OriginalJetPrefix V (m+1) →ₗ[ℝ] OriginalJetPrefix V m := {
    toFun u := fun j => u j.castSucc
    map_add' u v := rfl
    map_smul' c u := rfl }
  exact L.toContinuousLinearMap

def originalJetPrefixNeighbors (m : ℕ) (j : Fin (m+1)) :
    OriginalJetPrefix V (m+1) →L[ℝ] (V (j.val+1) × V j.val) := by
  let L : OriginalJetPrefix V (m+1) →ₗ[ℝ] (V (j.val+1) × V j.val) := {
    toFun u := (u j.succ,u j.castSucc)
    map_add' u v := rfl
    map_smul' c u := rfl }
  exact L.toContinuousLinearMap

theorem original_jet_prefix_zero_value (u : OriginalJetPrefix V 0) :
    originalJetPrefixZero V u = u (0 : Fin 1) := rfl

theorem original_jet_prefix_truncate_value (m : ℕ) (u : OriginalJetPrefix V (m+1)) (j : Fin (m+1)) :
    originalJetPrefixTruncate V m u j = u j.castSucc := rfl

theorem original_jet_prefix_neighbors_value (m : ℕ) (j : Fin (m+1)) (u : OriginalJetPrefix V (m+1)) :
    originalJetPrefixNeighbors V m j u = (u j.succ,u j.castSucc) := rfl

#print axioms originalJetPrefixTruncate
#print axioms originalJetPrefixNeighbors
run_cmd Lean.logInfo "AGY30:SAME_GRADED_FINITE_JET_PREFIX_HAS_LITERAL_BOUNDED_TRUNCATION_AND_NEIGHBOR_VALUE_MAPS_WITH_EXISTING_PI_NORMS_NOT_HIGHER_DERIVATIVE_RECURRENCE_NOT_PASS"
end OriginalGradedJetPrefixMaps


section OriginalGradedPrefixDerivativeAssembly
universe w w'
variable (V : ℕ → Type w) [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)]
  (E : Type w') [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- Assemble the actual neighboring-jet directional operators into the
derivative of one finite graded prefix, with literal component values. -/
def originalJetPrefixDerivativeAssembly (m : ℕ) :
    (∀ j : Fin (m+1), (V (j.val+1) × V j.val) →L[ℝ] E →L[ℝ] V j.val) →L[ℝ]
      OriginalJetPrefix V (m+1) →L[ℝ] E →L[ℝ] OriginalJetPrefix V m := by
  letI : NormedAddCommGroup (E →L[ℝ] OriginalJetPrefix V m) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] OriginalJetPrefix V m) := inferInstance
  let D (R : ∀ j : Fin (m+1), (V (j.val+1) × V j.val) →L[ℝ] E →L[ℝ] V j.val)
      (u : OriginalJetPrefix V (m+1)) : E →ₗ[ℝ] OriginalJetPrefix V m := {
    toFun v := fun j => R j (originalJetPrefixNeighbors V m j u) v
    map_add' v w := by
      funext j
      exact (R j (originalJetPrefixNeighbors V m j u)).map_add v w
    map_smul' c v := by
      funext j
      exact (R j (originalJetPrefixNeighbors V m j u)).map_smul c v }
  let A (R : ∀ j : Fin (m+1), (V (j.val+1) × V j.val) →L[ℝ] E →L[ℝ] V j.val) :
      OriginalJetPrefix V (m+1) →ₗ[ℝ] (E →L[ℝ] OriginalJetPrefix V m) := {
    toFun u := (D R u).toContinuousLinearMap
    map_add' u v := by
      apply ContinuousLinearMap.ext
      intro e
      funext j
      change R j (originalJetPrefixNeighbors V m j (u+v)) e =
        R j (originalJetPrefixNeighbors V m j u) e+R j (originalJetPrefixNeighbors V m j v) e
      rw [map_add,map_add,ContinuousLinearMap.add_apply]
    map_smul' c u := by
      apply ContinuousLinearMap.ext
      intro e
      funext j
      change R j (originalJetPrefixNeighbors V m j (c • u)) e =
        c • R j (originalJetPrefixNeighbors V m j u) e
      simp only [map_smul,ContinuousLinearMap.smul_apply,RingHom.id_apply] }
  let L : (∀ j : Fin (m+1), (V (j.val+1) × V j.val) →L[ℝ] E →L[ℝ] V j.val) →ₗ[ℝ]
      (OriginalJetPrefix V (m+1) →L[ℝ] E →L[ℝ] OriginalJetPrefix V m) := {
    toFun R := (A R).toContinuousLinearMap
    map_add' R S := by
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      funext j
      rfl
    map_smul' c R := by
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      funext j
      rfl }
  exact L.toContinuousLinearMap

theorem original_jet_prefix_derivative_assembly_value (m : ℕ)
    (R : ∀ j : Fin (m+1), (V (j.val+1) × V j.val) →L[ℝ] E →L[ℝ] V j.val)
    (u : OriginalJetPrefix V (m+1)) (v : E) (j : Fin (m+1)) :
    originalJetPrefixDerivativeAssembly V E m R u v j = R j (u j.succ,u j.castSucc) v := rfl

#print axioms originalJetPrefixDerivativeAssembly
run_cmd Lean.logInfo "AGY30:ACTUAL_NEIGHBOR_DIRECTIONAL_JET_OPERATORS_ASSEMBLE_INTO_BOUNDED_LINEAR_FINITE_GRADED_PREFIX_DERIVATIVE_WITH_LITERAL_VALUES_NOT_MIXED_ORDER4_ESTIMATE_NOT_PASS"
end OriginalGradedPrefixDerivativeAssembly


section OriginalGradedPrefixSmoothDerivative
universe w w' w''
variable (V : ℕ → Type w) [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)]
  (E : Type w') [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_jet_prefix_derivative_assembly_smooth
    {Z : Type w''} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (m : ℕ) (U : Set Z)
    (R : Z → ∀ j : Fin (m+1), (V (j.val+1) × V j.val) →L[ℝ] E →L[ℝ] V j.val)
    (hR : ∀ j, ContDiffOn ℝ ∞ (fun z => R z j) U) :
    ContDiffOn ℝ ∞ (fun z => originalJetPrefixDerivativeAssembly V E m (R z)) U := by
  letI : NormedAddCommGroup (E →L[ℝ] OriginalJetPrefix V m) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] OriginalJetPrefix V m) := inferInstance
  exact (originalJetPrefixDerivativeAssembly V E m).contDiff.comp_contDiffOn (contDiffOn_pi.mpr hR)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The finite prefix of the SAME graded functions has the literal
assembled derivative whenever its actual neighboring derivative values
are supplied. No higher derivative is chosen independently. -/
theorem original_graded_jet_prefix_derivative_value
    (m : ℕ) (f : ∀ j : ℕ, E → V j) (x : E)
    (hf : ∀ j, DifferentiableAt ℝ (f j) x)
    (R : ∀ j : Fin (m+1), (V (j.val+1) × V j.val) →L[ℝ] E →L[ℝ] V j.val)
    (hR : ∀ j : Fin (m+1), fderiv ℝ (f j.val) x = R j (f (j.val+1) x,f j.val x)) :
    fderiv ℝ (fun y => (fun j : Fin (m+1) => f j.val y : OriginalJetPrefix V m)) x =
      originalJetPrefixDerivativeAssembly V E m R
        (fun j : Fin (m+2) => f j.val x) := by
  rw [fderiv_pi (fun j : Fin (m+1) => hf j.val)]
  apply ContinuousLinearMap.ext
  intro v
  funext j
  rw [original_jet_prefix_derivative_assembly_value]
  change fderiv ℝ (f j.val) x v = R j (f (j.val+1) x,f j.val x) v
  rw [hR j]

theorem original_graded_jet_prefix_truncation_value
    (m : ℕ) (f : ∀ j : ℕ, E → V j) (x : E) :
    originalJetPrefixTruncate V m (fun j : Fin (m+2) => f j.val x) =
      (fun j : Fin (m+1) => f j.val x) := rfl

#print axioms original_graded_jet_prefix_derivative_value
run_cmd Lean.logInfo "AGY30:SMOOTH_ASSEMBLED_GRADED_PREFIX_DERIVATIVE_HAS_LITERAL_SAME_FUNCTION_JET_VALUES_AND_EXACT_TRUNCATION_NOT_MIXED_ORDER4_GLOBAL_CORE_ESTIMATE_NOT_PASS"
end OriginalGradedPrefixSmoothDerivative


section OriginalGradedCoefficientDerivativeStep
universe w w'
variable (V : ℕ → Type w) [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)]
  (E : Type w') [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option synthInstance.maxHeartbeats 100000 in
def originalJetCoefficientDerivativeStep (m : ℕ) (v : E)
    (C : E → OriginalJetPrefix V m →L[ℝ] V 0)
    (D : E → OriginalJetPrefix V (m+1) →L[ℝ] E →L[ℝ] OriginalJetPrefix V m)
    (x : E) : OriginalJetPrefix V (m+1) →L[ℝ] V 0 :=
  (fderiv ℝ C x v).comp (originalJetPrefixTruncate V m) +
    (C x).comp ((ContinuousLinearMap.apply ℝ (OriginalJetPrefix V m) v).comp (D x))

theorem original_jet_coefficient_derivative_step_value (m : ℕ) (v : E)
    (C : E → OriginalJetPrefix V m →L[ℝ] V 0)
    (D : E → OriginalJetPrefix V (m+1) →L[ℝ] E →L[ℝ] OriginalJetPrefix V m)
    (x : E) (u : OriginalJetPrefix V (m+1)) :
    originalJetCoefficientDerivativeStep V E m v C D x u =
      (fderiv ℝ C x v) (originalJetPrefixTruncate V m u)+C x (D x u v) := rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_jet_coefficient_derivative_step_smooth
    (m : ℕ) (v : E) (U : Set E) (hU : IsOpen U)
    (C : E → OriginalJetPrefix V m →L[ℝ] V 0)
    (D : E → OriginalJetPrefix V (m+1) →L[ℝ] E →L[ℝ] OriginalJetPrefix V m)
    (hC : ContDiffOn ℝ ∞ C U) (hD : ContDiffOn ℝ ∞ D U) :
    ContDiffOn ℝ ∞ (originalJetCoefficientDerivativeStep V E m v C D) U := by
  letI : NormedAddCommGroup (OriginalJetPrefix V m →L[ℝ] V 0) := inferInstance
  letI : NormedSpace ℝ (OriginalJetPrefix V m →L[ℝ] V 0) := inferInstance
  letI : NormedAddCommGroup (E →L[ℝ] OriginalJetPrefix V m) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] OriginalJetPrefix V m) := inferInstance
  have hc : ContDiffOn ℝ ∞ (fun x => fderiv ℝ C x v) U :=
    (hC.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const
  have h1 : ContDiffOn ℝ ∞ (fun x => (fderiv ℝ C x v).comp (originalJetPrefixTruncate V m)) U :=
    hc.clm_comp contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun x => (C x).comp
      ((ContinuousLinearMap.apply ℝ (OriginalJetPrefix V m) v).comp (D x))) U :=
    hC.clm_comp (contDiffOn_const.clm_comp hD)
  exact h1.add h2

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The coefficient step differentiates the SAME graded-prefix value,
using its actual assembled derivative and exact truncation identity. -/
theorem original_jet_coefficient_derivative_step_product_value
    (m : ℕ) (v : E)
    (C : E → OriginalJetPrefix V m →L[ℝ] V 0)
    (D : E → OriginalJetPrefix V (m+1) →L[ℝ] E →L[ℝ] OriginalJetPrefix V m)
    (f : E → OriginalJetPrefix V m) (x : E) (uNext : OriginalJetPrefix V (m+1))
    (hC : DifferentiableAt ℝ C x) (hf : DifferentiableAt ℝ f x)
    (htr : originalJetPrefixTruncate V m uNext = f x)
    (hD : fderiv ℝ f x = D x uNext) :
    fderiv ℝ (fun y => C y (f y)) x v =
      originalJetCoefficientDerivativeStep V E m v C D x uNext := by
  rw [fderiv_clm_apply hC hf,hD,original_jet_coefficient_derivative_step_value]
  change C x (D x uNext v)+(fderiv ℝ C x v) (f x) =
    (fderiv ℝ C x v) (originalJetPrefixTruncate V m uNext)+C x (D x uNext v)
  rw [htr]
  exact add_comm _ _

#print axioms originalJetCoefficientDerivativeStep
#print axioms original_jet_coefficient_derivative_step_product_value
run_cmd Lean.logInfo "AGY30:GRADED_JET_COEFFICIENT_DIFFERENTIATION_STEP_HAS_LITERAL_BOUNDED_VALUE_SMOOTHNESS_AND_EXACT_SAME_PREFIX_PRODUCT_DERIVATIVE_NOT_ORDER4_OR_GLOBAL_CORE_ESTIMATE_NOT_PASS"
end OriginalGradedCoefficientDerivativeStep


section OriginalGradedMixedCoefficient
universe w w'
variable (V : ℕ → Type w) [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)]
  (E : Type w') [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option synthInstance.maxHeartbeats 100000 in
def originalMixedJetCoefficient (dirs : ℕ → E) (χ : E → ℝ)
    (D : ∀ m : ℕ, E → OriginalJetPrefix V (m+1) →L[ℝ] E →L[ℝ] OriginalJetPrefix V m) :
    (m : ℕ) → E → OriginalJetPrefix V m →L[ℝ] V 0
  | 0 => fun x => χ x • originalJetPrefixZero V
  | m+1 => originalJetCoefficientDerivativeStep V E m (dirs m)
      (originalMixedJetCoefficient dirs χ D m) (D m)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
theorem original_mixed_jet_coefficient_smooth
    (dirs : ℕ → E) (χ : E → ℝ)
    (D : ∀ m : ℕ, E → OriginalJetPrefix V (m+1) →L[ℝ] E →L[ℝ] OriginalJetPrefix V m)
    (U : Set E) (hU : IsOpen U) (hχ : ContDiffOn ℝ ∞ χ U)
    (hD : ∀ m, ContDiffOn ℝ ∞ (D m) U) (m : ℕ) :
    ContDiffOn ℝ ∞ (originalMixedJetCoefficient V E dirs χ D m) U := by
  induction m with
  | zero => exact hχ.smul contDiffOn_const
  | succ m ih =>
    exact original_jet_coefficient_derivative_step_smooth V E m (dirs m) U hU
      (originalMixedJetCoefficient V E dirs χ D m) (D m) ih (hD m)

#print axioms originalMixedJetCoefficient
#print axioms original_mixed_jet_coefficient_smooth
run_cmd Lean.logInfo "AGY30:FINITE_GRADED_MIXED_DERIVATIVE_COEFFICIENT_IS_CONCRETE_RECURSION_AND_SMOOTH_FROM_SAME_GEOMETRIC_PREFIX_DERIVATIVES_NOT_YET_VALUE_OR_GLOBAL_CORE_ESTIMATE_NOT_PASS"
end OriginalGradedMixedCoefficient


section OriginalGradedMixedCoefficientValue
universe w w'
variable (V : ℕ → Type w) [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)]
  (E : Type w') [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def originalFixedDirectionalIterate (dirs : ℕ → E) (f : E → V 0) : ℕ → E → V 0
  | 0 => f
  | m+1 => fun x => fderiv ℝ (originalFixedDirectionalIterate dirs f m) x (dirs m)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- The recursively constructed coefficient has the literal iterated
directional derivative of the SAME cutoff times the zeroth component.
Its operators depend only on the given geometric system and cutoff. -/
theorem original_mixed_jet_coefficient_represents_actual_iterate
    (dirs : ℕ → E) (χ : E → ℝ)
    (D : ∀ m : ℕ, E → OriginalJetPrefix V (m+1) →L[ℝ] E →L[ℝ] OriginalJetPrefix V m)
    (U : Set E) (hU : IsOpen U) (hχ : ContDiffOn ℝ ∞ χ U)
    (hD : ∀ m, ContDiffOn ℝ ∞ (D m) U)
    (f : ∀ j : ℕ, E → V j) (hf : ∀ j, ContDiffOn ℝ ∞ (f j) U)
    (hDf : ∀ (m : ℕ) (x : E), x ∈ U →
      fderiv ℝ (fun y => (fun j : Fin (m+1) => f j.val y : OriginalJetPrefix V m)) x =
        D m x (fun j : Fin (m+2) => f j.val x)) (m : ℕ) :
    ∀ x ∈ U, originalFixedDirectionalIterate V E dirs (fun y => χ y • f 0 y) m x =
      originalMixedJetCoefficient V E dirs χ D m x (fun j : Fin (m+1) => f j.val x) := by
  induction m with
  | zero => intro x hx; rfl
  | succ m ih =>
    intro x hx
    have hC := original_mixed_jet_coefficient_smooth V E dirs χ D U hU hχ hD m
    have hF : ContDiffOn ℝ ∞
        (fun y => (fun j : Fin (m+1) => f j.val y : OriginalJetPrefix V m)) U :=
      contDiffOn_pi.mpr (fun j => hf j.val)
    have he : originalFixedDirectionalIterate V E dirs (fun y => χ y • f 0 y) m =ᶠ[𝓝 x]
        (fun y => originalMixedJetCoefficient V E dirs χ D m y (fun j : Fin (m+1) => f j.val y)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih y hy
    change fderiv ℝ (originalFixedDirectionalIterate V E dirs (fun y => χ y • f 0 y) m) x (dirs m) = _
    rw [he.fderiv_eq]
    exact original_jet_coefficient_derivative_step_product_value V E m (dirs m)
      (originalMixedJetCoefficient V E dirs χ D m) (D m)
      (fun y => (fun j : Fin (m+1) => f j.val y : OriginalJetPrefix V m)) x
      (fun j : Fin (m+2) => f j.val x)
      (((hC x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      (((hF x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) rfl (hDf m x hx)

#print axioms originalFixedDirectionalIterate
#print axioms original_mixed_jet_coefficient_represents_actual_iterate
run_cmd Lean.logInfo "AGY30:CONCRETE_RECURSIVE_GRADED_COEFFICIENT_HAS_EXACT_SAME_CUTOFF_ZERO_COMPONENT_ITERATED_DIRECTIONAL_DERIVATIVE_VALUE_NOT_GLOBAL_ORIGINAL_CORE_ESTIMATE_NOT_PASS"
end OriginalGradedMixedCoefficientValue


section OriginalGradedMixedCompactEstimate
universe w w'
variable (V : ℕ → Type w) [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)]
  (E : Type w') [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_mixed_jet_coefficient_compact_bound
    (dirs : ℕ → E) (χ : E → ℝ)
    (D : ∀ m : ℕ, E → OriginalJetPrefix V (m+1) →L[ℝ] E →L[ℝ] OriginalJetPrefix V m)
    (U : Set E) (hU : IsOpen U) (hχ : ContDiffOn ℝ ∞ χ U)
    (hD : ∀ m, ContDiffOn ℝ ∞ (D m) U)
    (m : ℕ) (K : Set E) (hK : IsCompact K) (hs : K ⊆ U) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K,
      ‖originalMixedJetCoefficient V E dirs χ D m x‖ ≤ B := by
  letI : NormedAddCommGroup (OriginalJetPrefix V m →L[ℝ] V 0) := inferInstance
  letI : NormedSpace ℝ (OriginalJetPrefix V m →L[ℝ] V 0) := inferInstance
  have hc := (original_mixed_jet_coefficient_smooth V E dirs χ D U hU hχ hD m).continuousOn
  obtain ⟨b,hb⟩ := hK.bddAbove_image (hc.norm.mono hs)
  refine ⟨max b 0+1,by positivity,?_⟩
  intro x hx
  have hb0 : b ≤ max b 0+1 := by linarith [le_max_left b 0]
  exact (hb ⟨x,hx,rfl⟩).trans hb0

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- One compact constant controls the actual mixed derivative of every
solution of the SAME geometric graded first-order system by its literal
finite jet values. No global original-core estimate is assumed here. -/
theorem original_graded_system_compact_uniform_mixed_estimate
    (dirs : ℕ → E) (χ : E → ℝ)
    (D : ∀ m : ℕ, E → OriginalJetPrefix V (m+1) →L[ℝ] E →L[ℝ] OriginalJetPrefix V m)
    (U : Set E) (hU : IsOpen U) (hχ : ContDiffOn ℝ ∞ χ U)
    (hD : ∀ m, ContDiffOn ℝ ∞ (D m) U)
    (m : ℕ) (K : Set E) (hK : IsCompact K) (hs : K ⊆ U) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (f : ∀ j : ℕ, E → V j), (∀ j, ContDiffOn ℝ ∞ (f j) U) →
      (∀ (k : ℕ) (x : E), x ∈ U →
        fderiv ℝ (fun y => (fun j : Fin (k+1) => f j.val y : OriginalJetPrefix V k)) x =
          D k x (fun j : Fin (k+2) => f j.val x)) →
      ∀ x ∈ K, ‖originalFixedDirectionalIterate V E dirs (fun y => χ y • f 0 y) m x‖ ≤
        B*∑ j : Fin (m+1), ‖f j.val x‖ := by
  obtain ⟨B,hB,hBb⟩ := original_mixed_jet_coefficient_compact_bound V E dirs χ D U hU hχ hD m K hK hs
  refine ⟨B,hB,?_⟩
  intro f hf hDf x hx
  rw [original_mixed_jet_coefficient_represents_actual_iterate V E dirs χ D U hU hχ hD f hf hDf m x (hs hx)]
  have hp : ‖(fun j : Fin (m+1) => f j.val x : OriginalJetPrefix V m)‖ ≤
      ∑ j : Fin (m+1), ‖f j.val x‖ := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (f j.val x))).mpr
    intro j
    exact Finset.single_le_sum (fun j _ => norm_nonneg (f j.val x)) (Finset.mem_univ j)
  exact ((originalMixedJetCoefficient V E dirs χ D m x).le_opNorm _).trans
    (mul_le_mul (hBb x hx) hp (norm_nonneg _) hB.le)

#print axioms original_graded_system_compact_uniform_mixed_estimate
run_cmd Lean.logInfo "AGY30:SAME_SMOOTH_GEOMETRIC_GRADED_SYSTEM_SUPPLIES_UNIFORM_COMPACT_ACTUAL_MIXED_DERIVATIVE_ESTIMATE_FOR_ALL_ORIGINAL_JET_VALUES_NOT_GLOBAL_RAW_CORE_ESTIMATE_NOT_PASS"
end OriginalGradedMixedCompactEstimate


section OriginalActualGradedJetData

abbrev OriginalTensorJetReadoutSpace (r p j : ℕ) :=
  EuclideanSpace ℝ (TensorHSReadout.Index 4 r (CovariantSobolev.tensorRank p j))

def originalActualTensorJetChartFamily
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      ∀ j : ℕ, Model 4 → OriginalTensorJetReadoutSpace r p j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p T hT j
  exact AdjointTensorChartReadout.localReadout E J g a bF
    (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_actual_tensor_jet_chart_family_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (j : ℕ),
      ContDiffOn ℝ ∞ (originalActualTensorJetChartFamily E J g A D a bF p T hT j)
        (AdjointTensorChartReadout.chartDomain E J a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p T hT j
  exact AdjointTensorChartReadout.localReadout_smooth E J g a bF
    (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j)
    (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j)

set_option synthInstance.maxHeartbeats 100000 in
def originalActualTensorJetPrefixDerivative
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p m : ℕ),
      Model 4 → OriginalJetPrefix (OriginalTensorJetReadoutSpace r p) (m+1) →L[ℝ]
        Model 4 →L[ℝ] OriginalJetPrefix (OriginalTensorJetReadoutSpace r p) m := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p m z
  exact originalJetPrefixDerivativeAssembly (OriginalTensorJetReadoutSpace r p) (Model 4) m
    (fun j : Fin (m+1) => originalActualTensorChartDerivativeRecovery E J g A D a bF
      (CovariantSobolev.tensorRank p j.val) z)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
theorem original_actual_tensor_jet_prefix_derivative_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p m : ℕ),
      ContDiffOn ℝ ∞ (originalActualTensorJetPrefixDerivative E J g A D a bF p m)
        (AdjointTensorChartReadout.chartDomain E J a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p m
  exact original_jet_prefix_derivative_assembly_smooth (OriginalTensorJetReadoutSpace r p) (Model 4) m
    (AdjointTensorChartReadout.chartDomain E J a)
    (fun z => fun j : Fin (m+1) => originalActualTensorChartDerivativeRecovery E J g A D a bF
      (CovariantSobolev.tensorRank p j.val) z)
    (fun j => original_actual_tensor_chart_derivative_recovery_smooth E J g A D a bF
      (CovariantSobolev.tensorRank p j.val))

#print axioms originalActualTensorJetPrefixDerivative
#print axioms original_actual_tensor_jet_prefix_derivative_smooth
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_HIGHER_TENSOR_CHART_READOUTS_AND_THEIR_SAME_GEOMETRIC_GRADED_PREFIX_DERIVATIVE_OPERATOR_ARE_CONCRETE_AND_SMOOTH_NOT_GLOBAL_CORE_ESTIMATE_NOT_PASS"
end OriginalActualGradedJetData


section OriginalActualGradedMixedEstimate

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
theorem original_actual_tensor_jet_prefix_derivative_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (m : ℕ)
      (z : Model 4), z ∈ AdjointTensorChartReadout.chartDomain E J a →
      fderiv ℝ (fun y => (fun j : Fin (m+1) =>
        originalActualTensorJetChartFamily E J g A D a bF p T hT j.val y)) z =
        originalActualTensorJetPrefixDerivative E J g A D a bF p m z
          (fun j : Fin (m+2) => originalActualTensorJetChartFamily E J g A D a bF p T hT j.val z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p T hT m z hz
  let f := originalActualTensorJetChartFamily E J g A D a bF p T hT
  have hf (j : ℕ) : DifferentiableAt ℝ (f j) z :=
    (((original_actual_tensor_jet_chart_family_smooth E J g A D a bF p T hT j) z hz).contDiffAt
      ((AdjointTensorLocalOperator.chartDomain_isOpen E J a).mem_nhds hz)).differentiableAt (by simp)
  refine original_graded_jet_prefix_derivative_value (OriginalTensorJetReadoutSpace r p) (Model 4)
    m f z hf (fun j : Fin (m+1) => originalActualTensorChartDerivativeRecovery E J g A D a bF
      (CovariantSobolev.tensorRank p j.val) z) ?_
  intro j
  let Tj := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val
  have hTj := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j.val
  have h := original_actual_tensor_chart_derivative_recovery_value E J g A D a bF
    (CovariantSobolev.tensorRank p j.val) Tj hTj z hz
  change fderiv ℝ (AdjointTensorChartReadout.localReadout E J g a bF Tj) z =
    originalActualTensorChartDerivativeRecovery E J g A D a bF (CovariantSobolev.tensorRank p j.val) z
      (AdjointTensorChartReadout.localReadout E J g a bF
        (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT (j.val+1)) z,
       AdjointTensorChartReadout.localReadout E J g a bF Tj z)
  rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
  exact h

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- The actual metric/reference connection and compact chart alone give
the mixed derivative constant for EVERY original smooth tensor. -/
theorem original_actual_compact_chart_uniform_mixed_derivative_estimate
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ)
      (dirs : ℕ → Model 4) (χ : Model 4 → ℝ),
      ContDiffOn ℝ ∞ χ (AdjointTensorChartReadout.chartDomain E J a) →
    ∀ (m : ℕ) (C : Set (Model 4)), IsCompact C → C ⊆ AdjointTensorChartReadout.chartDomain E J a →
      ∃ B : ℝ, 0 < B ∧
        ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
          (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (z : Model 4), z ∈ C →
          ‖originalFixedDirectionalIterate (OriginalTensorJetReadoutSpace r p) (Model 4) dirs
            (fun y => χ y • AdjointTensorChartReadout.localReadout E J g a bF T y) m z‖ ≤
            B*∑ j : Fin (m+1), ‖originalActualTensorJetChartFamily E J g A D a bF p T hT j.val z‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p dirs χ hχ m C hC hs
  obtain ⟨B,hB,hBb⟩ := original_graded_system_compact_uniform_mixed_estimate
    (OriginalTensorJetReadoutSpace r p) (Model 4) dirs χ
    (originalActualTensorJetPrefixDerivative E J g A D a bF p)
    (AdjointTensorChartReadout.chartDomain E J a) (AdjointTensorLocalOperator.chartDomain_isOpen E J a)
    hχ (fun k => original_actual_tensor_jet_prefix_derivative_smooth E J g A D a bF p k) m C hC hs
  refine ⟨B,hB,?_⟩
  intro T hT z hz
  exact hBb (originalActualTensorJetChartFamily E J g A D a bF p T hT)
    (fun j => original_actual_tensor_jet_chart_family_smooth E J g A D a bF p T hT j)
    (fun k z hz => original_actual_tensor_jet_prefix_derivative_value E J g A D a bF p T hT k z hz)
    z hz

#print axioms original_actual_compact_chart_uniform_mixed_derivative_estimate
run_cmd Lean.logInfo "AGY30:SAME_ACTUAL_NATIVE_GEOMETRIC_DATA_SUPPLY_UNIFORM_COMPACT_MIXED_DERIVATIVE_ESTIMATE_FOR_ALL_ORIGINAL_SMOOTH_TENSORS_NOT_GLOBAL_FULL_AXIS_END_CORE_ESTIMATE_NOT_PASS"
end OriginalActualGradedMixedEstimate

section OriginalFixedDirectionalCalculus
universe w w' w''
variable (V : ℕ → Type w) [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)]
  (E : Type w') [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem original_fixed_directional_iterate_smooth (dirs : ℕ → E) (f : E → V 0)
    (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (originalFixedDirectionalIterate V E dirs f m) := by
  induction m with
  | zero => exact hf
  | succ m ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem original_fixed_directional_iterate_tsupport (dirs : ℕ → E) (f : E → V 0) (m : ℕ) :
    tsupport (originalFixedDirectionalIterate V E dirs f m) ⊆ tsupport f := by
  induction m with
  | zero => exact Set.Subset.refl _
  | succ m ih => exact (tsupport_fderiv_apply_subset ℝ (dirs m)).trans ih

variable (E' : Type w'') [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

set_option maxHeartbeats 600000 in
theorem original_fixed_directional_iterate_comp_linear (dirs : ℕ → E) (e : E →L[ℝ] E')
    (f : E' → V 0) (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    originalFixedDirectionalIterate V E dirs (f ∘ e) m =
      (originalFixedDirectionalIterate V E' (fun j => e (dirs j)) f m) ∘ e := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext x
    change fderiv ℝ (originalFixedDirectionalIterate V E dirs (f ∘ e) m) x (dirs m) = _
    rw [ih]
    have hd := ((original_fixed_directional_iterate_smooth V E' (fun j => e (dirs j)) f hf m).differentiable
      (by simp)).differentiableAt (x := e x)
    rw [fderiv_comp x hd e.differentiableAt, e.fderiv]
    rfl

end OriginalFixedDirectionalCalculus

section OriginalModelFourDirectionalFTC
universe w
variable (V : ℕ → Type w) [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)]

def originalFourCoordinateDirections (j : ℕ) : Fin 4 → ℝ :=
  Pi.single ⟨j % 4, Nat.mod_lt j (by decide)⟩ 1

def originalModelFourCoordinateDirections (j : ℕ) : Model 4 :=
  originalFourCoordinateToModel (originalFourCoordinateDirections j)

theorem original_four_coordinate_mixed_derivative_is_fixed_iterate
    (f : (Fin 4 → ℝ) → V 0) :
    originalFourCoordinateMixedDerivative f =
      originalFixedDirectionalIterate V (Fin 4 → ℝ) originalFourCoordinateDirections f 4 := rfl

set_option maxHeartbeats 600000 in
/-- Four actual coordinate FTC steps on the SAME Euclidean Model 4,
with the literal ordered directional derivative and original volume. -/
theorem original_model_four_grid_point_bound (f : Model 4 → V 0)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Model 4) :
    ‖f x‖ₑ ≤ ∫⁻ y : Model 4,
      ‖originalFixedDirectionalIterate V (Model 4) originalModelFourCoordinateDirections f 4 y‖ₑ := by
  let e := originalFourCoordinateToModel
  let h := f ∘ e
  let H := originalFixedDirectionalIterate V (Model 4) originalModelFourCoordinateDirections f 4
  have hh : ContDiff ℝ ∞ h := hf.comp e.contDiff
  have hhc : HasCompactSupport h := hc.comp_isClosedEmbedding e.toHomeomorph.isClosedEmbedding
  have hH : ContDiff ℝ ∞ H := original_fixed_directional_iterate_smooth V (Model 4)
    originalModelFourCoordinateDirections f hf 4
  have heq : originalFourCoordinateMixedDerivative h = H ∘ e := by
    rw [original_four_coordinate_mixed_derivative_is_fixed_iterate V]
    exact original_fixed_directional_iterate_comp_linear V (Fin 4 → ℝ) (Model 4)
      originalFourCoordinateDirections e.toContinuousLinearMap f hf 4
  have hp : MeasurePreserving e (volume : Measure (Fin 4 → ℝ)) volume :=
    PiLp.volume_preserving_toLp (Fin 4)
  have hi : (∫⁻ y : Fin 4 → ℝ, ‖H (e y)‖ₑ) = ∫⁻ y : Model 4, ‖H y‖ₑ :=
    hp.lintegral_comp hH.continuous.enorm.measurable
  have hb := original_four_coordinate_grid_bound_is_full_volume_integral hh hhc (e.symm x)
  have hpoint : h (e.symm x) = f x := by simp only [h, Function.comp_apply, e.apply_symm_apply]
  rw [hpoint, heq] at hb
  exact hb.trans_eq hi

set_option maxHeartbeats 600000 in
theorem original_model_four_grid_local_L2_point_bound (f : Model 4 → V 0)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (K : Set (Model 4)) (hs : tsupport f ⊆ K) (x : Model 4) :
    ‖f x‖ₑ ≤ eLpNorm
      (originalFixedDirectionalIterate V (Model 4) originalModelFourCoordinateDirections f 4)
      2 (volume.restrict K) * (volume K) ^ (1/2 : ℝ) := by
  let H := originalFixedDirectionalIterate V (Model 4) originalModelFourCoordinateDirections f 4
  have hH : ContDiff ℝ ∞ H := original_fixed_directional_iterate_smooth V (Model 4)
    originalModelFourCoordinateDirections f hf 4
  have hg : AEStronglyMeasurable H volume := hH.continuous.aestronglyMeasurable
  have hsup : Function.support (fun y => ‖H y‖ₑ) ⊆ K := by
    intro y hy
    apply hs
    apply original_fixed_directional_iterate_tsupport V (Model 4)
      originalModelFourCoordinateDirections f 4
    apply subset_closure
    change ‖H y‖ₑ ≠ 0 at hy
    change H y ≠ 0
    intro hz
    apply hy
    simp only [hz, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  calc
    ‖f x‖ₑ ≤ ∫⁻ y : Model 4, ‖H y‖ₑ := original_model_four_grid_point_bound V f hf hc x
    _ = ∫⁻ y in K, ‖H y‖ₑ := (setLIntegral_eq_of_support_subset hsup).symm
    _ = eLpNorm H 1 (volume.restrict K) := (eLpNorm_one_eq_lintegral_enorm hg.restrict).symm
    _ ≤ eLpNorm H 2 (volume.restrict K) * (volume K) ^ (1/2 : ℝ) := by
      convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
        (by norm_num) hg.restrict using 1 <;> norm_num

#print axioms original_model_four_grid_local_L2_point_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_MODEL4_POINTWISE_FTC_BOUND_USES_LITERAL_FOUR_ORDERED_FIXED_DIRECTIONAL_DERIVATIVES_AND_RESTRICTED_L2_SAME_VOLUME_NOT_GLOBAL_CORE_ESTIMATE_NOT_PASS"
end OriginalModelFourDirectionalFTC


section OriginalGradedPointwiseL2Bound
universe w w'
variable {P : Type u} [MeasurableSpace P] (μ : Measure P)
  (V : ℕ → Type w) [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  {F : Type w'} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 600000 in
theorem original_graded_pointwise_bound_supplies_L2_estimate
    (m : ℕ) (f : ∀ j : ℕ, P → V j)
    (hf : ∀ j : Fin (m+1), AEStronglyMeasurable (f j.val) μ)
    (H : P → F) (hH : AEStronglyMeasurable H μ) (B : ℝ)
    (hb : ∀ᵐ x ∂μ, ‖H x‖ ≤ B*∑ j : Fin (m+1), ‖f j.val x‖) :
    eLpNorm H 2 μ ≤ ENNReal.ofReal B * ∑ j : Fin (m+1), eLpNorm (f j.val) 2 μ := by
  let g : P → ℝ := fun x => ∑ j : Fin (m+1), ‖f j.val x‖
  have hg (x : P) : 0 ≤ g x := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hb' : ∀ᵐ x ∂μ, ‖H x‖ ≤ B*‖g x‖ := hb.mono fun x hx => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hg x)] using hx
  have hsum : eLpNorm g 2 μ ≤ ∑ j : Fin (m+1), eLpNorm (f j.val) 2 μ := by
    have heq : g = ∑ j : Fin (m+1), (fun x => ‖f j.val x‖) := by
      funext x
      simp only [g, Finset.sum_apply]
    rw [heq]
    exact (eLpNorm_sum_le (by norm_num)).trans_eq
      (Finset.sum_congr rfl fun j _ => eLpNorm_norm (f j.val) (hf j))
  apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hH hb' 2).trans
  gcongr

#print axioms original_graded_pointwise_bound_supplies_L2_estimate
end OriginalGradedPointwiseL2Bound

section OriginalActualChartCutoffPointL2Bound

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
/-- One actual compact chart cutoff supplies a point bound for every
original smooth tensor from the local L2 norms of its SAME covariant
jets through order four. Global-axis and end localization is separate. -/
theorem original_actual_chart_cutoff_point_bound_by_same_jet_L2
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (p : ℕ)
      (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ AdjointTensorChartReadout.chartDomain E J a →
      ∃ B : ℝ, 0 < B ∧
        ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
          (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (x : Model 4), χ x = 1 →
          ‖AdjointTensorChartReadout.localReadout E J g a bF T x‖ₑ ≤
            ENNReal.ofReal B *
              (∑ j : Fin 5, eLpNorm (originalActualTensorJetChartFamily E J g A D a bF p T hT j.val)
                2 (volume.restrict (tsupport χ))) * (volume (tsupport χ)) ^ (1/2 : ℝ) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p χ hχ hc hs
  obtain ⟨B,hB,hBb⟩ := original_actual_compact_chart_uniform_mixed_derivative_estimate E J g A D a bF p
    originalModelFourCoordinateDirections χ hχ.contDiffOn 4 (tsupport χ) hc hs
  refine ⟨B,hB,?_⟩
  intro T hT x hχx
  let V := OriginalTensorJetReadoutSpace r p
  let f := originalActualTensorJetChartFamily E J g A D a bF p T hT
  let F := fun y => χ y • f 0 y
  let H := originalFixedDirectionalIterate V (Model 4) originalModelFourCoordinateDirections F 4
  have hU := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hF : ContDiff ℝ ∞ F := original_model_four_supported_scalar_product_smooth
    (AdjointTensorChartReadout.chartDomain E J a) hU χ hχ hs (f 0)
    (original_actual_tensor_jet_chart_family_smooth E J g A D a bF p T hT 0)
  have hH : AEStronglyMeasurable H (volume.restrict (tsupport χ)) :=
    (original_fixed_directional_iterate_smooth V (Model 4) originalModelFourCoordinateDirections F hF 4).continuous.aestronglyMeasurable
  have hf (j : Fin 5) : AEStronglyMeasurable (f j.val) (volume.restrict (tsupport χ)) :=
    ((original_actual_tensor_jet_chart_family_smooth E J g A D a bF p T hT j.val).continuousOn.mono hs).aestronglyMeasurable hc.measurableSet
  have hb : ∀ᵐ z ∂volume.restrict (tsupport χ), ‖H z‖ ≤ B*∑ j : Fin 5, ‖f j.val z‖ := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
    exact hBb T hT z hz
  have hL2 := original_graded_pointwise_bound_supplies_L2_estimate
    (volume.restrict (tsupport χ)) V 4 f hf H hH B hb
  have hbpoint := original_model_four_grid_local_L2_point_bound V F hF hc.smul_right
    (tsupport χ) (tsupport_smul_subset_left χ (f 0)) x
  have hpoint : F x = AdjointTensorChartReadout.localReadout E J g a bF T x := by
    simp only [F, hχx, one_smul]
    rfl
  rw [hpoint] at hbpoint
  apply hbpoint.trans
  gcongr

#print axioms original_actual_chart_cutoff_point_bound_by_same_jet_L2
run_cmd Lean.logInfo "AGY30:ACTUAL_CHART_CUTOFF_POINT_BOUND_BY_SAME_NATIVE_COVARIANT_JET_L2_THROUGH_ORDER4_WITH_GEOMETRY_ONLY_CONSTANT_NOT_GLOBAL_FULL_AXIS_END_CORE_BOUND_NOT_PASS"
end OriginalActualChartCutoffPointL2Bound


section OriginalCompactPositiveDensityComparison

set_option maxHeartbeats 600000 in
theorem original_compact_positive_density_measure_bound
    (U C : Set (Model 4)) (hC : IsCompact C) (hs : C ⊆ U)
    (ρ : Model 4 → ℝ) (hρ : ContinuousOn ρ C) (hp : ∀ x ∈ C, 0 < ρ x) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (volume : Measure (Model 4)).restrict C ≤
      c • LocalWeightedMatrixIBP.localWeightedVolume U ρ := by
  obtain ⟨lo,hlo,hb⟩ := hC.exists_forall_le' hρ hp
  let c := (ENNReal.ofReal lo)⁻¹
  have hc0 : ENNReal.ofReal lo ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hlo)
  have hct : ENNReal.ofReal lo ≠ ⊤ := ENNReal.ofReal_ne_top
  have hl : (ENNReal.ofReal lo) • (volume : Measure (Model 4)).restrict C ≤
      ((volume : Measure (Model 4)).restrict C).withDensity (fun z => ENNReal.ofReal (ρ z)) := by
    rw [← MeasureTheory.withDensity_const]
    apply MeasureTheory.withDensity_mono
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal (hb z hz)
  have hm : ((volume : Measure (Model 4)).restrict C).withDensity (fun z => ENNReal.ofReal (ρ z)) =
      (LocalWeightedMatrixIBP.localWeightedVolume U ρ).restrict C := by
    rw [LocalWeightedMatrixIBP.localWeightedVolume, MeasureTheory.restrict_withDensity hC.measurableSet,
      Measure.restrict_restrict_of_subset hs]
  refine ⟨c, ENNReal.inv_ne_top.mpr hc0, ?_⟩
  calc
    (volume : Measure (Model 4)).restrict C = c •
        ((ENNReal.ofReal lo) • (volume : Measure (Model 4)).restrict C) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
    _ ≤ c • (((volume : Measure (Model 4)).restrict C).withDensity
        (fun z => ENNReal.ofReal (ρ z))) := smul_le_smul_left _ hl
    _ ≤ c • LocalWeightedMatrixIBP.localWeightedVolume U ρ := by
      rw [hm]
      exact smul_le_smul_left _ Measure.restrict_le_self

#print axioms original_compact_positive_density_measure_bound
end OriginalCompactPositiveDensityComparison

section OriginalActualCompactChartL2Comparison

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- On one actual compact chart, the literal Lebesgue L2 readout is
controlled by the original global CFC readout using the SAME metric
volume and its actual positive density. The constant is tensor-independent. -/
theorem original_actual_compact_chart_L2_readout_bound
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {r s : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ →
    ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (b : Module.Basis (Fin s) ℝ ASDAdjoint.AdjointModel)
      (C : Set (Model 4)), IsCompact C → C ⊆ AdjointTensorChartReadout.chartDomain E J a →
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
        ∀ (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
          (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
          MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            ASDAdjoint.AdjointModel g q b (T q)) 2 μ →
          eLpNorm (AdjointTensorChartReadout.localReadout E J g a bF T) 2 (volume.restrict C) ≤
            M * eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
              ASDAdjoint.AdjointModel g q b (T q)) 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r s g a μ hμ bF b C hC hs
  have hCt : C ⊆ (extChartAt (𝓡 4) a).target := fun z hz => (hs hz).1
  obtain ⟨c,hc,hm⟩ := original_compact_positive_density_measure_bound
    (AdjointTensorChartReadout.chartDomain E J a) C hC hs
    (AdjointCoordinateDensity.density G g a)
    ((AdjointCoordinateDensity.density_contDiffOn g a).continuousOn.mono hCt)
    (fun z hz => AdjointCoordinateDensity.density_pos g a z (hCt hz))
  refine ⟨c ^ (1/2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc, ?_⟩
  intro p T hT hTl
  have hl : eLpNorm (AdjointTensorChartReadout.localReadout E J g a bF T) 2 (volume.restrict C) ≤
      c ^ (1/2 : ℝ) * eLpNorm (AdjointTensorChartReadout.localReadout E J g a bF T) 2
        (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a)
          (AdjointCoordinateDensity.density G g a)) := by
    convert eLpNorm_le_of_measure_le_smul hm
      (f := AdjointTensorChartReadout.localReadout E J g a bF T) (p := 2) using 1 <;>
      norm_num [smul_eq_mul]
  apply hl.trans
  gcongr
  exact AdjointLocalReadoutLp.eLpNorm_localReadout_le_old E J g a μ hμ bF b T hT hTl

#print axioms original_actual_compact_chart_L2_readout_bound
run_cmd Lean.logInfo "AGY30:SAME_ACTUAL_POSITIVE_METRIC_DENSITY_GIVES_COMPACT_CHART_LEBESGUE_L2_BOUND_BY_ORIGINAL_GLOBAL_CFC_L2_NOT_FULL_AXIS_OR_END_UNIFORM_ESTIMATE_NOT_PASS"
end OriginalActualCompactChartL2Comparison


section OriginalActualChartCutoffGlobalJetL2Bound

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1400000 in
/-- A genuine local chart point estimate by the SAME original global
native jet L2 norms. The geometry/cutoff constant is finite and independent
of the tensor. Uniform full-axis and both-end estimates remain separate. -/
theorem original_actual_chart_cutoff_point_bound_by_original_global_jet_L2
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {r s : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ →
    ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (b : Module.Basis (Fin s) ℝ ASDAdjoint.AdjointModel)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (p : ℕ)
      (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ AdjointTensorChartReadout.chartDomain E J a →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
          (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
          (∀ j : Fin 5, MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            ASDAdjoint.AdjointModel g q b
              (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val q)) 2 μ) →
          ∀ x : Model 4, χ x = 1 →
            ‖AdjointTensorChartReadout.localReadout E J g a bF T x‖ₑ ≤ C *
              ∑ j : Fin 5, eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
                ASDAdjoint.AdjointModel g q b
                  (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val q)) 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r s g a μ hμ bF b A D p χ hχ hc hs
  obtain ⟨B,hB,hBb⟩ := original_actual_chart_cutoff_point_bound_by_same_jet_L2 E J g A D a bF p χ hχ hc hs
  obtain ⟨M,hM,hMb⟩ := original_actual_compact_chart_L2_readout_bound E J g a μ hμ bF b
    (tsupport χ) hc hs
  let v : ℝ≥0∞ := (volume (tsupport χ)) ^ (1/2 : ℝ)
  have hv : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc.measure_lt_top.ne
  refine ⟨ENNReal.ofReal B*M*v, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) hv, ?_⟩
  intro T hT hTl x hχx
  let L := fun j : Fin 5 => eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    ASDAdjoint.AdjointModel g q b (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val q)) 2 μ
  have hl (j : Fin 5) : eLpNorm (originalActualTensorJetChartFamily E J g A D a bF p T hT j.val)
      2 (volume.restrict (tsupport χ)) ≤ M*L j :=
    hMb (CovariantSobolev.tensorRank p j.val)
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val)
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j.val) (hTl j)
  calc
    ‖AdjointTensorChartReadout.localReadout E J g a bF T x‖ₑ ≤ ENNReal.ofReal B *
        (∑ j : Fin 5, eLpNorm (originalActualTensorJetChartFamily E J g A D a bF p T hT j.val)
          2 (volume.restrict (tsupport χ))) * v := hBb T hT x hχx
    _ ≤ ENNReal.ofReal B * (∑ j : Fin 5, M*L j) * v := by
      gcongr with j
      exact hl j
    _ = (ENNReal.ofReal B*M*v) * ∑ j : Fin 5, L j := by
      rw [← Finset.mul_sum]
      ac_rfl

#print axioms original_actual_chart_cutoff_point_bound_by_original_global_jet_L2
run_cmd Lean.logInfo "AGY30:ACTUAL_LOCAL_CHART_POINT_BOUND_BY_SAME_ORIGINAL_GLOBAL_NATIVE_JET_L2_WITH_FINITE_GEOMETRIC_CUTOFF_CONSTANT_NOT_FULL_AXIS_OR_END_UNIFORM_CORE_BOUND_NOT_PASS"
end OriginalActualChartCutoffGlobalJetL2Bound


section OriginalCoreNativeJetL2Component

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_smooth_native_jet_readout_is_actual_weighted_jet
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) {p : ℕ}
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T) (j : ℕ),
      (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j q)) =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) T j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D p T hT j
  funext q
  have h := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1)
    T j q (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j q)
    (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT j q).symm
  simpa only [one_smul] using h.symm

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
theorem original_core_native_jet_L2_eq_actual_component_norm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (degree k : ℕ) (c : ASDDomains.OrbifoldCore E J atlas g μ A D degree k) (j : Fin (k+1)),
      eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor E J g A D c.val.val c.val.property.1 j.val q)) 2 μ =
        ENNReal.ofReal ‖ASDDomains.jetMap E J atlas g μ A D degree k c j‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D degree k c j
  rw [original_smooth_native_jet_readout_is_actual_weighted_jet E J g A D c.val.val c.val.property.1 j.val]
  change eLpNorm _ 2 μ = ENNReal.ofReal ‖(c.val.property.2 j).toLp _‖
  rw [Lp.norm_toLp, ENNReal.ofReal_toReal (c.val.property.2 j).eLpNorm_ne_top]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_core_native_jet_L2_le_actual_full_jet_norm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (degree k : ℕ) (c : ASDDomains.OrbifoldCore E J atlas g μ A D degree k) (j : Fin (k+1)),
      eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor E J g A D c.val.val c.val.property.1 j.val q)) 2 μ ≤
        ENNReal.ofReal ‖ASDDomains.jetMap E J atlas g μ A D degree k c‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D degree k c j
  rw [original_core_native_jet_L2_eq_actual_component_norm E J atlas g μ A D degree k c j]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (ASDDomains.jetMap E J atlas g μ A D degree k c) j)

#print axioms original_core_native_jet_L2_le_actual_full_jet_norm
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_CORE_NATIVE_CFC_JET_L2_IS_SAME_JET_PRODUCT_COMPONENT_AND_BOUNDED_BY_ITS_ORIGINAL_FULL_JET_NORM_NOT_GLOBAL_SUP_BOUND_NOT_PASS"
end OriginalCoreNativeJetL2Component


section OriginalCoreChartCutoffFullJetNorm

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1400000 in
theorem original_core_chart_cutoff_point_bound_by_actual_full_jet_norm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (degree k : ℕ), 4 ≤ k →
    ∀ (a : ASDGeometry.Complement G) {r : ℕ}
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ AdjointTensorChartReadout.chartDomain E J a →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ (c : ASDDomains.OrbifoldCore E J atlas g μ A D degree k) (x : Model 4), χ x = 1 →
          ‖AdjointTensorChartReadout.localReadout E J g a bF c.val.val x‖ₑ ≤
            C * ENNReal.ofReal ‖ASDDomains.jetMap E J atlas g μ A D degree k c‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ hμ A D degree k hk a r bF χ hχ hc hs
  obtain ⟨C,hC,hCb⟩ := original_actual_chart_cutoff_point_bound_by_original_global_jet_L2 E J g a μ hμ
    bF ASDDomains.coefficientBasis A D degree χ hχ hc hs
  refine ⟨C*5, ENNReal.mul_ne_top hC (by norm_num), ?_⟩
  intro c x hχx
  let idx : Fin 5 → Fin (k+1) := fun j => ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_succ hk)⟩
  have hm (j : Fin 5) : MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
        (AdjointHigherCovariantJets.smoothJetTensor E J g A D c.val.val c.val.property.1 j.val q)) 2 μ := by
    rw [original_smooth_native_jet_readout_is_actual_weighted_jet E J g A D c.val.val c.val.property.1 j.val]
    exact c.val.property.2 (idx j)
  calc
    ‖AdjointTensorChartReadout.localReadout E J g a bF c.val.val x‖ₑ ≤ C *
        ∑ j : Fin 5, eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
            (AdjointHigherCovariantJets.smoothJetTensor E J g A D c.val.val c.val.property.1 j.val q)) 2 μ :=
      hCb c.val.val c.val.property.1 hm x hχx
    _ ≤ C * ∑ _j : Fin 5, ENNReal.ofReal ‖ASDDomains.jetMap E J atlas g μ A D degree k c‖ := by
      gcongr with j
      exact original_core_native_jet_L2_le_actual_full_jet_norm E J atlas g μ A D degree k c (idx j)
    _ = (C*5) * ENNReal.ofReal ‖ASDDomains.jetMap E J atlas g μ A D degree k c‖ := by
      norm_num [Finset.sum_const, mul_assoc]

#print axioms original_core_chart_cutoff_point_bound_by_actual_full_jet_norm
run_cmd Lean.logInfo "AGY30:ORIGINAL_CORE_COMPACT_CHART_CUTOFF_POINT_BOUND_BY_SAME_ACTUAL_FULL_JET_NORM_ORDER_AT_LEAST4_WITH_UNIFORM_FINITE_GEOMETRY_CONSTANT_NOT_GLOBAL_AXIS_END_EMBEDDING_NOT_PASS"
end OriginalCoreChartCutoffFullJetNorm


end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
