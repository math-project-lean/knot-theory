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

section OriginalActualCoverAdjointCoefficientSmooth
open ASDSectors

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3000000 in
theorem original_actual_cover_adjoint_coefficient_of_smooth_native_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
      let U : TopologicalSpace.Opens (Model 4) := ⟨ASDAdjoint.OffAxisSource (G := G) ν C.chart,C.offAxis_open⟩
      ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
        (fun z : U => C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  let inc : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient disk) ∞ :=
    ⟨Subtype.val,contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)⟩
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) inc
  intro ν omega C T hT
  let U : TopologicalSpace.Opens (Model 4) := ⟨ASDAdjoint.OffAxisSource (G := G) ν C.chart,C.offAxis_open⟩
  change ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
    (fun z : U => C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)))
  intro z0
  let q0 := ASDAdjoint.coverPoint ν C.chart z0
  let ι := Fin (Module.finrank ℝ SU2Model)
  let b := Module.finBasis ℝ SU2Model
  have hex (i : ι) := original_global_smooth_rank_two_section_with_value E q0
    ((C.unitaryFrame z0).symm (b i))
  choose s hs hval using hex
  let L : ∀ q : ASDGeometry.Complement G, SU2Model →L[ℝ] E.Fiber q := fun q =>
    (b.constr ℝ (fun i => s i q)).toContinuousLinearMap
  have hLval (q : ASDGeometry.Complement G) (v : SU2Model) :
      L q v = ∑ i : ι, b.equivFun v i • s i q := b.constr_apply_fintype ℝ (fun i => s i q) v
  have hLs (v : SU2Model) : ASDConfiguration.SmoothSection E (fun q => L q v) := by
    have hsum : ASDConfiguration.SmoothSection E (fun q => ∑ i : ι, b.equivFun v i • s i q) :=
      ContMDiff.sum_section (fun i _ => contMDiff_const.smul_section (hs i))
    convert hsum using 1
    funext q
    congr 1
    exact hLval q v
  let R : ∀ z : U, E.Fiber (ASDAdjoint.coverPoint ν C.chart z) →L[ℝ] SU2Model := fun z =>
    (C.unitaryFrame z).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let Ri : ∀ z : U, SU2Model →L[ℝ] E.Fiber (ASDAdjoint.coverPoint ν C.chart z) := fun z =>
    (C.unitaryFrame z).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let A : U → SU2Model →L[ℝ] SU2Model := fun z =>
    (R z).comp (((ASDAdjoint.AdjointFiber.toEnd _ (T (ASDAdjoint.coverPoint ν C.chart z))).restrictScalars ℝ).comp (Ri z))
  let W : U → SU2Model →L[ℝ] SU2Model := fun z => (R z).comp (L (ASDAdjoint.coverPoint ν C.chart z))
  let Z : U → SU2Model →L[ℝ] SU2Model := fun z =>
    (R z).comp (((ASDAdjoint.AdjointFiber.toEnd _ (T (ASDAdjoint.coverPoint ν C.chart z))).restrictScalars ℝ).comp
      (L (ASDAdjoint.coverPoint ν C.chart z)))
  have hW : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,SU2Model →L[ℝ] SU2Model) ∞ W z0 := by
    apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
    intro v
    exact (C.frame_evaluation_smooth (fun q => L q v) (hLs v)).contMDiffAt
  have hZ : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,SU2Model →L[ℝ] SU2Model) ∞ Z z0 := by
    apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
    intro v
    have hTv := original_actual_smooth_adjoint_evaluation_on_original_section E J T (fun q => L q v) hT (hLs v)
    exact (C.frame_evaluation_smooth _ hTv).contMDiffAt
  have hL0 : (L q0).toLinearMap = (Ri z0).toLinearMap := by
    apply b.ext
    intro i
    change (b.constr ℝ (fun i => s i q0)) (b i) = (C.unitaryFrame z0).symm (b i)
    simpa only [Module.Basis.constr_basis] using hval i
  have hW0 : W z0 = ContinuousLinearMap.id ℝ SU2Model := by
    apply ContinuousLinearMap.ext
    intro v
    change (C.unitaryFrame z0) (L q0 v) = v
    have hLv : L q0 v = Ri z0 v := congrArg (fun f : SU2Model →ₗ[ℝ] E.Fiber q0 => f v) hL0
    rw [hLv]
    exact (C.unitaryFrame z0).apply_symm_apply v
  have hi0 : (W z0).IsInvertible := by
    rw [hW0]
    exact ⟨ContinuousLinearEquiv.refl ℝ SU2Model,rfl⟩
  have hInv := hi0.contDiffAt_map_inverse.comp_contMDiffAt hW
  have hNear : ∀ᶠ z in 𝓝 z0, (W z).IsInvertible :=
    hW.continuousAt.tendsto.eventually hi0.eventually_nhds
  have hA : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,SU2Model →L[ℝ] SU2Model) ∞ A z0 := by
    apply (hZ.clm_comp hInv).congr_of_eventuallyEq
    filter_upwards [hNear] with z hz
    apply ContinuousLinearMap.ext
    intro v
    have hv : W z ((W z).inverse v) = v := (hz.inverse_apply_eq.mp rfl).symm
    have hAW (w : SU2Model) : A z (W z w) = Z z w := by
      change (C.unitaryFrame z) (ASDAdjoint.AdjointFiber.toEnd _ (T _)
        ((C.unitaryFrame z).symm ((C.unitaryFrame z) (L _ w)))) = _
      rw [(C.unitaryFrame z).symm_apply_apply]
      rfl
    change A z v = Z z ((W z).inverse v)
    exact (congrArg (A z) hv.symm).trans (hAW ((W z).inverse v))
  apply (originalModelAdjointCoefficientRetraction.contDiff.contMDiff.contMDiffAt.comp z0 hA).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro z
  have hReal : ASDAdjoint.AdjointFiber.realEndInclusion SU2Model
      (C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z))) = A z := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun f : SU2Model →L[ℂ] SU2Model => f v)
      (C.frame_conjugation z (T (ASDAdjoint.coverPoint ν C.chart z)))
  change C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)) =
    originalModelAdjointCoefficientRetraction (A z)
  rw [← hReal]
  exact (original_model_adjoint_coefficient_retraction_full_value _).symm

#print axioms original_actual_cover_adjoint_coefficient_of_smooth_native_section
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_NATIVE_SMOOTH_ADJOINT_SECTION_HAS_SMOOTH_LITERAL_OFF_AXIS_COVER_COEFFICIENT_BY_TRUE_GLOBAL_RANK_TWO_TESTS_AND_LOCAL_INVERTIBLE_TEST_MATRIX_NO_ASSUMED_AXIS_EXTENSION_NOT_END_H4_NOT_PASS"
end OriginalActualCoverAdjointCoefficientSmooth


section OriginalActualOffAxisCoverBaseTangentSmooth

set_option maxHeartbeats 1200000 in
theorem original_actual_off_axis_cover_point_is_smooth
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := G) ν C,original_off_axis_source_isOpen G ν C⟩
    ContMDiff 𝓘(ℝ,Model 4) (𝓡 4) ∞ (fun z : U => ASDAdjoint.coverPoint ν C z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  dsimp only
  intro z
  have hn : ASDGeometry.normalProjection z.val ≠ 0 :=
    ((Set.ext_iff.mp (original_off_axis_source_eq ν C) z.val).mp z.property).2
  apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen _ z).mp
  exact (ASDGeometry.uniformizingMap_contMDiffAt G ν C z.property.1 hn).comp z
    (contMDiff_subtype_val (I := 𝓘(ℝ,Model 4)) (U :=
      (⟨ASDAdjoint.OffAxisSource (G := G) ν C,original_off_axis_source_isOpen G ν C⟩ :
        TopologicalSpace.Opens (Model 4)))).contMDiffAt

set_option maxHeartbeats 2400000 in
theorem original_actual_off_axis_cover_tangent_field_is_smooth
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    let U : TopologicalSpace.Opens (Model 4) :=
      ⟨ASDAdjoint.OffAxisSource (G := G) ν C,original_off_axis_source_isOpen G ν C⟩
    ∀ v : Model 4, ContMDiff 𝓘(ℝ,Model 4) (𝓡 4).tangent ∞
      (fun z : U => (⟨ASDAdjoint.coverPoint ν C z,ASDAdjoint.coverTangent ν C z v⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement G))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let U : TopologicalSpace.Opens (Model 4) :=
    ⟨ASDAdjoint.OffAxisSource (G := G) ν C,original_off_axis_source_isOpen G ν C⟩
  change ∀ v : Model 4, ContMDiff 𝓘(ℝ,Model 4) (𝓡 4).tangent ∞
    (fun z : U => (⟨ASDAdjoint.coverPoint ν C z,ASDAdjoint.coverTangent ν C z v⟩ :
      TangentBundle (𝓡 4) (ASDGeometry.Complement G)))
  intro v
  let Q : U → ASDGeometry.Complement G := fun z => ASDAdjoint.coverPoint ν C z
  let inc := (Subtype.val : U → Model 4)
  let Xv : ∀ x : Model 4, TangentSpace 𝓘(ℝ,Model 4) x := fun _ => v
  let X := VectorField.mpullback 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) inc Xv
  have hQ : ContMDiff 𝓘(ℝ,Model 4) (𝓡 4) ∞ Q := original_actual_off_axis_cover_point_is_smooth G ν C
  have hinc : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) ∞ inc := contMDiff_subtype_val
  have hi (z : U) : (mfderiv 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) inc z).IsInvertible :=
    original_open_inclusion_mfderiv_invertible U z
  have hXv : ContMDiff 𝓘(ℝ,Model 4) (𝓘(ℝ,Model 4)).tangent ∞
      (fun x => (⟨x,Xv x⟩ : TangentBundle 𝓘(ℝ,Model 4) (Model 4))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hX : ContMDiff 𝓘(ℝ,Model 4) (𝓘(ℝ,Model 4)).tangent ∞
      (fun z => (⟨z,X z⟩ : TangentBundle 𝓘(ℝ,Model 4) U)) := by
    intro z
    exact hXv.contMDiffAt.mpullback_vectorField_preimage (hinc z) (hi z) (by simp)
  have hs := (hQ.contMDiff_tangentMap (m := ∞) (by simp)).comp hX
  convert hs using 1
  funext z
  congr 1
  obtain ⟨e,W,hW,hz,hWOff,hWe,he⟩ := original_complement_cover_local_differential_data G hν C z
  have hef := (he z hz).2.1
  have hnear : Q =ᶠ[𝓝 z] e ∘ inc := by
    filter_upwards [hinc.continuous.continuousAt (hW.mem_nhds hz)] with y hy
    exact (he y hy).1.symm
  have hdf := hnear.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓡 4)
  rw [mfderiv_comp (f := inc) (g := (e : Model 4 → ASDGeometry.Complement G)) z
    (hef.mdifferentiableAt (by simp)) (hinc z |>.mdifferentiableAt (by simp))] at hdf
  have hv : mfderiv 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) inc z (X z) = v :=
    ((hi z).inverse_apply_eq.mp rfl).symm
  have hval := congrArg (fun L : Model 4 →L[ℝ] Model 4 => L (X z)) hdf
  change mfderiv 𝓘(ℝ,Model 4) (𝓡 4) Q z (X z) =
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e z.val
      (mfderiv 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) inc z (X z)) at hval
  rw [hv] at hval
  exact (hval.trans ((he z hz).2.2 v)).symm

#print axioms original_actual_off_axis_cover_point_is_smooth
#print axioms original_actual_off_axis_cover_tangent_field_is_smooth
run_cmd Lean.logInfo "AGY30:ACTUAL_OFF_AXIS_COVER_POINT_AND_LITERAL_COVER_TANGENT_FIELDS_ARE_SMOOTH_USING_SAME_OPEN_INCLUSION_AND_TANGENT_MAP_NO_SUBSTITUTE_DIFFERENTIAL_OR_AXIS_EXTENSION_NOT_PASS"
end OriginalActualOffAxisCoverBaseTangentSmooth


section OriginalCoverCMLConstantEvaluationSmoothness
attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
theorem original_cover_CML_field_smooth_of_constant_evaluations
    (p : ℕ) (U : TopologicalSpace.Opens (Model 4))
    (F : U → OriginalCoverTensorSpace p)
    (hF : ∀ v : Fin p → Model 4, ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
      (fun z => F z v)) :
    ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,OriginalCoverTensorSpace p) ∞ F := by
  induction p with
  | zero =>
    let c := continuousMultilinearCurryFin0 ℝ (Model 4) ASDAdjoint.AdjointModel
    have h := c.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff.comp (hF Fin.elim0)
    convert h using 1
    funext z
    apply ContinuousMultilinearMap.ext
    intro v
    change F z v = F z Fin.elim0
    congr 1
    exact Subsingleton.elim _ _
  | succ p ih =>
    let c := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel
    have hcur : ContMDiff 𝓘(ℝ,Model 4)
        𝓘(ℝ,Model 4 →L[ℝ] OriginalCoverTensorSpace p) ∞ (fun z => c (F z)) := by
      intro z
      apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
      intro v0
      apply (ih (fun z => c (F z) v0) (fun v => ?_)).contMDiffAt
      change ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
        (fun z => F z (Fin.cons v0 v))
      exact hF (Fin.cons v0 v)
    have h := c.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff.comp hcur
    convert h using 1
    funext z
    exact (c.symm_apply_apply (F z)).symm

#print axioms original_cover_CML_field_smooth_of_constant_evaluations
end OriginalCoverCMLConstantEvaluationSmoothness


section OriginalActualOffAxisCoverTensorValue
open ASDSectors
attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
def originalActualOffAxisCoverTensor
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (p : ℕ), ASDAdjoint.CovariantTensor E p → Model 4 → OriginalCoverTensorSpace p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C p T z
  classical
  exact if hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart then
    (C.fiberIsometry ⟨z,hz⟩).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      ((T (ASDAdjoint.coverPoint ν C.chart ⟨z,hz⟩)).compContinuousLinearMap
        (fun _ => ASDAdjoint.coverTangent ν C.chart ⟨z,hz⟩)) else 0

set_option synthInstance.maxHeartbeats 100000 in
theorem original_actual_off_axis_cover_tensor_full_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
      (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Model 4),
      originalActualOffAxisCoverTensor E J C p T z.val v =
        C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C p T z v
  simp only [originalActualOffAxisCoverTensor,dif_pos z.property]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
theorem original_actual_cover_tensor_evaluated_on_global_native_fields_is_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      {p : ℕ} (T : ASDAdjoint.CovariantTensor E p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      (∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y i q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)))) →
      let U : TopologicalSpace.Opens (Model 4) := ⟨ASDAdjoint.OffAxisSource (G := G) ν C.chart,C.offAxis_open⟩
      ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
        (fun z : U => C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => Y i (ASDAdjoint.coverPoint ν C.chart z)))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C p T hT Y hY
  exact original_actual_cover_adjoint_coefficient_of_smooth_native_section E J C
    (fun q => T q (fun i => Y i q)) (original_smooth_tensor_evaluated_on_global_fields E J T hT Y hY)

#print axioms original_actual_off_axis_cover_tensor_full_value
#print axioms original_actual_cover_tensor_evaluated_on_global_native_fields_is_smooth
run_cmd Lean.logInfo "AGY30:ACTUAL_LITERAL_ALL_RANK_OFF_AXIS_COVER_TENSOR_USES_SAME_NATIVE_TENSOR_COVER_TANGENT_AND_ADJOINT_ISOMETRY_WITH_EXACT_VALUES_AND_GENUINE_SMOOTH_NATIVE_GLOBAL_FIELD_EVALUATIONS_NOT_YET_FULL_LIFT_SMOOTHNESS_NOT_PASS"
end OriginalActualOffAxisCoverTensorValue


section OriginalActualOffAxisCoverTensorSmooth
attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3600000 in
theorem original_actual_off_axis_cover_tensor_is_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ}, ν ≠ 0 → ∀ (C : ASDAdjoint.OrbifoldChart E ν omega)
      (p : ℕ) (T : ASDAdjoint.CovariantTensor E p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ContDiffOn ℝ ∞ (originalActualOffAxisCoverTensor E J C p T)
        (ASDAdjoint.OffAxisSource (G := G) ν C.chart) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega hν C p T hT
  let U : TopologicalSpace.Opens (Model 4) := ⟨ASDAdjoint.OffAxisSource (G := G) ν C.chart,C.offAxis_open⟩
  have hsub : ContMDiff 𝓘(ℝ,Model 4) 𝓘(ℝ,OriginalCoverTensorSpace p) ∞
      (fun z : U => originalActualOffAxisCoverTensor E J C p T z.val) := by
    apply original_cover_CML_field_smooth_of_constant_evaluations p U
    intro v z0
    classical
    let Q : U → ASDGeometry.Complement G := fun z => ASDAdjoint.coverPoint ν C.chart z
    have hQ : ContMDiff 𝓘(ℝ,Model 4) (𝓡 4) ∞ Q := original_actual_off_axis_cover_point_is_smooth G ν C.chart
    let q0 := Q z0
    let t := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := ASDGeometry.Complement G)) q0
    have hq0 : q0 ∈ t.baseSet := mem_baseSet_trivializationAt _ _ q0
    let ι := Fin (Module.finrank ℝ (Model 4))
    let b := Module.finBasis ℝ (Model 4)
    let Y : ι → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
      fun i q => t.symmL ℝ q (b i)
    have hY (i : ι) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y i q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) t.baseSet := by
      apply t.contMDiffOn_section_baseSet_iff.mpr
      apply contMDiffOn_const.congr
      intro q hq
      change (t ⟨q,t.symmL ℝ q (b i)⟩).2 = b i
      rw [t.symmL_apply hq]
      exact congrArg Prod.snd (t.apply_mk_symm hq (b i))
    let σ : (Fin p → ι) → ASDAdjoint.Section E := fun β q => T q (fun j => Y (β j) q)
    have hσ (β : Fin p → ι) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun q => (⟨q,σ β q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) t.baseSet :=
      AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT t.baseSet t.open_baseSet
        (fun j => Y (β j)) (fun j => hY (β j))
    have hex (β : Fin p → ι) := original_local_smooth_section_has_global_germ
      (F := ASDAdjoint.AdjointModel) (V := ASDAdjoint.Fiber E)
      t.baseSet t.open_baseSet q0 hq0 (σ β) (hσ β)
    choose S hS hSgerm using hex
    let c (j : Fin p) (z : U) : Model 4 :=
      (t ⟨Q z,ASDAdjoint.coverTangent ν C.chart z (v j)⟩).2
    have hc (j : Fin p) : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) ∞ (c j) z0 := by
      have htan := original_actual_off_axis_cover_tangent_field_is_smooth G hν C.chart (v j)
      have hsrc : (⟨Q z0,ASDAdjoint.coverTangent ν C.chart z0 (v j)⟩ :
          TangentBundle (𝓡 4) (ASDGeometry.Complement G)) ∈ t.source := by
        rw [t.mem_source]
        exact hq0
      exact ((t.contMDiffAt_iff (f := fun z : U =>
        (⟨Q z,ASDAdjoint.coverTangent ν C.chart z (v j)⟩ :
          TangentBundle (𝓡 4) (ASDGeometry.Complement G))) hsrc).mp (htan z0)).2
    let a (β : Fin p → ι) (z : U) : ℝ := ∏ j : Fin p, b.repr (c j z) (β j)
    have ha (β : Fin p → ι) : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ) ∞ (a β) z0 := by
      apply ContMDiffAt.prod
      intro j _
      exact (b.coord (β j)).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp z0 (hc j)
    have hScoef (β : Fin p → ι) : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
        (fun z : U => C.fiberIsometry z (S β (Q z))) z0 :=
      (original_actual_cover_adjoint_coefficient_of_smooth_native_section E J C (S β) (hS β)) z0
    have hsum : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,ASDAdjoint.AdjointModel) ∞
        (fun z : U => ∑ β : Fin p → ι, a β z • C.fiberIsometry z (S β (Q z))) z0 := by
      apply ContMDiffAt.sum
      intro β _
      exact (ha β).smul (hScoef β)
    apply hsum.congr_of_eventuallyEq
    have hSnear : ∀ᶠ q in 𝓝 q0, ∀ β : Fin p → ι, S β q = σ β q :=
      Filter.eventually_all.mpr hSgerm
    filter_upwards [hQ.continuous.continuousAt (t.open_baseSet.mem_nhds hq0),
      hQ.continuous.continuousAt.tendsto.eventually hSnear] with z hz hSz
    have hrec (j : Fin p) : ASDAdjoint.coverTangent ν C.chart z (v j) =
        ∑ i : ι, b.repr (c j z) i • Y i (Q z) := by
      have hcoeff : t.continuousLinearMapAt ℝ (Q z) (ASDAdjoint.coverTangent ν C.chart z (v j)) = c j z :=
        Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) t hz _
      calc
        _ = t.symmL ℝ (Q z) (c j z) := by
          rw [← hcoeff,t.symmL_continuousLinearMapAt hz]
        _ = t.symmL ℝ (Q z) (∑ i : ι, b.repr (c j z) i • b i) :=
          congrArg (t.symmL ℝ (Q z)) (b.sum_repr (c j z)).symm
        _ = _ := by simp only [map_sum,map_smul]; rfl
    change originalActualOffAxisCoverTensor E J C p T z.val v = _
    rw [original_actual_off_axis_cover_tensor_full_value]
    have hargs : (fun j => ASDAdjoint.coverTangent ν C.chart z (v j)) =
        fun j => ∑ i : ι, b.repr (c j z) i • Y i (Q z) := funext hrec
    rw [hargs]
    change C.fiberIsometry z ((T (Q z)).toMultilinearMap
      (fun j => ∑ i : ι, b.repr (c j z) i • Y i (Q z))) = _
    rw [MultilinearMap.map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro β _
    rw [(T (Q z)).toMultilinearMap.map_smul_univ,map_smul,hSz β]
    rfl
  intro z hz
  have hAt := (contMDiffAt_subtype_iff (x := (⟨z,hz⟩ : U))).mp (hsub ⟨z,hz⟩)
  exact hAt.contDiffAt.contDiffWithinAt

#print axioms original_actual_off_axis_cover_tensor_is_smooth
run_cmd Lean.logInfo "AGY30:EVERY_ORIGINAL_NATIVE_SMOOTH_TENSOR_HAS_ITS_LITERAL_ALL_RANK_OFF_AXIS_COVER_LIFT_SMOOTH_FROM_ACTUAL_NATIVE_CHART_EXPANSION_GLOBAL_SECTION_GERMS_AND_ACTUAL_COVER_TANGENT_NO_ASSUMED_AXIS_SMOOTH_EXTENSION_NOT_GLOBAL_END_H4_NOT_PASS"
end OriginalActualOffAxisCoverTensorSmooth


section SameOriginalRawRegionalCoverScalarL2
attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2400000 in
theorem same_original_raw_cover_tensor_L2_by_regional_native_CFC_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ (c M : ℝ), 0 < c ∧ 0 < M ∧
      ∀ (Ω : Set (ASDGeometry.Complement S.completion)), MeasurableSet Ω →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart),
        z.val ∈ Q → ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∈ Ω) →
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle p),
        AEStronglyMeasurable (fun x => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric x
            ASDDomains.coefficientBasis (T x)‖) (S.measure.restrict Ω) →
      ∀ (F : Model 4 → OriginalCoverTensorSpace p),
        (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
          (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
            (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
        ENNReal.ofReal c * (∫⁻ z in Q, ENNReal.ofReal (‖F z‖ ^ 2)) ≤
          ENNReal.ofReal (M ^ 2) * (eLpNorm (fun x => ‖CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric x
              ASDDomains.coefficientBasis (T x)‖) 2 (S.measure.restrict Ω)) ^ 2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q p Q hQ hQU
  obtain ⟨gc,hgc⟩ := same_original_raw_atlas_has_smooth_cover_metric S hS s
  obtain ⟨M,hM,hMb⟩ := original_cover_tensor_norm_le_original_CFC_on_compact S.bundle S.adjoint
    (S.atlas.charts s) S.metricData.metric gc (fun z u v => (hgc z u v).symm) p
    (Module.finrank ℝ ASDAdjoint.AdjointModel) ASDDomains.coefficientBasis Q hQ
  have hQD : Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.metricData.normalCharts s) := by
    simpa only [hS.atlasReduction.1 s] using hQU
  have hdom := original_cover_compact_dominated_integral_le_same_native_measure S.completion ν hS.metric.1
    S.metricData hS.metric.2.1 S.measure hS.volume s q Q hQ hQD
  rw [← hS.atlasReduction.1 s] at hdom
  obtain ⟨c,hc,hcb⟩ := hdom
  refine ⟨c,M,hc,hM,?_⟩
  intro Ω hΩ hFoot T hT F hF
  classical
  let R := fun x => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric x
      ASDDomains.coefficientBasis (T x)‖
  let RΩ := Ω.indicator R
  have hRΩ : AEStronglyMeasurable RΩ S.measure := (aestronglyMeasurable_indicator_iff hΩ).mpr hT
  have hNative : AEMeasurable (fun x => ENNReal.ofReal (M ^ 2 * (RΩ x) ^ 2)) S.measure :=
    (hRΩ.aemeasurable.pow_const 2).const_mul (M ^ 2) |>.ennreal_ofReal
  have hbound := hcb (fun x => ENNReal.ofReal (M ^ 2 * (RΩ x) ^ 2)) hNative
    (fun z => ENNReal.ofReal (‖F z‖ ^ 2)) (by
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      have hb := hMb T F hF z hz
      have hs := pow_le_pow_left₀ (norm_nonneg (F z.val)) hb 2
      simpa only [RΩ,Set.indicator_of_mem (hFoot z hz),mul_pow] using hs)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (M ^ 2 * (RΩ x) ^ 2) ∂S.measure := hbound
    _ = ENNReal.ofReal (M ^ 2) * (∫⁻ x, ENNReal.ofReal ((RΩ x) ^ 2) ∂S.measure) := by
      simp_rw [ENNReal.ofReal_mul (sq_nonneg M)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (M ^ 2) * (eLpNorm RΩ 2 S.measure) ^ 2 := by
      congr 1
      simpa only [Real.norm_eq_abs,sq_abs] using
        original_lintegral_ofReal_norm_sq_eq_eLpNorm_sq S.measure RΩ hRΩ
    _ = _ := by
      rw [show RΩ = Ω.indicator R from rfl,eLpNorm_indicator_eq_eLpNorm_restrict hΩ]

#print axioms same_original_raw_cover_tensor_L2_by_regional_native_CFC_norm
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_COVER_L2_IS_CONTROLLED_BY_SCALAR_NATIVE_CFC_NORM_L2_ON_ACTUAL_PHYSICAL_REGION_CONTAINING_FIXED_COVER_FOOTPRINT_GEOMETRY_CONSTANTS_BEFORE_REGION_AND_TENSOR_NO_UNSUPPLIED_VECTOR_VALUED_MEASURABILITY_NOT_GLOBAL_END_H4_NOT_PASS"
end SameOriginalRawRegionalCoverScalarL2


section SameOriginalRawRegionalTimeScalarL2

set_option maxHeartbeats 1200000 in
theorem same_original_raw_time_isometry_supplies_regional_scalar_norm_L2
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (ASDGeometry.Complement S.completion)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q u v = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v)) →
    ∀ (Ω : Set (ASDGeometry.Complement S.completion)), MeasurableSet Ω → Ω ⊆ f.source →
    ∀ {V : Type v} [NormedAddCommGroup V]
      (F1 : ASDGeometry.Complement S.completion → V), MemLp F1 2 S.measure →
    ∀ (r0 : ASDGeometry.Complement S.completion → ℝ),
      (∀ q ∈ Ω, r0 q = ‖F1 (f q)‖) →
      MemLp r0 2 (S.measure.restrict Ω) ∧
      eLpNorm r0 2 (S.measure.restrict Ω) ≤ eLpNorm F1 2 S.measure := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro f hf hmetric Ω hΩ hΩsub V _ F1 hF1 r0 hread
  have heq : r0 =ᵐ[S.measure.restrict Ω] (fun q => ‖F1 (f q)‖) := by
    filter_upwards [ae_restrict_mem hΩ] with q hq
    exact hread q hq
  have hcomp := same_original_raw_native_time_isometry_eLpNorm_comp_le_global
    S hS f hf hmetric (fun q => ‖F1 q‖) hF1.aestronglyMeasurable.norm
  have hb : eLpNorm r0 2 (S.measure.restrict Ω) ≤ eLpNorm F1 2 S.measure := by
    calc
      _ = eLpNorm (fun q => ‖F1 (f q)‖) 2 (S.measure.restrict Ω) := eLpNorm_congr_ae heq
      _ ≤ eLpNorm (fun q => ‖F1 (f q)‖) 2 (S.measure.restrict f.source) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono_set S.measure hΩsub)
      _ ≤ eLpNorm (fun q => ‖F1 q‖) 2 S.measure := hcomp
      _ = eLpNorm F1 2 S.measure := eLpNorm_norm F1 hF1.aestronglyMeasurable
  exact ⟨memLp_iff.mpr (lt_of_le_of_lt hb hF1.eLpNorm_lt_top),hb⟩

#print axioms same_original_raw_time_isometry_supplies_regional_scalar_norm_L2
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_NATIVE_TIME_ISOMETRY_AND_ACTUAL_MEMLP_SOURCE_SUPPLY_REGION_RESTRICTED_SCALAR_NORM_MEMLP_AND_L2_BOUND_BY_LITERAL_NORM_VALUES_NO_UNSUPPLIED_TRANSPORTED_VECTOR_MEASURABILITY_NOT_GLOBAL_END_H4_NOT_PASS"
end SameOriginalRawRegionalTimeScalarL2


section SameOriginalRawRegionalCoverLpNorm
attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
theorem same_original_raw_off_axis_cover_tensor_eLpNorm_by_regional_native_CFC_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (ASDGeometry.Complement S.completion)), MeasurableSet Ω →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart),
        z.val ∈ Q → ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∈ Ω) →
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle p),
        AEStronglyMeasurable (fun x => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric x
            ASDDomains.coefficientBasis (T x)‖) (S.measure.restrict Ω) →
      ∀ (F : Model 4 → OriginalCoverTensorSpace p),
        ContDiffOn ℝ ∞ F (ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart) →
        (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
          (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
            (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
        eLpNorm F 2 (volume.restrict Q) ≤ ENNReal.ofReal C *
          eLpNorm (fun x => ‖CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric x
              ASDDomains.coefficientBasis (T x)‖) 2 (S.measure.restrict Ω) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q p Q hQ hQU
  obtain ⟨c,M,hc,hM,hbound⟩ := same_original_raw_cover_tensor_L2_by_regional_native_CFC_norm S hS s q p Q hQ hQU
  refine ⟨M / Real.sqrt c,div_pos hM (Real.sqrt_pos.2 hc),?_⟩
  intro Ω hΩ hFoot T hT F hFs hF
  have hm : AEStronglyMeasurable F (volume.restrict Q) := by
    apply original_model_four_off_axis_continuousOn_aestronglyMeasurable_on_compact
      (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)
      (S.atlas.charts s).uniformizing_open _ Q hQ hQU
    rw [← original_cover_off_axis_is_intersection]
    exact hFs.continuousOn
  exact original_positive_weighted_L2_square_finite_constant (volume.restrict Q) F hm c M hc hM.le
    (eLpNorm (fun x => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric x ASDDomains.coefficientBasis (T x)‖)
        2 (S.measure.restrict Ω)) (hbound Ω hΩ hFoot T hT F hF)

#print axioms same_original_raw_off_axis_cover_tensor_eLpNorm_by_regional_native_CFC_norm
end SameOriginalRawRegionalCoverLpNorm


section SameOriginalRawRegionalCoverCutoffNativeL2
attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 3600000 in
theorem same_original_raw_off_axis_cover_cutoff_point_bound_by_regional_native_jet_norm_L2
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (Ω : Set (ASDGeometry.Complement S.completion)), MeasurableSet Ω →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart),
        z.val ∈ tsupport χ → ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∈ Ω) →
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ j : Fin 5, AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖) (S.measure.restrict Ω)) →
    ∀ (F : Model 4 → OriginalCoverTensorSpace p),
      ContDiffOn ℝ ∞ F (ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart) →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
        (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
          (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
            (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
    ∀ x : Model 4, x ∈ originalModelFourOffAxis → χ x = 1 →
      ‖F x‖ₑ ≤ C * ∑ j : Fin 5, eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖) 2 (S.measure.restrict Ω) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q p χ hχ hc hs
  let U := ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart
  have hU : IsOpen U := (S.atlas.charts s).uniformizing_open
  obtain ⟨B,gc,hB,hmetric,hfamily⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families_off_axis S hS s
  let Γ := originalCoverChristoffelLinear gc
  have hΓ : ContDiffOn ℝ ∞ Γ U := (original_cover_christoffel_linear_smooth gc).contDiffOn
  obtain ⟨L0,hL0,hLb0⟩ := original_cover_compact_uniform_mixed_derivative_estimate_off_axis p U hU B Γ hB.1 hΓ
    originalModelFourCoordinateDirections χ hχ.contDiffOn 4 (tsupport χ) hc hs
  obtain ⟨L1,hL1,hLb1⟩ := original_cover_compact_uniform_mixed_derivative_estimate_off_axis p U hU B Γ hB.1 hΓ
    originalModelFourReverseNormalCoordinateDirections χ hχ.contDiffOn 4 (tsupport χ) hc hs
  have hex (j : Fin 5) := same_original_raw_off_axis_cover_tensor_eLpNorm_by_regional_native_CFC_norm
    S hS s q (CovariantSobolev.tensorRank p j.val) (tsupport χ) hc hs
  choose M hM hMb using hex
  let Mt := ∑ j : Fin 5, ENNReal.ofReal (M j)
  let v := (volume (tsupport χ)) ^ (1/2 : ℝ)
  have hMt : Mt ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun j _ => ENNReal.ofReal_ne_top)
  have hv : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc.measure_lt_top.ne
  refine ⟨(ENNReal.ofReal L0 + ENNReal.ofReal L1)*Mt*v,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hMt) hv,?_⟩
  intro Ω hΩ hFoot T hT hNative F hFs hF x hx hχx
  let V := OriginalCoverJetSpace p
  let f := originalCoverCovariantTensorJetFamily p F B Γ
  obtain ⟨hfs,hfr⟩ := hfamily p T hT F hFs hF
  have hFs' : ContDiffOn ℝ ∞ F (U ∩ originalModelFourOffAxis) := by
    rw [← original_cover_off_axis_is_intersection]
    exact hFs
  let G := fun y => χ y • F y
  let H0 := originalFixedDirectionalIterate V (Model 4) originalModelFourCoordinateDirections G 4
  let H1 := originalFixedDirectionalIterate V (Model 4) originalModelFourReverseNormalCoordinateDirections G 4
  have hGs : ContDiffOn ℝ ∞ G originalModelFourOffAxis :=
    original_model_four_supported_scalar_product_smooth_off_axis U hU χ hχ hs F hFs'
  have hH0 : AEStronglyMeasurable H0 (volume.restrict (tsupport χ)) :=
    (original_model_four_off_axis_continuous_aestronglyMeasurable V
      (original_fixed_directional_iterate_smooth_on_open V (Model 4) originalModelFourCoordinateDirections
        originalModelFourOffAxis original_model_four_off_axis_isOpen G hGs 4).continuousOn).restrict
  have hH1 : AEStronglyMeasurable H1 (volume.restrict (tsupport χ)) :=
    (original_model_four_off_axis_continuous_aestronglyMeasurable V
      (original_fixed_directional_iterate_smooth_on_open V (Model 4) originalModelFourReverseNormalCoordinateDirections
        originalModelFourOffAxis original_model_four_off_axis_isOpen G hGs 4).continuousOn).restrict
  have hfm (j : Fin 5) : AEStronglyMeasurable (f j.val) (volume.restrict (tsupport χ)) := by
    apply original_model_four_off_axis_continuousOn_aestronglyMeasurable_on_compact U hU _ (tsupport χ) hc hs
    rw [← original_cover_off_axis_is_intersection]
    exact (hfs j.val).continuousOn
  have hb0 : ∀ᵐ z ∂volume.restrict (tsupport χ), ‖H0 z‖ ≤ L0 * ∑ j : Fin 5, ‖f j.val z‖ := by
    filter_upwards [ae_restrict_mem hc.measurableSet,
      ae_restrict_of_ae original_model_four_off_axis_ae] with z hz hza
    exact hLb0 F hFs' z ⟨hz,hza⟩
  have hb1 : ∀ᵐ z ∂volume.restrict (tsupport χ), ‖H1 z‖ ≤ L1 * ∑ j : Fin 5, ‖f j.val z‖ := by
    filter_upwards [ae_restrict_mem hc.measurableSet,
      ae_restrict_of_ae original_model_four_off_axis_ae] with z hz hza
    exact hLb1 F hFs' z ⟨hz,hza⟩
  have hL20 := original_graded_pointwise_bound_supplies_L2_estimate
    (volume.restrict (tsupport χ)) V 4 f hfm H0 hH0 L0 hb0
  have hL21 := original_graded_pointwise_bound_supplies_L2_estimate
    (volume.restrict (tsupport χ)) V 4 f hfm H1 hH1 L1 hb1
  let N := fun j : Fin 5 => eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T hT j.val q)‖) 2 (S.measure.restrict Ω)
  have hjL2 (j : Fin 5) : eLpNorm (f j.val) 2 (volume.restrict (tsupport χ)) ≤ Mt * N j := by
    have h := hMb j Ω hΩ hFoot (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT j.val) (hNative j) (f j.val) (hfs j.val) (hfr j.val)
    have hMj : ENNReal.ofReal (M j) ≤ Mt :=
      Finset.single_le_sum (fun i _ => (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (M i) from zero_le))
        (Finset.mem_univ j)
    exact h.trans (by gcongr)
  have hsum : (∑ j : Fin 5, eLpNorm (f j.val) 2 (volume.restrict (tsupport χ))) ≤ Mt * ∑ j : Fin 5, N j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hjL2 j)
  have hpoint := original_off_axis_model_four_two_mixed_L2_point_bound V G hGs hc.smul_right
    (tsupport χ) hc (tsupport_smul_subset_left χ F) x hx
  have hGx : G x = F x := by simp only [G,hχx,one_smul]
  rw [hGx] at hpoint
  calc
    _ ≤ (eLpNorm H0 2 (volume.restrict (tsupport χ)) +
        eLpNorm H1 2 (volume.restrict (tsupport χ))) * v := hpoint
    _ ≤ (ENNReal.ofReal L0 * (Mt * ∑ j : Fin 5, N j) +
        ENNReal.ofReal L1 * (Mt * ∑ j : Fin 5, N j)) * v := by
      gcongr
      · exact hL20.trans (by gcongr)
      · exact hL21.trans (by gcongr)
    _ = _ := by
      rw [← add_mul]
      dsimp only [N]
      ac_rfl


#print axioms same_original_raw_off_axis_cover_cutoff_point_bound_by_regional_native_jet_norm_L2
run_cmd Lean.logInfo "AGY30:FIXED_ORIGINAL_COVER_CUTOFF_POINT_BOUND_USES_ONLY_SCALAR_NATIVE_JET_NORM_L2_ON_A_PHYSICAL_PLATEAU_CONTAINING_ITS_ACTUAL_FOOTPRINT_CONSTANT_BEFORE_REGION_AND_TENSOR_NOT_GLOBAL_END_H4_NOT_PASS"
end SameOriginalRawRegionalCoverCutoffNativeL2


section SameOriginalRawActualNativeRegionalPoint
attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2400000 in
theorem same_original_raw_actual_native_cover_cutoff_point_bound_by_regional_jet_norms
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (Ω : Set (ASDGeometry.Complement S.completion)), MeasurableSet Ω →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart),
        z.val ∈ tsupport χ → ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∈ Ω) →
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
        (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ j : Fin 5, AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖) (S.measure.restrict Ω)) →
      ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart), χ z.val = 1 →
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
          ASDDomains.coefficientBasis (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))‖ₑ ≤
      C * ∑ j : Fin 5, eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel S.metricData.metric q
          ASDDomains.coefficientBasis (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
            S.metricData.metric S.reference.val.val S.nativeAdjoint T hT j.val q)‖)
              2 (S.measure.restrict Ω) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q p χ hχ hc hs
  obtain ⟨C,hC,hCb⟩ := same_original_raw_off_axis_cover_cutoff_point_bound_by_regional_native_jet_norm_L2
    S hS s q p χ hχ hc hs
  obtain ⟨M,hM,hMb⟩ := same_original_raw_native_CFC_norm_le_cover_norm_on_compact S hS s p (tsupport χ) hc
  refine ⟨ENNReal.ofReal M*C,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,?_⟩
  intro Ω hΩ hFoot T hT hNative z hχz
  let F := originalActualOffAxisCoverTensor S.bundle S.adjoint (S.atlas.charts s) p T
  have hF := original_actual_off_axis_cover_tensor_full_value S.bundle S.adjoint (S.atlas.charts s) p T
  have hFs := original_actual_off_axis_cover_tensor_is_smooth S.bundle S.adjoint
    (ne_of_gt hS.metric.1) (S.atlas.charts s) p T hT
  have hts : z.val ∈ tsupport χ := subset_closure (by
    change χ z.val ≠ 0
    rw [hχz]
    exact one_ne_zero)
  have hO : z.val ∈ originalModelFourOffAxis :=
    ((Set.ext_iff.mp (original_cover_off_axis_is_intersection ν (S.atlas.charts s).chart) z.val).mp z.property).2
  have hpoint := hCb Ω hΩ hFoot T hT hNative F hFs hF z.val hO hχz
  have hphys := hMb T F hF z hts
  have hphys' : ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
        ASDDomains.coefficientBasis (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))‖ₑ ≤
      ENNReal.ofReal M * ‖F z.val‖ₑ := by
    simpa only [← ofReal_norm,ENNReal.ofReal_mul hM.le] using ENNReal.ofReal_le_ofReal hphys
  calc
    _ ≤ ENNReal.ofReal M * ‖F z.val‖ₑ := hphys'
    _ ≤ ENNReal.ofReal M * (C * _) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

#print axioms same_original_raw_actual_native_cover_cutoff_point_bound_by_regional_jet_norms
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_NATIVE_CFC_TENSOR_POINT_IS_BOUNDED_BY_REGIONAL_SCALAR_NATIVE_CFC_JET_NORM_L2_USING_CONSTRUCTED_LITERAL_SMOOTH_OFF_AXIS_LIFT_NO_ARBITRARY_LIFT_INPUT_CONSTANT_BEFORE_REGION_AND_TENSOR_NOT_GLOBAL_END_H4_NOT_PASS"
end SameOriginalRawActualNativeRegionalPoint


section OriginalActualAmbientCompactPlateau

set_option maxHeartbeats 1200000 in
theorem original_actual_ambient_compact_has_smooth_plateau
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (A V : Set (Completion.Ambient disk)), IsCompact A → IsCompact V →
      A ⊆ interior V →
    ∃ φ : Completion.Ambient disk → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ φ ∧
      tsupport φ ⊆ V ∧ (∀ x ∈ A, ∀ᶠ y in 𝓝 x, φ y = 1) ∧
      ∀ x, φ x ∈ Icc 0 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace (Completion.Ambient disk) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient disk)
  intro A V hA hV hAV
  obtain ⟨φ,hOne,hZero,hRange⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓡 4) (n := (⊤ : ℕ∞)) hA.isClosed hAV
  refine ⟨φ,φ.contMDiff,?_,?_,hRange⟩
  · apply closure_minimal _ hV.isClosed
    intro x hx
    by_contra hn
    exact hx (hZero x hn)
  · intro x hx
    exact hOne.filter_mono (nhds_le_nhdsSet hx)

#print axioms original_actual_ambient_compact_has_smooth_plateau
end OriginalActualAmbientCompactPlateau


section SameOriginalRawRegionalOriginalCoreBound

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 3000000 in
theorem same_original_raw_actual_native_cutoff_point_bound_by_time_source_core_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (f : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (ASDGeometry.Complement S.completion)),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q u v = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v)) →
    ∀ (Ω : Set (ASDGeometry.Complement S.completion)), MeasurableSet Ω → Ω ⊆ f.source →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart),
        z.val ∈ tsupport χ → ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∈ Ω) →
    ∀ (k : ℕ), 4 ≤ k →
    ∀ (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k)
      (T0 : ASDAdjoint.CovariantTensor S.bundle p)
      (hT0 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T0),
      (∀ (j : Fin 5) (q : ASDGeometry.Complement S.completion), q ∈ Ω →
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint T0 hT0 j.val q)‖ =
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
          S.metricData.metric (f q) ASDDomains.coefficientBasis
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j.val (f q))‖) →
      ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart), χ z.val = 1 →
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
        S.metricData.metric (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) ASDDomains.coefficientBasis
          (T0 (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))‖ₑ ≤
        C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k a‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q p χ hχ hc hs
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_native_cover_cutoff_point_bound_by_regional_jet_norms
    S hS s q p χ hχ hc hs
  refine ⟨C*5,ENNReal.mul_ne_top hC (by norm_num),?_⟩
  intro f hf hmetric Ω hΩ hΩsub hFoot k hk a T0 hT0 hNorm z hχz
  let idx : Fin 5 → Fin (k+1) := fun j => ⟨j.val,lt_of_lt_of_le j.isLt (Nat.succ_le_succ hk)⟩
  let F1 := fun (j : Fin 5) q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j.val q)
  let r0 := fun (j : Fin 5) q => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T0 hT0 j.val q)‖
  have hF1 (j : Fin 5) : MemLp (F1 j) 2 S.measure := by
    rw [show F1 j = CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val j.val from
        original_smooth_native_jet_readout_is_actual_weighted_jet S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j.val]
    exact a.val.property.2 (idx j)
  have hReg (j : Fin 5) := same_original_raw_time_isometry_supplies_regional_scalar_norm_L2
    S hS f hf hmetric Ω hΩ hΩsub (F1 j) (hF1 j) (r0 j) (hNorm j)
  have hNative (j : Fin 5) : AEStronglyMeasurable (r0 j) (S.measure.restrict Ω) :=
    (hReg j).1.aestronglyMeasurable
  have hL2 (j : Fin 5) : eLpNorm (r0 j) 2 (S.measure.restrict Ω) ≤
      ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k a‖ :=
    (hReg j).2.trans (original_core_native_jet_L2_le_actual_full_jet_norm S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k a (idx j))
  have hpoint := hCb Ω hΩ hFoot T0 hT0 hNative z hχz
  calc
    _ ≤ C * ∑ j : Fin 5, eLpNorm (r0 j) 2 (S.measure.restrict Ω) := hpoint
    _ ≤ C * ∑ _j : Fin 5, ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k a‖ := by
      gcongr with j
      exact hL2 j
    _ = _ := by norm_num [Finset.sum_const,mul_assoc]

#print axioms same_original_raw_actual_native_cutoff_point_bound_by_time_source_core_norm
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_COVER_CUTOFF_POINT_BOUND_BY_SAME_ORIGINAL_SOURCE_CORE_FULL_JET_NORM_FROM_ACTUAL_TIME_ISOMETRY_AND_REGIONAL_NATIVE_JET_NORM_VALUES_CONSTANT_BEFORE_TRANSLATION_CORE_AND_REGION_NOT_FIXED_PLATEAU_OR_GLOBAL_END_H4_NOT_PASS"
end SameOriginalRawRegionalOriginalCoreBound


section OriginalActualClosedCylinderSlabs

def originalClosedCylinderSlab (a b : ℝ) : Set (UnitS3 × Completion.PositiveTime) :=
  {z | a ≤ z.2.val ∧ z.2.val ≤ b}

theorem original_closed_cylinder_slab_isCompact (a b : ℝ) (ha : 0 < a) :
    IsCompact (originalClosedCylinderSlab a b) := by
  let F : UnitS3 × Icc a b → UnitS3 × Completion.PositiveTime :=
    fun z => (z.1,⟨z.2.val,lt_of_lt_of_le ha z.2.property.1⟩)
  have hF : Continuous F := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hrange : Set.range F = originalClosedCylinderSlab a b := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact y.2.property
    · intro hz
      refine ⟨(z.1,⟨z.2.val,hz⟩),?_⟩
      rfl
  rw [← hrange]
  exact isCompact_range hF

theorem original_open_cylinder_slab_isOpen (a b : ℝ) :
    IsOpen {z : UnitS3 × Completion.PositiveTime | a < z.2.val ∧ z.2.val < b} :=
  (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)

theorem original_actual_ambient_end_closed_slab_isCompact
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (a b : ℝ) (ha : 0 < a) :
    IsCompact (ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab a b) := by
  have hEmb : IsOpenEmbedding (ASDGeometry.openEndMap (d := disk) side) := by
    cases side
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  exact (original_closed_cylinder_slab_isCompact a b ha).image hEmb.continuous

theorem original_actual_ambient_end_open_slab_isOpen
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (a b : ℝ) :
    IsOpen (ASDGeometry.openEndMap (d := disk) side ''
      {z : UnitS3 × Completion.PositiveTime | a < z.2.val ∧ z.2.val < b}) := by
  have hEmb : IsOpenEmbedding (ASDGeometry.openEndMap (d := disk) side) := by
    cases side
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  exact hEmb.isOpenMap _ (original_open_cylinder_slab_isOpen a b)

#print axioms original_actual_ambient_end_closed_slab_isCompact
run_cmd Lean.logInfo "AGY30:FULL_ORIGINAL_AMBIENT_END_CLOSED_POSITIVE_TIME_SLAB_IS_COMPACT_INCLUDING_AXIS_AND_OPEN_SLAB_IS_OPEN_FOR_FIXED_SMOOTH_PLATEAU_NOT_NATIVE_COMPLEMENT_COMPACTNESS_NOT_GLOBAL_END_H4_NOT_PASS"
end OriginalActualClosedCylinderSlabs


section OriginalActualEndFixedPlateau

set_option maxHeartbeats 2400000 in
theorem original_actual_end_has_fixed_smooth_plateau_cutoff
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement G)),
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
      ∃ χ : ASDGeometry.Complement G → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ ∧
        tsupport χ ⊆ region ∧
        (∀ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          (7/4 : ℝ) ≤ z.2.val → z.2.val ≤ (9/4 : ℝ) →
          ∀ᶠ q in 𝓝 (ASDGeometry.endPoint G side z hz), χ q = 1) ∧
        ∀ q, χ q ∈ Icc 0 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro side region hread
  let E := ASDGeometry.openEndMap (d := disk) side
  let A := E '' originalClosedCylinderSlab (7/4) (9/4)
  let V := E '' originalClosedCylinderSlab (3/2) (5/2)
  let U := E '' {z : UnitS3 × Completion.PositiveTime | (3/2 : ℝ) < z.2.val ∧ z.2.val < (5/2 : ℝ)}
  have hA : IsCompact A := original_actual_ambient_end_closed_slab_isCompact G side (7/4) (9/4) (by norm_num)
  have hV : IsCompact V := original_actual_ambient_end_closed_slab_isCompact G side (3/2) (5/2) (by norm_num)
  have hU : IsOpen U := original_actual_ambient_end_open_slab_isOpen G side (3/2) (5/2)
  have hAU : A ⊆ U := by
    rintro x ⟨z,hz,rfl⟩
    refine ⟨z,?_,rfl⟩
    change (7/4 : ℝ) ≤ z.2.val ∧ z.2.val ≤ (9/4 : ℝ) at hz
    constructor <;> linarith [hz.1,hz.2]
  have hUV : U ⊆ V := by
    rintro x ⟨z,hz,rfl⟩
    exact ⟨z,⟨hz.1.le,hz.2.le⟩,rfl⟩
  have hAV : A ⊆ interior V := hAU.trans (interior_maximal hUV hU)
  obtain ⟨φ,hφ,hφV,hφOne,hφRange⟩ := original_actual_ambient_compact_has_smooth_plateau G A V hA hV hAV
  let χ : ASDGeometry.Complement G → ℝ := φ ∘ Subtype.val
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ :=
    hφ.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hsV : tsupport χ ⊆ (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ⁻¹' V := by
    apply closure_minimal _ (hV.isClosed.preimage continuous_subtype_val)
    intro q hq
    apply hφV
    apply subset_closure
    exact hq
  refine ⟨χ,hχ,?_,?_,fun q => hφRange q.val⟩
  · intro q hq
    obtain ⟨z,hz,hzq⟩ := hsV hq
    have hOff : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
      change E z ∉ _
      rw [hzq]
      exact q.property
    apply (hread q).mpr
    refine ⟨z,hOff,?_,Subtype.ext hzq⟩
    have ht : (3/2 : ℝ) ≤ z.2.val := hz.1
    linarith
  · intro z hz hza hzb
    have hApoint : E z ∈ A := ⟨z,⟨hza,hzb⟩,rfl⟩
    have hinc : ContinuousAt (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk)
        (ASDGeometry.endPoint G side z hz) := continuous_subtype_val.continuousAt
    exact hinc.tendsto.eventually (hφOne (E z) hApoint)

#print axioms original_actual_end_has_fixed_smooth_plateau_cutoff
run_cmd Lean.logInfo "AGY30:ORIGINAL_NATIVE_END_HAS_ACTUAL_GLOBAL_SMOOTH_CUTOFF_SUPPORTED_IN_SAME_END_AND_IDENTICALLY_ONE_NEAR_FIXED_TIME_STRIP_7OVER4_TO9OVER4_FROM_FULL_AMBIENT_COMPACT_STRIPS_INCLUDING_AXIS_NO_SHRINKING_NATIVE_AXIS_RADII_NOT_GLOBAL_END_H4_NOT_PASS"
end OriginalActualEndFixedPlateau


section OriginalActualNativeFixedPlateauRegion

def originalNativeEndFixedPlateau
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) (side : Bool) :
    Set (ASDGeometry.Complement G) :=
  (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ⁻¹'
    (ASDGeometry.openEndMap (d := disk) side '' originalClosedCylinderSlab (7/4) (9/4))

theorem original_native_end_fixed_plateau_isClosed
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) (side : Bool) :
    IsClosed (originalNativeEndFixedPlateau G side) := by
  letI := G.ambientT2
  exact (original_actual_ambient_end_closed_slab_isCompact G side (7/4) (9/4)
    (by norm_num)).isClosed.preimage continuous_subtype_val

theorem original_native_end_fixed_plateau_subset_original_end
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (region : Set (ASDGeometry.Complement G))
    (hread : ∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) :
    originalNativeEndFixedPlateau G side ⊆ region := by
  intro q hq
  obtain ⟨z,hz,hzq⟩ := hq
  have hOff : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [hzq]
    exact q.property
  apply (hread q).mpr
  refine ⟨z,hOff,?_,Subtype.ext hzq⟩
  have ht : (7/4 : ℝ) ≤ z.2.val := hz.1
  linarith

theorem original_native_end_time_two_in_fixed_plateau_interior
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (z : UnitS3 × Completion.PositiveTime)
    (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk))
    (ht : z.2.val = 2) :
    ASDGeometry.endPoint G side z hz ∈ interior (originalNativeEndFixedPlateau G side) := by
  let U := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) ⁻¹'
    (ASDGeometry.openEndMap (d := disk) side ''
      {w : UnitS3 × Completion.PositiveTime | (7/4 : ℝ) < w.2.val ∧ w.2.val < (9/4 : ℝ)})
  have hU : IsOpen U := (original_actual_ambient_end_open_slab_isOpen G side (7/4) (9/4)).preimage
    continuous_subtype_val
  have hUΩ : U ⊆ originalNativeEndFixedPlateau G side := by
    rintro q ⟨w,hw,hwq⟩
    exact ⟨w,⟨hw.1.le,hw.2.le⟩,hwq⟩
  apply (interior_maximal hUΩ hU)
  refine ⟨z,?_,rfl⟩
  change (7/4 : ℝ) < z.2.val ∧ z.2.val < (9/4 : ℝ)
  rw [ht]
  norm_num

set_option maxHeartbeats 1200000 in
theorem original_actual_fixed_end_cutoff_is_one_near_entire_plateau
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement G)),
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G side z hz = q) →
      ∃ χ : ASDGeometry.Complement G → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ ∧
        tsupport χ ⊆ region ∧
        (∀ q ∈ originalNativeEndFixedPlateau G side, ∀ᶠ y in 𝓝 q, χ y = 1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side region hread
  obtain ⟨χ,hχ,hs,hOne,hRange⟩ := original_actual_end_has_fixed_smooth_plateau_cutoff G side region hread
  refine ⟨χ,hχ,hs,?_⟩
  intro q hq
  obtain ⟨z,hz,hzq⟩ := hq
  have hOff : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk) := by
    rw [hzq]
    exact q.property
  have heq : ASDGeometry.endPoint G side z hOff = q := Subtype.ext hzq
  rw [← heq]
  exact hOne z hOff hz.1 hz.2

#print axioms original_actual_fixed_end_cutoff_is_one_near_entire_plateau
run_cmd Lean.logInfo "AGY30:FIXED_ORIGINAL_NATIVE_END_PLATEAU_IS_CLOSED_CONTAINS_TIME_TWO_IN_ITS_INTERIOR_LIES_IN_SAME_END_AND_HAS_ONE_GLOBAL_SMOOTH_END_SUPPORTED_CUTOFF_IDENTICALLY_ONE_NEAR_EVERY_PLATEAU_POINT_INCLUDING_AXIS_LIMITS_NOT_GLOBAL_END_H4_NOT_PASS"
end OriginalActualNativeFixedPlateauRegion


section SameOriginalRawFixedPlateauAllNativeJetNorms

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3600000 in
theorem same_original_raw_fixed_plateau_time_pullback_supplies_all_native_jet_norms
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (p0 : UnitS3 × Completion.PositiveTime)
      (hp0 : ASDGeometry.openEndMap (d := disk) side p0 ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a),
    ∃ f : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (ASDGeometry.Complement S.completion),
      f.source = region ∧ Set.MapsTo f region region ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
      (∀ q ∈ f.source, ∀ u v : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q u v = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q u) (mfderiv (𝓡 4) (𝓡 4) f q v)) ∧
      (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint S.completion side z hz) =
          ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha z)
            (original_actual_end_time_shift_preserves_complement S.completion side z hz a ha)) ∧
      ∀ (p : ℕ) (T1 : ASDAdjoint.CovariantTensor S.bundle p)
        (hT1 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T1),
      ∃ (T0 : ASDAdjoint.CovariantTensor S.bundle p)
        (hT0 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T0),
      ∀ q ∈ originalNativeEndFixedPlateau S.completion side, ∀ k : ℕ,
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint T0 hT0 k q)‖ =
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
          S.metricData.metric (f q) ASDDomains.coefficientBasis
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint T1 hT1 k (f q))‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro side region hregion hread p0 hp0 a ha
  obtain ⟨χ,hχ,hχsupport,hχOne⟩ :=
    original_actual_fixed_end_cutoff_is_one_near_entire_plateau S.completion side region hread
  obtain ⟨f,hsource,hmap,hf,hfi,hmetric,hforward,hback⟩ :=
    original_actual_whole_end_has_smooth_partial_time_isometry S.completion ν S.metricData hS.metric
      side region hregion hread p0 hp0 a ha
  have hmetric' (q : ASDGeometry.Complement S.completion) (hq : q ∈ f.source) :=
    hmetric q (by rw [← hsource]; exact hq)
  refine ⟨f,hsource,hmap,hf,hfi,hmetric',hforward,?_⟩
  intro p T1 hT1
  let T0 : ASDAdjoint.CovariantTensor S.bundle p :=
    fun q => χ q • originalActualAdjointTensorPullback S.bundle S.adjoint side f T1 q
  have hT0 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T0 :=
    original_actual_cutoff_tensor_pullback_is_globally_smooth S.bundle S.adjoint side region hregion hread
      f hsource hmap hf hfi χ hχ hχsupport T1 hT1
  refine ⟨T0,hT0,?_⟩
  intro q hq k
  have hqRegion : q ∈ region :=
    original_native_end_fixed_plateau_subset_original_end S.completion side region hread hq
  have hnear : ∀ᶠ y in 𝓝 q, T0 y = originalActualAdjointTensorPullback S.bundle S.adjoint side f T1 y := by
    filter_upwards [hχOne q hq] with y hy
    change χ y • originalActualAdjointTensorPullback S.bundle S.adjoint side f T1 y = _
    rw [hy]
    exact one_smul ℝ (originalActualAdjointTensorPullback S.bundle S.adjoint side f T1 y)
  have hGerms := original_actual_end_time_map_preserves_all_native_tensor_jet_germs
    S.bundle S.adjoint S.boundary S.reference hS.ends S.nativeAdjoint S.metricData.metric
    side region hregion hread a ha f hsource hf hfi hmetric' hforward T0 T1 hT0 hT1 q hqRegion hnear
  have hTJet := Filter.Eventually.self_of_nhds (x := q) (hGerms k)
  have hiq : (originalActualAdjointEndCoefficientLinear S.bundle side q).IsInvertible := by
    obtain ⟨z,hz,htz,hzq⟩ := (hread q).mp hqRegion
    rw [← hzq]
    exact original_actual_adjoint_end_coefficient_linear_isInvertible S.bundle side z hz
  have hJetValues (v : Fin (CovariantSobolev.tensorRank p k) → TangentSpace (𝓡 4) q) :
      originalActualAdjointEndCoefficient S.bundle side (f q)
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T1 k (f q)
          (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i))) =
      originalActualAdjointEndCoefficient S.bundle side q
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T0 k q v) := by
    have hvalue := original_actual_tensor_pullback_coefficient_at_vectors S.bundle S.adjoint side f
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T0 hT0 k)
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T1 hT1 k) q hiq hTJet v
        (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i)) (fun _ => rfl)
    have hzero := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T0 hT0 k q) v
    have hone := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T1 hT1 k (f q))
        (fun i => mfderiv (𝓡 4) (𝓡 4) f q (v i))
    exact (congrArg (originalActualAdjointEndCoefficient S.bundle side (f q)) hone).symm.trans
      (hvalue.trans (congrArg (originalActualAdjointEndCoefficient S.bundle side q) hzero))
  have hNorm := same_original_raw_native_jet_value_transport_preserves_actual_CFC_jet_norm
    S side region hread f hmap hmetric T0 T1 hT0 hT1 q hqRegion k hJetValues
  have hRead0 := congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint T0 hT0 k) q
  have hRead1 := congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint T1 hT1 k) (f q)
  rw [hRead0,hRead1]
  exact hNorm.symm

#print axioms same_original_raw_fixed_plateau_time_pullback_supplies_all_native_jet_norms
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_FIXED_END_PLATEAU_ACTUALLY_SUPPLIES_ONE_GLOBAL_SMOOTH_TIME_PULLBACK_TENSOR_WITH_ALL_FINITE_ORIGINAL_NATIVE_CFC_JET_NORM_VALUES_ON_ENTIRE_FIXED_PLATEAU_NO_POINT_DEPENDENT_CUTOFF_OR_ASSUMED_HIGHER_JET_SUPPLIER_NOT_GLOBAL_END_H4_NOT_PASS"
end SameOriginalRawFixedPlateauAllNativeJetNorms


section SameOriginalRawFixedPlateauSourceCoreTargetPoint

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 3600000 in
theorem same_original_raw_fixed_cover_time_translates_core_point_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (side : Bool) (region : Set (ASDGeometry.Complement S.completion)), IsOpen region →
      (∀ q, q ∈ region ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) side z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart),
        z.val ∈ tsupport χ → ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∈
          originalNativeEndFixedPlateau S.completion side) →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (p0 : UnitS3 × Completion.PositiveTime)
      (hp0 : ASDGeometry.openEndMap (d := disk) side p0 ∉ Set.range (Completion.surfaceMap disk))
      (a : ℝ) (ha : 0 ≤ a),
    ∃ f : OpenPartialHomeomorph (ASDGeometry.Complement S.completion) (ASDGeometry.Complement S.completion),
      f.source = region ∧
      (∀ (w : UnitS3 × Completion.PositiveTime) (ht : 1 < w.2.val)
        (hw : ASDGeometry.openEndMap (d := disk) side w ∉ Set.range (Completion.surfaceMap disk)),
        f (ASDGeometry.endPoint S.completion side w hw) =
          ASDGeometry.endPoint S.completion side (originalCylinderTimeShift a ha w)
            (original_actual_end_time_shift_preserves_complement S.completion side w hw a ha)) ∧
      ∀ (k : ℕ), 4 ≤ k →
      ∀ (c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k)
        (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart), χ z.val = 1 →
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel
          S.metricData.metric (f (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ASDDomains.coefficientBasis
            (c.val.val (f (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)))‖ₑ ≤
          C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint p k c‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro side region hregion hread s q p χ hχ hc hs hFoot
  obtain ⟨C,hC,hCb⟩ := same_original_raw_actual_native_cutoff_point_bound_by_time_source_core_norm
    S hS s q p χ hχ hc hs
  refine ⟨C,hC,?_⟩
  intro p0 hp0 a ha
  obtain ⟨f,hsource,hmap,hf,hfi,hmetric,hforward,hTensor⟩ :=
    same_original_raw_fixed_plateau_time_pullback_supplies_all_native_jet_norms S hS
      side region hregion hread p0 hp0 a ha
  refine ⟨f,hsource,hforward,?_⟩
  intro k hk c z hχz
  obtain ⟨T0,hT0,hNorm⟩ := hTensor p c.val.val c.val.property.1
  have hΩ : MeasurableSet (originalNativeEndFixedPlateau S.completion side) :=
    (original_native_end_fixed_plateau_isClosed S.completion side).measurableSet
  have hΩsub : originalNativeEndFixedPlateau S.completion side ⊆ f.source := by
    rw [hsource]
    exact original_native_end_fixed_plateau_subset_original_end S.completion side region hread
  have hpoint := hCb f hf hmetric (originalNativeEndFixedPlateau S.completion side) hΩ hΩsub hFoot
    k hk c T0 hT0 (fun j q hq => hNorm q hq j.val) z hχz
  have hts : z.val ∈ tsupport χ := subset_closure (by
    change χ z.val ≠ 0
    rw [hχz]
    exact one_ne_zero)
  have hzΩ := hFoot z hts
  have hZero := hNorm (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) hzΩ 0
  simp only [AdjointHigherCovariantJets.smoothJetTensor_zero] at hZero
  have hZeroE := congrArg ENNReal.ofReal hZero.symm
  have hpoint' := hpoint
  rw [← ofReal_norm] at hpoint'
  convert hZeroE.trans_le hpoint' using 1
  exact (ofReal_norm _).symm

#print axioms same_original_raw_fixed_cover_time_translates_core_point_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_SOURCE_CORE_FULL_JET_NORM_CONTROLS_ACTUAL_TIME_TRANSLATED_NATIVE_TENSOR_POINTS_FROM_FIXED_COVER_CHART_WITH_CONSTANT_BEFORE_TRANSLATION_AND_CORE_ALL_PULLBACK_JET_NORM_AND_REGIONAL_L2_INPUTS_CONSTRUCTED_NOT_FINITE_ANCHOR_COVER_OR_GLOBAL_END_H4_NOT_PASS"
end SameOriginalRawFixedPlateauSourceCoreTargetPoint


section OriginalNativeFixedPlateauFullValue

theorem original_native_end_fixed_plateau_full_value
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (side : Bool) (q : ASDGeometry.Complement G) :
    q ∈ originalNativeEndFixedPlateau G side ↔
      ∃ z : UnitS3 × Completion.PositiveTime,
        ((7/4 : ℝ) ≤ z.2.val ∧ z.2.val ≤ (9/4 : ℝ)) ∧
          ASDGeometry.openEndMap (d := disk) side z = q.val := Iff.rfl

end OriginalNativeFixedPlateauFullValue


section OriginalAxisCutoffInsideFixedAmbientOpen

set_option maxHeartbeats 1500000 in
theorem original_axis_point_has_normal_cover_cutoff_inside_ambient_open
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G)
    (x : Completion.Ambient disk) (hx : x ∈ C.chart.target)
    (haxis : x ∈ Set.range (Completion.surfaceMap disk))
    (W : Set (Completion.Ambient disk)) (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (χ : Model 4 → ℝ) (V : Set (Completion.Ambient disk)),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ ASDGeometry.uniformizingSource G ν C ∧
      (∀ z ∈ tsupport χ, ASDGeometry.uniformizingMap G ν C z ∈ W) ∧
      IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      ∀ y : ASDGeometry.Complement G, y.val ∈ V →
        ∃ z : ASDAdjoint.OffAxisSource (G := G) ν C,
          χ z.val = 1 ∧ ASDAdjoint.coverPoint ν C z = y := by
  let a := C.chart.symm x
  have has : a ∈ C.chart.source := C.chart.map_target hx
  have hax : C.chart a = x := C.chart.right_inv hx
  have ha : ASDGeometry.normalProjection a = 0 :=
    (original_normal_projection_zero_iff a).mpr ((C.surface_iff a has).mp (hax ▸ haxis))
  have hO : IsOpen (C.chart.source ∩ C.chart ⁻¹' W) := C.chart.isOpen_inter_preimage hW
  have haO : a ∈ C.chart.source ∩ C.chart ⁻¹' W := ⟨has, by
    change C.chart a ∈ W
    rw [hax]
    exact hxW⟩
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds haO)
  let r := ε/2
  have hr : 0 < r := half_pos hε
  have hrO : Metric.closedBall a r ⊆ C.chart.source ∩ C.chart ⁻¹' W :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεs
  have hrs : Metric.closedBall a r ⊆ C.chart.source := fun _ hz => (hrO hz).1
  have huBall : ∀ z ∈ Metric.closedBall a r,
      ASDGeometry.normalUniformizingCoordinates ν z ∈ Metric.closedBall a r := by
    intro z hz
    have him := Set.mem_image_of_mem (ASDGeometry.normalUniformizingCoordinates ν) hz
    rw [original_normal_uniformizing_image_closedBall hν a ha r] at him
    exact him
  have hsource : Metric.closedBall a r ⊆ ASDGeometry.uniformizingSource G ν C := by
    intro z hz
    exact hrs (huBall z hz)
  let χ : ContDiffBump a := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let V := C.chart '' Metric.ball a (r/2)
  have hsmall : Metric.ball a (r/2) ⊆ C.chart.source :=
    (Metric.ball_subset_ball (half_le_self hr.le)).trans (Metric.ball_subset_closedBall.trans hrs)
  have hV : IsOpen V := C.chart.isOpen_image_of_subset_source Metric.isOpen_ball hsmall
  refine ⟨χ,V,χ.contDiff,χ.hasCompactSupport,?_,?_,hV,?_,?_,?_⟩
  · rw [χ.tsupport_eq]
    exact hsource
  · intro z hz
    rw [χ.tsupport_eq] at hz
    exact (hrO (huBall z hz)).2
  · exact ⟨a,Metric.mem_ball_self (half_pos hr),hax⟩
  · rintro y ⟨z,hz,rfl⟩
    exact (hrO (Metric.ball_subset_closedBall
      ((Metric.ball_subset_ball (half_le_self hr.le)) hz))).2
  · intro y hy
    obtain ⟨w,hw,hwy⟩ := hy
    have him : w ∈ ASDGeometry.normalUniformizingCoordinates ν '' Metric.ball a (r/2) := by
      rw [original_normal_uniformizing_image_ball hν a ha (r/2)]
      exact hw
    obtain ⟨z,hz,hzw⟩ := him
    have hzR : z ∈ Metric.closedBall a r :=
      Metric.ball_subset_closedBall ((Metric.ball_subset_ball (half_le_self hr.le)) hz)
    have hzy : ASDGeometry.uniformizingMap G ν C z = y.val := (congrArg C.chart hzw).trans hwy
    have hzo : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C := by
      refine ⟨hsource hzR,?_⟩
      rw [hzy]
      exact y.property
    refine ⟨⟨z,hzo⟩,χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz),?_⟩
    exact Subtype.ext hzy

#print axioms original_axis_point_has_normal_cover_cutoff_inside_ambient_open
run_cmd Lean.logInfo "AGY30:AXIS_NORMAL_COVER_CUTOFF_ENTIRE_COMPACT_SUPPORT_FOOTPRINT_INSIDE_PRESCRIBED_FIXED_AMBIENT_OPEN_WITH_AMBIENT_NEIGHBORHOOD_LIFT_TO_PLATEAU_NOT_FINITE_END_ANCHOR_COVER_OR_GLOBAL_H4_NOT_PASS"
end OriginalAxisCutoffInsideFixedAmbientOpen

section OriginalClosedCylinderSlabFullValue

theorem original_closed_cylinder_slab_full_value (a b : ℝ)
    (z : UnitS3 × Completion.PositiveTime) :
    z ∈ originalClosedCylinderSlab a b ↔ a ≤ z.2.val ∧ z.2.val ≤ b := Iff.rfl

end OriginalClosedCylinderSlabFullValue


end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
