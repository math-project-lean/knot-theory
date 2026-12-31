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

section OriginalActualScalarSecondNativeJetComparison

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1900000 in
theorem original_actual_perturbation_commutator_section_smooth_from_same_connections
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (Aref : E.NativeConnection)
      (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
      (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ASDAdjoint.SmoothSection E J
        (fun q => originalAdjointCommutator (E.Fiber q) (a q (fun _ => Y q)) (T q 0)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g Aref Dref a DA T hT Y hY
  have hσ := original_smooth_scalar_tensor_section E J T hT
  have hA := original_native_scalar_covariant_directional_section_smooth E J g
    (ASDAdjoint.addToConnection E Aref a) DA T hT Y hY
  have hR := original_native_scalar_covariant_directional_section_smooth E J g Aref Dref T hT Y hY
  have he : (fun q => originalAdjointCommutator (E.Fiber q) (a q (fun _ => Y q)) (T q 0)) =
      (fun q => DA.val (fun z => T z 0) q (Y q)) -
        (fun q => Dref.val (fun z => T z 0) q (Y q)) := by
    funext q
    change originalAdjointCommutator (E.Fiber q) (a q (fun _ => Y q)) (T q 0) = _
    apply eq_sub_iff_add_eq.mpr
    exact (add_comm _ _).trans
      (original_actual_native_adjoint_perturbation_value E J Aref a Dref DA _ hσ q (Y q)).symm
  rw [he]
  exact hA.sub_section hR

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2300000 in
theorem original_actual_scalar_second_native_jet_connection_difference_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (Aref : E.NativeConnection)
      (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (a : ASDAdjoint.CovariantTensor E 1)
      (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
      (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
    ∀ p : ASDGeometry.Complement G,
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g DA.val T 2 p ![X p,Y p] -
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g Dref.val T 2 p ![X p,Y p] =
        Dref.val (fun q => originalAdjointCommutator (E.Fiber q)
          (a q (fun _ => Y q)) (T q 0)) p (X p) +
        originalAdjointCommutator (E.Fiber p) (a p (fun _ => X p))
          (Dref.val (fun q => T q 0) p (Y p)) +
        originalAdjointCommutator (E.Fiber p) (a p (fun _ => X p))
          (originalAdjointCommutator (E.Fiber p) (a p (fun _ => Y p)) (T p 0)) -
        originalAdjointCommutator (E.Fiber p)
          (a p (fun _ => CovariantSobolev.leviCivitaFormula g Y X p)) (T p 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g Aref Dref a DA T hT X Y hX hY p
  let σ : ASDAdjoint.Section E := fun q => T q 0
  let σA : ASDAdjoint.Section E := fun q => DA.val σ q (Y q)
  let σR : ASDAdjoint.Section E := fun q => Dref.val σ q (Y q)
  let β : ASDAdjoint.Section E := fun q => originalAdjointCommutator (E.Fiber q)
    (a q (fun _ => Y q)) (σ q)
  have hσ := original_smooth_scalar_tensor_section E J T hT
  have hA : ASDAdjoint.SmoothSection E J σA :=
    original_native_scalar_covariant_directional_section_smooth E J g
      (ASDAdjoint.addToConnection E Aref a) DA T hT Y hY
  have hR : ASDAdjoint.SmoothSection E J σR :=
    original_native_scalar_covariant_directional_section_smooth E J g Aref Dref T hT Y hY
  have hβ : ASDAdjoint.SmoothSection E J β :=
    original_actual_perturbation_commutator_section_smooth_from_same_connections E J g Aref Dref a DA T hT Y hY
  have he : σA = σR+β := by
    funext q
    exact original_actual_native_adjoint_perturbation_value E J Aref a Dref DA σ hσ q (Y q)
  have hd := Dref.val.isCovariantDerivativeOnUniv.add (x := p)
    (hR.contMDiffAt.mdifferentiableAt (by simp)) (hβ.contMDiffAt.mdifferentiableAt (by simp))
  have hdx := congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] ASDAdjoint.Fiber E p => L (X p)) hd
  simp only [ContinuousLinearMap.add_apply] at hdx
  have hsplit : Dref.val σA p (X p) = Dref.val σR p (X p)+Dref.val β p (X p) := by
    rw [he]
    exact hdx
  have houter := original_actual_native_adjoint_perturbation_value E J Aref a Dref DA σA hA p (X p)
  have hfirst := original_actual_native_adjoint_perturbation_value E J Aref a Dref DA σ hσ p (Y p)
  have hLC := original_actual_native_adjoint_perturbation_value E J Aref a Dref DA σ hσ p
    (CovariantSobolev.leviCivitaFormula g Y X p)
  have hbr : originalAdjointCommutator (E.Fiber p) (a p (fun _ => X p)) (σR p+β p) =
      originalAdjointCommutator (E.Fiber p) (a p (fun _ => X p)) (σR p) +
      originalAdjointCommutator (E.Fiber p) (a p (fun _ => X p)) (β p) :=
    (originalAdjointCommutatorFamily (E.Fiber p) (a p (fun _ => X p))).map_add (σR p) (β p)
  rw [original_adjoint_scalar_second_jet_native_value E J g _ DA T hT X Y hX hY,
    original_adjoint_scalar_second_jet_native_value E J g _ Dref T hT X Y hX hY]
  change (DA.val σA p (X p)-DA.val σ p (CovariantSobolev.leviCivitaFormula g Y X p)) -
    (Dref.val σR p (X p)-Dref.val σ p (CovariantSobolev.leviCivitaFormula g Y X p)) = _
  rw [houter,hsplit,hLC,congrFun he p]
  simp only [Pi.add_apply]
  rw [hbr]
  change _ = Dref.val β p (X p)+
    originalAdjointCommutator (E.Fiber p) (a p (fun _ => X p)) (σR p)+
    originalAdjointCommutator (E.Fiber p) (a p (fun _ => X p)) (β p)-
    originalAdjointCommutator (E.Fiber p)
      (a p (fun _ => CovariantSobolev.leviCivitaFormula g Y X p)) (σ p)
  abel

#print axioms original_actual_perturbation_commutator_section_smooth_from_same_connections
#print axioms original_actual_scalar_second_native_jet_connection_difference_value
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_SCALAR_SECOND_NATIVE_JET_CONNECTION_DIFFERENCE_RETAINS_REFERENCE_DERIVATIVE_OF_LITERAL_COMMUTATOR_MIXED_TERM_QUADRATIC_TERM_AND_LEVI_CIVITA_CORRECTION_COMMUTATOR_SECTION_SMOOTH_FROM_SAME_ACTUAL_CONNECTIONS_NO_EXTRA_PERTURBATION_SMOOTHNESS_ASSUMPTION_NOT_L2_LAPLACIAN_BOUND_OR_FREDHOLM_NOT_PASS"
end OriginalActualScalarSecondNativeJetComparison

run_cmd do
  let env ← Lean.getEnv
  for n in [`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner,
    `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq,
    `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_le] do
    Lean.logInfo m!"AGY30:PINNED_ACTUAL_ENV_SOBLEV_L4_API_AVAILABILITY:{n}:{env.contains n}:NOT_PASS"


section OriginalFourDimensionalH1L4AndBilinearL2
universe w z t
open scoped NNReal

local instance originalLpFourNormedFact : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance originalLpFourFourTwoHolder : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹+(4 : ℝ≥0)⁻¹=(2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add,ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two,ENNReal.coe_ofNat] using h⟩

theorem original_four_dimensional_compact_H1_L4_bound
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : Model 4 → F), ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm f 4 volume ≤ C * eLpNorm (fderiv ℝ f) 2 volume := by
  let C : ℝ≥0 := MeasureTheory.SNormLESNormFDerivOfEqConst
    (E := Model 4) (F := F) (μ := volume) 2
  refine ⟨C,ENNReal.coe_ne_top,?_⟩
  intro f hf hc
  have hd : Module.finrank ℝ (Model 4) = 4 := by simp [Model]
  exact MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure (Model 4))
    (hf.of_le (by simp)) hc (p := 2) (p' := 4) (by norm_num) (by rw [hd];norm_num)
    (by rw [hd];norm_num)

def originalL4L4BilinearToL2
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type t} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] F →L[ℝ] H) : Lp E 4 μ →L[ℝ] Lp F 4 μ →L[ℝ] Lp H 2 μ := by
  exact B.holderL μ 4 4 2

theorem originalL4L4BilinearToL2_full_value
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type t} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] F →L[ℝ] H) :
    originalL4L4BilinearToL2 μ B = B.holderL μ 4 4 2 := rfl

theorem originalL4L4BilinearToL2_has_actual_ae_value
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type t} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] F →L[ℝ] H) (a : Lp E 4 μ) (f : Lp F 4 μ) :
    (fun q => originalL4L4BilinearToL2 μ B a f q) =ᵐ[μ] fun q => B (a q) (f q) := by
  exact B.coeFn_holder a f

theorem originalL4L4BilinearToL2_actual_norm_bound
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type z} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type t} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] F →L[ℝ] H) (a : Lp E 4 μ) (f : Lp F 4 μ) :
    ‖originalL4L4BilinearToL2 μ B a f‖ ≤ ‖B‖ * ‖a‖ * ‖f‖ := by
  exact B.norm_holder_apply_apply_le a f

#print axioms original_four_dimensional_compact_H1_L4_bound
#print axioms originalL4L4BilinearToL2_full_value
#print axioms originalL4L4BilinearToL2_has_actual_ae_value
#print axioms originalL4L4BilinearToL2_actual_norm_bound
run_cmd Lean.logInfo "AGY30:PINNED_ACTUAL_IMPORTS_SUPPLY_FOUR_DIMENSIONAL_COMPACT_H1_TO_L4_AND_BOUNDED_L4_TIMES_L4_TO_L2_BILINEAR_PRODUCT_WITH_LITERAL_AE_VALUES_AND_NORM_BOUND_NO_EXTRA_SOBLEV_ORDER_OR_GLOBAL_NATIVE_EMBEDDING_ASSUMPTION_NOT_PASS"
end OriginalFourDimensionalH1L4AndBilinearL2


section OriginalGenericCompactCutoffFullDerivativeRecovery
universe w z

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type z} [NormedAddCommGroup W] [NormedSpace ℝ W]
local instance originalGenericRecoveryValueOpGroup : NormedAddCommGroup (Model 4 →L[ℝ] V) := inferInstance
local instance originalGenericRecoveryValueOpSpace : NormedSpace ℝ (Model 4 →L[ℝ] V) := inferInstance
local instance originalGenericRecoveryOuterOpGroup :
    NormedAddCommGroup ((W × V) →L[ℝ] Model 4 →L[ℝ] V) := inferInstance
local instance originalGenericRecoveryOuterOpSpace :
    NormedSpace ℝ ((W × V) →L[ℝ] Model 4 →L[ℝ] V) := inferInstance

set_option maxHeartbeats 1200000 in
theorem original_compact_cutoff_full_fderiv_bound_from_same_recovery
    (U : Set (Model 4)) (R : Model 4 → (W × V) →L[ℝ] Model 4 →L[ℝ] V)
    (hRc : ContinuousOn R U) (χ : Model 4 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (K : Set (Model 4)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Model 4 → V) (J : Model 4 → W),
      (∀ x ∈ K, DifferentiableAt ℝ F x) →
      (∀ x ∈ K, fderiv ℝ F x = R x (J x,F x)) →
      ∀ x ∈ K, ‖fderiv ℝ (fun y => χ y • F y) x‖ ≤ C*(‖F x‖+‖J x‖) := by
  obtain ⟨b0,hb0⟩ := hK.bddAbove_image hχ.continuous.norm.continuousOn
  obtain ⟨b1,hb1⟩ := hK.bddAbove_image (hχ.continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨bR,hbR⟩ := hK.bddAbove_image (hRc.norm.mono hKU)
  let A := max b0 0+1
  let D := max b1 0+1
  let M := max bR 0+1
  have hA : 0 < A := by dsimp only [A];positivity
  have hD : 0 < D := by dsimp only [D];positivity
  have hM : 0 < M := by dsimp only [M];positivity
  refine ⟨A*M+D,add_pos (mul_pos hA hM) hD,?_⟩
  intro F J hDiff hEq x hx
  have hAx : ‖χ x‖ ≤ A :=
    (hb0 ⟨x,hx,rfl⟩).trans ((le_max_left b0 0).trans (by dsimp only [A];linarith))
  have hDx : ‖fderiv ℝ χ x‖ ≤ D :=
    (hb1 ⟨x,hx,rfl⟩).trans ((le_max_left b1 0).trans (by dsimp only [D];linarith))
  have hMx : ‖R x‖ ≤ M :=
    (hbR ⟨x,hx,rfl⟩).trans ((le_max_left bR 0).trans (by dsimp only [M];linarith))
  have hp : ‖(J x,F x)‖ ≤ ‖J x‖+‖F x‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hdF : ‖fderiv ℝ F x‖ ≤ M*(‖J x‖+‖F x‖) := by
    calc
      _ = ‖R x (J x,F x)‖ := congrArg norm (hEq x hx)
      _ ≤ ‖R x‖*‖(J x,F x)‖ := (R x).le_opNorm _
      _ ≤ M*(‖J x‖+‖F x‖) := mul_le_mul hMx hp (norm_nonneg _) hM.le
  rw [fderiv_fun_smul (hχ.differentiable (by simp) x) (hDiff x hx)]
  calc
    _ ≤ ‖χ x • fderiv ℝ F x‖+‖(fderiv ℝ χ x).smulRight (F x)‖ := norm_add_le _ _
    _ = ‖χ x‖*‖fderiv ℝ F x‖+‖fderiv ℝ χ x‖*‖F x‖ := by
      rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
    _ ≤ A*(M*(‖J x‖+‖F x‖))+D*‖F x‖ :=
      add_le_add (mul_le_mul hAx hdF (norm_nonneg _) hA.le)
        (mul_le_mul_of_nonneg_right hDx (norm_nonneg _))
    _ ≤ (A*M+D)*(‖F x‖+‖J x‖) := by nlinarith [mul_nonneg hD.le (norm_nonneg (J x))]

#print axioms original_compact_cutoff_full_fderiv_bound_from_same_recovery
run_cmd Lean.logInfo "AGY30:SAME_ACTUAL_FIRST_DERIVATIVE_RECOVERY_OPERATOR_CONTINUOUS_ON_FIXED_COMPACT_CHART_GIVES_UNIFORM_CUTOFF_FULL_FRECHET_BOUND_BEFORE_ORIGINAL_ZERO_FIRST_FIELDS_USED_FOR_BOTH_AXIS_AND_REGULAR_CHARTS_NOT_ASSUMED_ESTIMATE_NOT_PASS"
end OriginalGenericCompactCutoffFullDerivativeRecovery


section OriginalActualCoverCutoffFullFirstDerivative

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
theorem original_cover_compact_cutoff_full_fderiv_bound_by_same_first_jets
    (p : ℕ) (U : Set (Model 4)) (hU : IsOpen U)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (χ : Model 4 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (K : Set (Model 4)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Model 4 → OriginalCoverTensorSpace p),
      ContDiffOn ℝ ∞ F U → ∀ x ∈ K,
      ‖fderiv ℝ (fun z => χ z • F z) x‖ ≤
        C * (‖F x‖+‖originalCoverCovariantTensorStep p F B Γ x‖) := by
  let R := fun x => originalCoverTensorDerivativeRecovery p (B x) (Γ x)
  obtain ⟨C,hC,hCb⟩ := original_compact_cutoff_full_fderiv_bound_from_same_recovery U R
    (original_cover_tensor_derivative_recovery_smooth p U B Γ hB hΓ).continuousOn χ hχ K hK hKU
  refine ⟨C,hC,?_⟩
  intro F hF
  exact hCb F (originalCoverCovariantTensorStep p F B Γ)
    (fun x hx => ((hF x (hKU hx)).contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by simp))
    (fun x hx => original_cover_tensor_derivative_recovery_step_value p F B Γ x)

#print axioms original_cover_compact_cutoff_full_fderiv_bound_by_same_first_jets
run_cmd Lean.logInfo "AGY30:ACTUAL_FULL_AXIS_COVER_COMPACT_CUTOFF_FRECHET_DERIVATIVE_HAS_UNIFORM_FULL_OPERATOR_NORM_BOUND_BY_SAME_ZERO_AND_FIRST_COVARIANT_JETS_CONSTANT_CHOSEN_BEFORE_LIFT_NOT_JUST_FOURTH_DIRECTIONAL_BOUND_NOT_GLOBAL_H1_L4_NOT_PASS"
end OriginalActualCoverCutoffFullFirstDerivative


section OriginalActualCoverCutoffH1L4

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2000000 in
theorem original_actual_full_axis_cover_cutoff_L4_by_same_first_jets
    (p : ℕ) (U : Set (Model 4)) (hU : IsOpen U)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (χ : Model 4 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ U) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (F : Model 4 → OriginalCoverTensorSpace p),
      ContDiffOn ℝ ∞ F U →
      eLpNorm (fun z => χ z • F z) 4 volume ≤ C *
        (eLpNorm F 2 (volume.restrict (tsupport χ)) +
         eLpNorm (originalCoverCovariantTensorStep p F B Γ) 2 (volume.restrict (tsupport χ))) := by
  obtain ⟨L,hL,hLb⟩ := original_cover_compact_cutoff_full_fderiv_bound_by_same_first_jets
    p U hU B Γ hB hΓ χ hχ (tsupport χ) hc hs
  obtain ⟨D,hD,hDb⟩ := original_four_dimensional_compact_H1_L4_bound (F := OriginalCoverTensorSpace p)
  refine ⟨D*ENNReal.ofReal L,ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top,?_⟩
  intro F hF
  let G := fun z => χ z • F z
  have hG : ContDiff ℝ ∞ G := original_model_four_supported_scalar_product_smooth
    U hU χ hχ hs F hF
  have hGc : HasCompactSupport G := hc.smul_right
  let V := OriginalCoverJetSpace p
  let f := originalCoverCovariantTensorJetFamily p F B Γ
  have hfs (j : ℕ) : ContDiffOn ℝ ∞ (f j) U :=
    original_cover_covariant_tensor_jet_family_smooth p U hU F B Γ hF hB hΓ j
  have hfm (j : Fin 2) : AEStronglyMeasurable (f j.val) (volume.restrict (tsupport χ)) :=
    ((hfs j.val).continuousOn.mono hs).aestronglyMeasurable hc.measurableSet
  have hdm : AEStronglyMeasurable (fderiv ℝ G) (volume.restrict (tsupport χ)) :=
    (hG.continuous_fderiv (by simp)).aestronglyMeasurable
  have hb : ∀ᵐ z ∂volume.restrict (tsupport χ),
      ‖fderiv ℝ G z‖ ≤ L * ∑ j : Fin 2, ‖f j.val z‖ := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
    simpa only [Fin.sum_univ_two,f,originalCoverCovariantTensorJetFamily,
      CovariantSobolev.tensorRank] using hLb F hF z hz
  have hL2 := original_graded_pointwise_bound_supplies_L2_estimate
    (volume.restrict (tsupport χ)) V 1 f hfm (fderiv ℝ G) hdm L hb
  have hsupport : Function.support (fderiv ℝ G) ⊆ tsupport χ := by
    have h0 : Function.support (fderiv ℝ G) ⊆ tsupport (fderiv ℝ G) := subset_closure
    exact h0.trans ((tsupport_fderiv_subset ℝ).trans (tsupport_smul_subset_left χ F))
  have hdf : eLpNorm (fderiv ℝ G) 2 volume =
      eLpNorm (fderiv ℝ G) 2 (volume.restrict (tsupport χ)) := by
    rw [eLpNorm_restrict_eq_of_support_subset
      (hG.continuous_fderiv (by simp)).aestronglyMeasurable hsupport]
  calc
    _ ≤ D*eLpNorm (fderiv ℝ G) 2 volume := hDb G hG hGc
    _ = D*eLpNorm (fderiv ℝ G) 2 (volume.restrict (tsupport χ)) := congrArg (fun x => D*x) hdf
    _ ≤ D*(ENNReal.ofReal L * ∑ j : Fin 2, eLpNorm (f j.val) 2 (volume.restrict (tsupport χ))) :=
      by gcongr
    _ = _ := by
      rw [Fin.sum_univ_two]
      change D*(ENNReal.ofReal L*(eLpNorm F 2 (volume.restrict (tsupport χ))+
        eLpNorm (originalCoverCovariantTensorStep p F B Γ) 2 (volume.restrict (tsupport χ)))) = _
      exact (mul_assoc _ _ _).symm

#print axioms original_actual_full_axis_cover_cutoff_L4_by_same_first_jets
run_cmd Lean.logInfo "AGY30:ACTUAL_FULL_AXIS_COVER_CUTOFF_L4_IS_BOUNDED_BY_SAME_REGIONAL_ZERO_AND_FIRST_COVARIANT_JET_L2_NORMS_WITH_GEOMETRIC_CONSTANT_BEFORE_LIFT_ALL_TENSOR_RANKS_NO_HIGHER_ORDER_ASSUMPTION_NOT_GLOBAL_NATIVE_SUMMATION_NOT_PASS"
end OriginalActualCoverCutoffH1L4


section SameOriginalCoreFullAxisCutoffL4

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2400000 in
theorem same_original_raw_core_full_axis_cutoff_L4_by_actual_full_jet_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k)
        (F : Model 4 → OriginalCoverTensorSpace p),
        ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) →
        (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
          (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
            (a.val.val (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
        eLpNorm (fun z => χ z • F z) 4 volume ≤ C *
          ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
            S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k a‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro s q p χ hχ hc hs
  let U := ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart
  have hU : IsOpen U := (S.atlas.charts s).uniformizing_open
  obtain ⟨B,gc,hB,hmetric,hfamily⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hS s
  let Γ := originalCoverChristoffelLinear gc
  have hΓ : ContDiffOn ℝ ∞ Γ U := (original_cover_christoffel_linear_smooth gc).contDiffOn
  obtain ⟨L,hL,hLb⟩ := original_actual_full_axis_cover_cutoff_L4_by_same_first_jets
    p U hU B Γ hB.1 hΓ χ hχ hc hs
  have hex (j : Fin 2) := same_original_raw_core_cover_jet_eLpNorm_by_actual_full_jet_norm
    S hS s q p j.val (tsupport χ) hc hs
  choose M hM hMb using hex
  refine ⟨L*(∑ j : Fin 2, ENNReal.ofReal (M j)),
    ENNReal.mul_ne_top hL (ENNReal.sum_ne_top.mpr fun j _ => ENNReal.ofReal_ne_top),?_⟩
  intro k hk a F hFs hF
  let f := originalCoverCovariantTensorJetFamily p F B Γ
  obtain ⟨hfs,hfr⟩ := hfamily p a.val.val a.val.property.1 F hFs hF
  let N := ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k a‖
  have hj (j : Fin 2) : eLpNorm (f j.val) 2 (volume.restrict (tsupport χ)) ≤ ENNReal.ofReal (M j)*N := by
    apply hMb j k (le_trans (Nat.le_of_lt_succ j.isLt) hk) a (f j.val) (hfs j.val)
    exact hfr j.val
  calc
    _ ≤ L*(∑ j : Fin 2, eLpNorm (f j.val) 2 (volume.restrict (tsupport χ))) := by
      simpa only [Fin.sum_univ_two,f,originalCoverCovariantTensorJetFamily,
        CovariantSobolev.tensorRank] using hLb F hFs
    _ ≤ L*(∑ j : Fin 2, ENNReal.ofReal (M j)*N) := by
      gcongr with j
      exact hj j
    _ = _ := by
      rw [← Finset.sum_mul]
      exact (mul_assoc _ _ _).symm

#print axioms same_original_raw_core_full_axis_cutoff_L4_by_actual_full_jet_norm
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_FULL_AXIS_COVER_CUTOFF_L4_HAS_UNIFORM_BOUND_BY_ACTUAL_ORIGINAL_CORE_FULL_JET_NORM_FOR_EVERY_ORDER_AT_LEAST_ONE_AND_ALL_TENSOR_RANKS_NO_ASSUMED_NATIVE_SOBOLEV_PRODUCT_OR_EXTRA_HIGHER_ORDER_NOT_GLOBAL_NATIVE_L4_SUMMATION_NOT_PASS"
end SameOriginalCoreFullAxisCutoffL4


section OriginalAxisCutoffPlateauEveryCoverPreimage

set_option maxHeartbeats 1500000 in
theorem original_axis_neighborhood_has_cutoff_one_on_every_cover_preimage
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (x : Completion.Ambient disk) (hx : x ∈ C.chart.target)
    (haxis : x ∈ Set.range (Completion.surfaceMap disk)) :
    ∃ (χ : Model 4 → ℝ) (V : Set (Completion.Ambient disk)),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ ASDGeometry.uniformizingSource G ν C ∧
      IsOpen V ∧ x ∈ V ∧ V ⊆ C.chart.target ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C,
        (ASDAdjoint.coverPoint ν C z).val ∈ V → χ z.val = 1 := by
  let a := C.chart.symm x
  have has : a ∈ C.chart.source := C.chart.map_target hx
  have hax : C.chart a = x := C.chart.right_inv hx
  have ha : ASDGeometry.normalProjection a = 0 :=
    (original_normal_projection_zero_iff a).mpr ((C.surface_iff a has).mp (hax ▸ haxis))
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp (C.chart.open_source.mem_nhds has)
  let r := ε/2
  have hr : 0 < r := half_pos hε
  have hrs : Metric.closedBall a r ⊆ C.chart.source :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεs
  have hsource : Metric.closedBall a r ⊆ ASDGeometry.uniformizingSource G ν C := by
    intro z hz
    apply hrs
    change dist (ASDGeometry.normalUniformizingCoordinates ν z) a ≤ r
    rw [original_normal_uniformizing_dist_from_axis ν a z ha]
    exact hz
  let χ : ContDiffBump a := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let V := C.chart '' Metric.ball a (r/2)
  have hsmall : Metric.ball a (r/2) ⊆ C.chart.source :=
    (Metric.ball_subset_ball (half_le_self hr.le)).trans (Metric.ball_subset_closedBall.trans hrs)
  have hV : IsOpen V := C.chart.isOpen_image_of_subset_source Metric.isOpen_ball hsmall
  refine ⟨χ,V,χ.contDiff,χ.hasCompactSupport,?_,hV,?_,?_,?_⟩
  · rw [χ.tsupport_eq]
    exact hsource
  · exact ⟨a,Metric.mem_ball_self (half_pos hr),hax⟩
  · intro y hy
    obtain ⟨w,hw,hwy⟩ := hy
    exact hwy ▸ C.chart.map_source (hsmall hw)
  · intro z hz
    obtain ⟨w,hw,hwy⟩ := hz
    have hzU : ASDGeometry.normalUniformizingCoordinates ν z.val ∈ C.chart.source := z.property.1
    have he : ASDGeometry.normalUniformizingCoordinates ν z.val = w :=
      C.chart.injOn hzU (hsmall hw) hwy.symm
    apply χ.one_of_mem_closedBall
    apply Metric.ball_subset_closedBall
    change dist z.val a < r/2
    rw [← original_normal_uniformizing_dist_from_axis ν a z.val ha,he]
    exact hw

#print axioms original_axis_neighborhood_has_cutoff_one_on_every_cover_preimage
run_cmd Lean.logInfo "AGY30:ACTUAL_AXIS_NEIGHBORHOOD_HAS_FULL_AXIS_SMOOTH_COMPACT_CUTOFF_EQUAL_ONE_ON_EVERY_ORIGINAL_NORMAL_COVER_PREIMAGE_OF_SAME_NATIVE_REGION_V_SUBSET_ACTUAL_CHART_TARGET_NOT_ONLY_ONE_CHOSEN_PREIMAGE_NOT_NATIVE_L4_TRANSFER_OR_GLOBAL_SUM_NOT_PASS"
end OriginalAxisCutoffPlateauEveryCoverPreimage


section OriginalCoverLocalizedNativeIntegralUpperBound

set_option maxHeartbeats 1400000 in
theorem original_same_native_integral_le_compact_cover_integral
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (ν : ℕ), 0 < ν →
    ∀ (D : ASDGeometry.MetricData G), ASDGeometry.ConeNormalForm G ν D →
    ∀ (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G D.metric μ →
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement G) (Q : Set (Model 4)),
      IsCompact Q → Q ⊆ ASDGeometry.uniformizingSource G ν (D.normalCharts s) →
      ∃ M : ℝ, 0 < M ∧
      ∀ (F : ASDGeometry.Complement G → ℝ≥0∞), AEMeasurable F μ →
      ∀ (f : Model 4 → ℝ≥0∞),
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s),
          f z.val = F (ASDAdjoint.coverPoint ν (D.normalCharts s) z)) →
        (∀ z ∈ ASDGeometry.uniformizingSource G ν (D.normalCharts s), z ∉ Q → f z = 0) →
        (∫⁻ p in (originalComplementAdaptedChart G (D.normalCharts s) q).target, F p ∂μ) ≤
          ENNReal.ofReal M * (∫⁻ z in Q, f z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν hν D hD μ hμ s q Q hQ hQU
  have hρ := original_cone_volume_density_continuous ν (D.surfaceMetrics s)
  obtain ⟨b,hb⟩ := hQ.bddAbove_image hρ.continuousOn
  let M := max b 0+1
  have hM : 0 < M := by dsimp only [M];positivity
  have hMb (z : Model 4) (hz : z ∈ Q) :
      originalConeVolumeDensity ν (D.surfaceMetrics s) z ≤ M :=
    (hb ⟨z,hz,rfl⟩).trans ((le_max_left b 0).trans (by dsimp only [M];linarith))
  refine ⟨M,hM,?_⟩
  intro F hF f hf hs
  let U := ASDGeometry.uniformizingSource G ν (D.normalCharts s)
  have hU : MeasurableSet U := (ASDGeometry.uniformizingSource_isOpen G ν _).measurableSet
  have hpoint (z : Model 4) (hz : z ∈ U) :
      ENNReal.ofReal (originalConeVolumeDensity ν (D.surfaceMetrics s) z)*f z ≤
        ENNReal.ofReal M * Q.indicator f z := by
    by_cases hq : z ∈ Q
    · rw [Set.indicator_of_mem hq]
      gcongr
      exact hMb z hq
    · rw [hs z hz hq,Set.indicator_of_notMem hq,mul_zero,mul_zero]
  calc
    _ = ∫⁻ z in U, ENNReal.ofReal (originalConeVolumeDensity ν (D.surfaceMetrics s) z)*f z :=
      (original_cover_same_native_weighted_lintegral G ν hν D hD μ hμ s q F hF f hf).symm
    _ ≤ ∫⁻ z in U, ENNReal.ofReal M * Q.indicator f z := setLIntegral_mono' hU hpoint
    _ ≤ ∫⁻ z, ENNReal.ofReal M * Q.indicator f z :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator hQ.measurableSet]

#print axioms original_same_native_integral_le_compact_cover_integral
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_NATIVE_METRIC_VOLUME_INTEGRAL_ON_ACTUAL_ADAPTED_CHART_HAS_FINITE_GEOMETRIC_UPPER_BOUND_BY_COMPACT_FULL_AXIS_COVER_INTEGRAL_FOR_SAME_LOCALIZED_NONNEGATIVE_VALUES_EXACT_NORMAL_COVER_FORMULA_NO_NEW_MEASURE_OR_ASSUMED_L4_TRANSFER_NOT_PASS"
end OriginalCoverLocalizedNativeIntegralUpperBound


section OriginalNativeL4FourthMoment
universe w
variable {P : Type u} [MeasurableSpace P] {V : Type w} [NormedAddCommGroup V]

theorem original_lintegral_norm_fourth_eq_eLpNorm_fourth
    (μ : Measure P) (f : P → V) (hf : AEStronglyMeasurable f μ) :
    (∫⁻ p, ENNReal.ofReal (‖f p‖^4) ∂μ) = eLpNorm f 4 μ ^ 4 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (4 : NNReal)) (by norm_num) hf
  simpa [ENNReal.ofReal_pow,ofReal_norm] using h.symm

theorem original_fourth_moment_bound_controls_same_L4_norm
    (μ : Measure P) (f : P → V) (hf : AEStronglyMeasurable f μ) (C A : ℝ≥0∞)
    (h : (∫⁻ p, ENNReal.ofReal (‖f p‖^4) ∂μ) ≤ C*A^4) :
    eLpNorm f 4 μ ≤ C ^ (1/4 : ℝ)*A := by
  have hc : (C ^ (1/4 : ℝ))^4 = C := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have hs : eLpNorm f 4 μ ^ 4 ≤ (C ^ (1/4 : ℝ)*A)^4 := by
    rw [mul_pow,hc,← original_lintegral_norm_fourth_eq_eLpNorm_fourth μ f hf]
    exact h
  have hs' : eLpNorm f 4 μ ^ (4 : ℝ) ≤ (C ^ (1/4 : ℝ)*A)^(4 : ℝ) := by
    exact Eq.mpr (congrArg₂ (fun X Y : ℝ≥0∞ => X ≤ Y)
      (ENNReal.rpow_natCast (eLpNorm f 4 μ) 4)
      (ENNReal.rpow_natCast (C ^ (1/4 : ℝ)*A) 4)) hs
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 4)).mp hs'

#print axioms original_lintegral_norm_fourth_eq_eLpNorm_fourth
#print axioms original_fourth_moment_bound_controls_same_L4_norm
end OriginalNativeL4FourthMoment

section OriginalActualComplementAdaptedChartTarget

theorem original_complement_adapted_chart_target
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (C : ASDGeometry.AdaptedNormalChart G) (q : ASDGeometry.Complement G) :
    (originalComplementAdaptedChart G C q).target =
      {y : ASDGeometry.Complement G | y.val ∈ C.chart.target} := by
  ext y
  change (y ∈ Set.univ ∧ y.val ∈ C.chart.target) ↔ _
  exact and_iff_right (Set.mem_univ y)

#print axioms original_complement_adapted_chart_target
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_NATIVE_FOURTH_MOMENT_GIVES_EXACT_L4_NORM_AND_ACTUAL_ADAPTED_COMPLEMENT_CHART_TARGET_IS_ORIGINAL_AMBIENT_TARGET_INTERSECT_COMPLEMENT_NO_CHANGED_MEASURE_OR_NORM_NOT_NATIVE_L4_TRANSFER_YET_NOT_PASS"
end OriginalActualComplementAdaptedChartTarget


section SameOriginalRegionalNativeL4FromCover

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2800000 in
theorem same_original_raw_regional_native_L4_le_full_axis_cutoff_L4
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (s : Completion.Surface disk) (q : ASDGeometry.Complement S.completion)
      (p : ℕ) (χ : Model 4 → ℝ), HasCompactSupport χ →
      tsupport χ ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (Ω : Set (ASDGeometry.Complement S.completion)), MeasurableSet Ω →
      Ω ⊆ (originalComplementAdaptedChart S.completion (S.atlas.charts s).chart q).target →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∈ Ω → χ z.val = 1) →
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
      (F : Model 4 → OriginalCoverTensorSpace p),
      AEStronglyMeasurable (fun y => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric y ASDDomains.coefficientBasis (T y)) S.measure →
      AEStronglyMeasurable (fun z => χ z • F z) volume →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
        (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
          (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
            (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
      eLpNorm (fun y => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric y ASDDomains.coefficientBasis (T y)) 4
          (S.measure.restrict Ω) ≤ C * eLpNorm (fun z => χ z • F z) 4 volume := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  classical
  intro s q p χ hc hs
  let Q := tsupport χ
  have hQD : Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.metricData.normalCharts s) := by
    simpa only [hS.atlasReduction.1 s] using hs
  have hupper := original_same_native_integral_le_compact_cover_integral S.completion ν hS.metric.1
    S.metricData hS.metric.2.1 S.measure hS.volume s q Q hc hQD
  rw [← hS.atlasReduction.1 s] at hupper
  obtain ⟨A,hA,hAb⟩ := hupper
  obtain ⟨B,hB,hBb⟩ := same_original_raw_native_CFC_norm_le_cover_norm_on_compact S hS s p Q hc
  let C := ENNReal.ofReal A * ENNReal.ofReal B ^ 4
  have hBp : ENNReal.ofReal B ^ 4 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBp
  refine ⟨C ^ (1/4 : ℝ),ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC,?_⟩
  intro Ω hΩ hΩtarget hplateau T F hT hcut hF
  let R := fun y => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric y ASDDomains.coefficientBasis (T y)
  let G := fun z => χ z • F z
  let N := Ω.indicator (fun y => ENNReal.ofReal (‖R y‖^4))
  have hN : AEMeasurable N S.measure :=
    (hT.norm.aemeasurable.pow_const 4).ennreal_ofReal.indicator hΩ
  let f : Model 4 → ℝ≥0∞ := fun z =>
    if hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart
    then N (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩) else 0
  have hf (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart) :
      f z.val = N (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) := by
    simp only [f,dif_pos z.property]
  have hsupport (z : Model 4)
      (hzU : z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)
      (hzQ : z ∉ Q) : f z = 0 := by
    by_cases hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart
    · have hnot : ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ ∉ Ω := by
        intro hmem
        have hone := hplateau ⟨z,hz⟩ hmem
        have hn : χ z ≠ 0 := by rw [hone];exact one_ne_zero
        exact hzQ (subset_closure hn)
      simp only [f,dif_pos hz,N,Set.indicator_of_notMem hnot]
    · simp only [f,dif_neg hz]
  have hpoint (z : Model 4) (hzQ : z ∈ Q) :
      f z ≤ ENNReal.ofReal B ^ 4 * ENNReal.ofReal (‖G z‖^4) := by
    by_cases hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart
    · by_cases hm : ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩ ∈ Ω
      · have hone := hplateau ⟨z,hz⟩ hm
        have hnorm : ‖R (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨z,hz⟩)‖ ≤ B*‖G z‖ := by
          simpa only [G,hone,one_smul] using hBb T F hF ⟨z,hz⟩ hzQ
        have hp := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
        simp only [f,dif_pos hz,N,Set.indicator_of_mem hm]
        apply (ENNReal.ofReal_le_ofReal hp).trans_eq
        rw [mul_pow,ENNReal.ofReal_mul (pow_nonneg hB.le 4),ENNReal.ofReal_pow hB.le]
      · simp only [f,dif_pos hz,N,Set.indicator_of_notMem hm,zero_le]
    · simp only [f,dif_neg hz,zero_le]
  have hi : (∫⁻ y in Ω, ENNReal.ofReal (‖R y‖^4) ∂S.measure) =
      ∫⁻ y in (originalComplementAdaptedChart S.completion (S.atlas.charts s).chart q).target,
        N y ∂S.measure := by
    change _ = ∫⁻ y in _, Ω.indicator (fun y => ENNReal.ofReal (‖R y‖^4)) y ∂S.measure
    rw [lintegral_indicator hΩ,Measure.restrict_restrict hΩ,Set.inter_eq_left.mpr hΩtarget]
  have hb : (∫⁻ y in Ω, ENNReal.ofReal (‖R y‖^4) ∂S.measure) ≤ C * eLpNorm G 4 volume ^ 4 := by
    calc
      _ = ∫⁻ y in (originalComplementAdaptedChart S.completion (S.atlas.charts s).chart q).target,
          N y ∂S.measure := hi
      _ ≤ ENNReal.ofReal A * (∫⁻ z in Q, f z) := hAb N hN f hf hsupport
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal B ^ 4 * (∫⁻ z in Q, ENNReal.ofReal (‖G z‖^4))) := by
        gcongr
        exact (setLIntegral_mono' hc.measurableSet hpoint).trans_eq
          (lintegral_const_mul' _ _ hBp)
      _ ≤ ENNReal.ofReal A * (ENNReal.ofReal B ^ 4 * (∫⁻ z, ENNReal.ofReal (‖G z‖^4))) := by
        gcongr
        exact Measure.restrict_le_self
      _ = _ := by
        rw [original_lintegral_norm_fourth_eq_eLpNorm_fourth volume G hcut]
        exact (mul_assoc _ _ _).symm
  exact original_fourth_moment_bound_controls_same_L4_norm (S.measure.restrict Ω) R
    (hT.mono_measure Measure.restrict_le_self) C (eLpNorm G 4 volume) hb

#print axioms same_original_raw_regional_native_L4_le_full_axis_cutoff_L4
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_NATIVE_CFC_L4_ON_REGION_HAS_FINITE_GEOMETRIC_BOUND_BY_SAME_FULL_AXIS_CUTOFF_L4_USING_LITERAL_ORIGINAL_METRIC_VOLUME_AND_EVERY_PREIMAGE_PLATEAU_NO_CHANGED_DENSITY_OR_NORM_NOT_GLOBAL_NATIVE_H1_L4_OR_SCALAR_INVERSE_NOT_PASS"
end SameOriginalRegionalNativeL4FromCover


section SameOriginalAxisNativeCoreL4Neighborhood

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2200000 in
theorem same_original_raw_axis_point_has_uniform_native_core_L4_neighborhood
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ) (s : Completion.Surface disk),
      ∃ (V : Set (Completion.Ambient disk)) (C : ℝ≥0∞),
        IsOpen V ∧ Completion.surfaceMap disk s ∈ V ∧ C ≠ ⊤ ∧
        ∀ (k : ℕ), 1 ≤ k →
        ∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint degree k,
          eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (a.val.val q)) 4
              (S.measure.restrict {q : ASDGeometry.Complement S.completion | q.val ∈ V}) ≤
            C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
              S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k a‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree s
  obtain ⟨χ,V,hχ,hc,hs,hV,hx,hVtarget,hone⟩ :=
    original_axis_neighborhood_has_cutoff_one_on_every_cover_preimage S.completion ν
      (S.atlas.charts s).chart (Completion.surfaceMap disk s) (S.atlas.covers_surface s) ⟨s,rfl⟩
  obtain ⟨A,hA,hAb⟩ := same_original_raw_regional_native_L4_le_full_axis_cutoff_L4
    S hS s q0 degree χ hc hs
  obtain ⟨B,hB,hBb⟩ := same_original_raw_core_full_axis_cutoff_L4_by_actual_full_jet_norm
    S hS s q0 degree χ hχ hc hs
  refine ⟨V,A*B,hV,hx,ENNReal.mul_ne_top hA hB,?_⟩
  intro k hk a
  let Ω : Set (ASDGeometry.Complement S.completion) := {q | q.val ∈ V}
  have hΩ : MeasurableSet Ω := by
    letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
    have hopen : IsOpen Ω := hV.preimage continuous_subtype_val
    exact hopen.measurableSet
  have hΩtarget : Ω ⊆ (originalComplementAdaptedChart S.completion (S.atlas.charts s).chart q0).target := by
    rw [original_complement_adapted_chart_target]
    exact fun q hq => hVtarget hq
  obtain ⟨F,hFs,hF,hdeck⟩ := a.property s
  have hm0 : AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0) S.measure :=
    (a.val.property.2 (0 : Fin (k+1))).aestronglyMeasurable
  have he0 := original_smooth_native_jet_readout_is_actual_weighted_jet S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 0
  have hm : AEStronglyMeasurable (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (a.val.val q)) S.measure :=
    he0.symm ▸ hm0
  have hcut : AEStronglyMeasurable (fun z => χ z • F z) volume :=
    (original_model_four_supported_scalar_product_smooth _ (S.atlas.charts s).uniformizing_open
      χ hχ hs F hFs).continuous.aestronglyMeasurable
  have hfirst := hAb Ω hΩ hΩtarget (fun z hz => hone z hz) a.val.val F hm hcut hF
  have hsecond := hBb k hk a F hFs hF
  calc
    _ ≤ A*eLpNorm (fun z => χ z • F z) 4 volume := hfirst
    _ ≤ A*(B*ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k a‖) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

#print axioms same_original_raw_axis_point_has_uniform_native_core_L4_neighborhood
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_EVERY_ACTUAL_AXIS_POINT_HAS_NATIVE_AMBIENT_OPEN_NEIGHBORHOOD_WITH_UNIFORM_ORIGINAL_CFC_L4_BOUND_BY_SAME_ACTUAL_CORE_FULL_JET_NORM_ALL_ORDERS_AT_LEAST_ONE_ALL_TENSOR_RANKS_LIFTS_AND_AES_SUPPLIED_FROM_ACTUAL_CORE_NOT_ASSUMED_SOBLEV_EMBEDDING_NOT_GLOBAL_BODY_END_SUM_NOT_PASS"
end SameOriginalAxisNativeCoreL4Neighborhood


section OriginalActualRegularChartCutoffH1L4

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2600000 in
theorem original_actual_regular_chart_cutoff_L4_by_same_first_jet_L2
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r : ℕ} (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (a : ASDGeometry.Complement G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (p : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ AdjointTensorChartReadout.chartDomain E J a →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      eLpNorm (fun z => χ z • AdjointTensorChartReadout.localReadout E J g a bF T z) 4 volume ≤
        C * ∑ j : Fin 2, eLpNorm (originalActualTensorJetChartFamily E J g A D a bF p T hT j.val)
          2 (volume.restrict (tsupport χ)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r g A D a bF p χ hχ hc hs
  let U := AdjointTensorChartReadout.chartDomain E J a
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  let R := originalActualTensorChartDerivativeRecovery E J g A D a bF p
  obtain ⟨L,hL,hLb⟩ := original_compact_cutoff_full_fderiv_bound_from_same_recovery U R
    (original_actual_tensor_chart_derivative_recovery_smooth E J g A D a bF p).continuousOn
    χ hχ (tsupport χ) hc hs
  obtain ⟨B,hB,hBb⟩ := original_four_dimensional_compact_H1_L4_bound
    (F := EuclideanSpace ℝ (TensorHSReadout.Index 4 r p))
  refine ⟨B*ENNReal.ofReal L,ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top,?_⟩
  intro T hT
  let f := originalActualTensorJetChartFamily E J g A D a bF p T hT
  let F0 := AdjointTensorChartReadout.localReadout E J g a bF T
  have hF0 : ContDiffOn ℝ ∞ F0 U := AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT
  let Z := fun z => χ z • F0 z
  have hZ : ContDiff ℝ ∞ Z := original_model_four_supported_scalar_product_smooth U hU χ hχ hs F0 hF0
  have hZc : HasCompactSupport Z := hc.smul_right
  have hDiff (z : Model 4) (hz : z ∈ tsupport χ) : DifferentiableAt ℝ F0 z :=
    ((hF0 z (hs hz)).contDiffAt (hU.mem_nhds (hs hz))).differentiableAt (by simp)
  have hEq (z : Model 4) (hz : z ∈ tsupport χ) : fderiv ℝ F0 z = R z (f 1 z,F0 z) := by
    change fderiv ℝ (AdjointTensorChartReadout.localReadout E J g a bF T) z =
      R z (AdjointTensorChartReadout.localReadout E J g a bF
        (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT 1) z,F0 z)
    rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
    exact original_actual_tensor_chart_derivative_recovery_value E J g A D a bF p T hT z (hs hz)
  have hb : ∀ᵐ z ∂volume.restrict (tsupport χ),
      ‖fderiv ℝ Z z‖ ≤ L*∑ j : Fin 2, ‖f j.val z‖ := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with z hz
    simp only [Fin.sum_univ_two]
    change ‖fderiv ℝ (fun y => χ y • F0 y) z‖ ≤ L*(‖F0 z‖+‖f 1 z‖)
    exact hLb F0 (f 1) hDiff hEq z hz
  have hfm (j : Fin 2) : AEStronglyMeasurable (f j.val) (volume.restrict (tsupport χ)) :=
    ((original_actual_tensor_jet_chart_family_smooth E J g A D a bF p T hT j.val).continuousOn.mono hs).aestronglyMeasurable hc.measurableSet
  have hdm : AEStronglyMeasurable (fderiv ℝ Z) (volume.restrict (tsupport χ)) :=
    (hZ.continuous_fderiv (by simp)).aestronglyMeasurable
  have hL2 := original_graded_pointwise_bound_supplies_L2_estimate
    (volume.restrict (tsupport χ)) (OriginalTensorJetReadoutSpace r p) 1 f hfm (fderiv ℝ Z) hdm L hb
  have hsupport : Function.support (fderiv ℝ Z) ⊆ tsupport χ := by
    have h0 : Function.support (fderiv ℝ Z) ⊆ tsupport (fderiv ℝ Z) := subset_closure
    exact h0.trans ((tsupport_fderiv_subset ℝ).trans (tsupport_smul_subset_left χ F0))
  have hdf : eLpNorm (fderiv ℝ Z) 2 volume =
      eLpNorm (fderiv ℝ Z) 2 (volume.restrict (tsupport χ)) := by
    rw [eLpNorm_restrict_eq_of_support_subset
      (hZ.continuous_fderiv (by simp)).aestronglyMeasurable hsupport]
  calc
    _ ≤ B*eLpNorm (fderiv ℝ Z) 2 volume := hBb Z hZ hZc
    _ = B*eLpNorm (fderiv ℝ Z) 2 (volume.restrict (tsupport χ)) := congrArg (fun x => B*x) hdf
    _ ≤ B*(ENNReal.ofReal L*∑ j : Fin 2, eLpNorm (f j.val) 2 (volume.restrict (tsupport χ))) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

#print axioms original_actual_regular_chart_cutoff_L4_by_same_first_jet_L2
run_cmd Lean.logInfo "AGY30:ACTUAL_REGULAR_NATIVE_TENSOR_CHART_CUTOFF_L4_HAS_UNIFORM_GEOMETRIC_BOUND_BY_SAME_ACTUAL_ZERO_AND_FIRST_COVARIANT_CHART_JET_L2_USING_SAME_ORIGINAL_DERIVATIVE_RECOVERY_NO_ASSUMED_NATIVE_SOBOLEV_EMBEDDING_NOT_GLOBAL_NATIVE_L4_OR_BODY_END_SUM_NOT_PASS"
end OriginalActualRegularChartCutoffH1L4


section OriginalCompactDensityUpperMeasure

theorem original_compact_density_upper_measure_bound
    (U Q : Set (Model 4)) (hQ : IsCompact Q) (hs : Q ⊆ U)
    (ρ : Model 4 → ℝ) (hρ : ContinuousOn ρ Q) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (LocalWeightedMatrixIBP.localWeightedVolume U ρ).restrict Q ≤
        C • (volume : Measure (Model 4)).restrict Q := by
  obtain ⟨b,hb⟩ := hQ.bddAbove_image hρ
  let M := max b 0+1
  refine ⟨ENNReal.ofReal M,ENNReal.ofReal_ne_top,?_⟩
  rw [LocalWeightedMatrixIBP.localWeightedVolume,MeasureTheory.restrict_withDensity hQ.measurableSet,
    Measure.restrict_restrict_of_subset hs,← MeasureTheory.withDensity_const]
  apply MeasureTheory.withDensity_mono
  filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
  apply ENNReal.ofReal_le_ofReal
  exact (hb ⟨z,hz,rfl⟩).trans ((le_max_left b 0).trans (by dsimp only [M];linarith))

#print axioms original_compact_density_upper_measure_bound
run_cmd Lean.logInfo "AGY30:ORIGINAL_LOCAL_WEIGHTED_VOLUME_RESTRICTED_TO_COMPACT_CHART_HAS_FINITE_GEOMETRIC_UPPER_BOUND_BY_SAME_LEBESGUE_MEASURE_CONSTANT_BEFORE_READOUT_NOT_CHANGED_METRIC_DENSITY_NOT_PASS"
end OriginalCompactDensityUpperMeasure


section OriginalActualRegularNativeL4Transport

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2800000 in
theorem original_actual_regular_native_L4_by_same_chart_cutoff
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {r s : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ →
    ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (b : Module.Basis (Fin s) ℝ ASDAdjoint.AdjointModel)
      (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ AdjointTensorChartReadout.chartDomain E J a →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (Ω : Set (ASDGeometry.Complement G)), MeasurableSet Ω →
      Ω ⊆ (extChartAt (𝓡 4) a).source →
      (∀ q ∈ Ω, χ ((extChartAt (𝓡 4) a) q) = 1) →
    ∀ (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)‖) (μ.restrict Ω) →
      eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)‖) 4 (μ.restrict Ω) ≤
        C * eLpNorm (fun z => χ z • AdjointTensorChartReadout.localReadout E J g a bF T z) 4 volume := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro r s g a μ hμ bF b χ hχ hc hs
  let U := AdjointTensorChartReadout.chartDomain E J a
  let Q := tsupport χ
  let e := extChartAt (𝓡 4) a
  let D := e.source ∩ e ⁻¹' U
  let N := LocalWeightedMatrixIBP.localWeightedVolume U (AdjointCoordinateDensity.density G g a)
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hUt : U ⊆ e.target := fun _ hz => hz.1
  obtain ⟨B,hB,hBμ⟩ := original_compact_density_upper_measure_bound U Q hc hs
    (AdjointCoordinateDensity.density G g a)
    ((AdjointCoordinateDensity.density_contDiffOn g a).continuousOn.mono (fun z hz => (hs hz).1))
  refine ⟨B ^ (1/4 : ℝ),ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB,?_⟩
  intro Ω hΩ hΩsource hplateau p T hT hNative
  classical
  let F := AdjointTensorChartReadout.localReadout E J g a bF T
  let f := fun z => χ z • F z
  let H := fun q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)‖
  let h := Ω.indicator H
  have hDm : MeasurableSet D :=
    ((continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) hU).measurableSet
  have he : AEMeasurable e (μ.restrict D) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  have hm : Measure.map e (μ.restrict D) = N :=
    MetricVolumeChartRestriction.metricVolume_map_restrict_open g a μ hμ U hU hUt
  have hfvol : AEStronglyMeasurable f volume :=
    (original_model_four_supported_scalar_product_smooth U hU χ hχ hs F
      (AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT)).continuous.aestronglyMeasurable
  have hf : AEStronglyMeasurable f N :=
    AEStronglyMeasurable.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _) hfvol.restrict
  have hfmap : AEStronglyMeasurable f (Measure.map e (μ.restrict D)) := by rw [hm];exact hf
  have hcomp : AEStronglyMeasurable (f ∘ e) (μ.restrict D) := hfmap.comp_aemeasurable he
  have hh : AEStronglyMeasurable h μ := (aestronglyMeasurable_indicator_iff hΩ).2 hNative
  have hΩD : Ω ⊆ D := by
    intro q hq
    have hzQ : e q ∈ Q := subset_closure (by
      change χ (e q) ≠ 0
      rw [hplateau q hq]
      exact one_ne_zero)
    exact ⟨hΩsource hq,hs hzQ⟩
  have hhsupp : Function.support h ⊆ D := by
    intro q hq
    apply hΩD
    by_contra hn
    exact hq (Set.indicator_of_notMem hn H)
  have hbound : ∀ᵐ q ∂μ.restrict D, ‖h q‖ ≤ ‖(f ∘ e) q‖ := by
    filter_upwards [ae_restrict_mem hDm] with q hq
    by_cases hqΩ : q ∈ Ω
    · have hn := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF b T (e q) hq.2
      change ‖F (e q)‖ = H (e.symm (e q)) at hn
      have hn' : ‖F (e q)‖ = H q := hn.trans (congrArg H (e.left_inv hq.1))
      have hH : 0 ≤ H q := norm_nonneg _
      have hone : χ (e q) = 1 := hplateau q hqΩ
      simpa only [h,Set.indicator_of_mem hqΩ,Real.norm_eq_abs,abs_of_nonneg hH,
        Function.comp_apply,f,hone,one_smul] using hn'.symm.le
    · simp only [h,Set.indicator_of_notMem hqΩ,norm_zero]
      exact norm_nonneg _
  have hfsupp : Function.support f ⊆ Q := by
    have h0 : Function.support f ⊆ tsupport f := subset_closure
    exact h0.trans (tsupport_smul_subset_left χ F)
  have hLeb : eLpNorm f 4 (N.restrict Q) ≤
      B ^ (1/4 : ℝ) * eLpNorm f 4 ((volume : Measure (Model 4)).restrict Q) := by
    convert eLpNorm_le_of_measure_le_smul hBμ (f := f) (p := 4) using 1 <;> norm_num
  calc
    _ = eLpNorm h 4 μ := (eLpNorm_indicator_eq_eLpNorm_restrict hΩ).symm
    _ = eLpNorm h 4 (μ.restrict D) := by rw [eLpNorm_restrict_eq_of_support_subset hh hhsupp]
    _ ≤ eLpNorm (f ∘ e) 4 (μ.restrict D) := eLpNorm_mono_ae hh.restrict hbound
    _ = eLpNorm f 4 N := by
      rw [← hm]
      exact (eLpNorm_map_measure hfmap he).symm
    _ = eLpNorm f 4 (N.restrict Q) := by rw [eLpNorm_restrict_eq_of_support_subset hf hfsupp]
    _ ≤ B ^ (1/4 : ℝ) * eLpNorm f 4 ((volume : Measure (Model 4)).restrict Q) := hLeb
    _ ≤ B ^ (1/4 : ℝ) * eLpNorm f 4 volume := by
      gcongr
      exact Measure.restrict_le_self

#print axioms original_actual_regular_native_L4_by_same_chart_cutoff
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_NATIVE_REGULAR_REGION_CFC_NORM_L4_HAS_FINITE_BOUND_BY_SAME_ACTUAL_CHART_CUTOFF_L4_THROUGH_ORIGINAL_METRIC_VOLUME_MAP_AND_COMPACT_DENSITY_UPPER_BOUND_NO_VECTOR_AES_INFERRED_FROM_NORM_TRANSPORT_NOT_GLOBAL_NATIVE_H1_L4_NOT_PASS"
end OriginalActualRegularNativeL4Transport


section OriginalActualRegularRegionalNativeH1L4

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2800000 in
theorem original_actual_regular_region_L4_by_same_regional_native_H1
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {r s : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ →
    ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (b : Module.Basis (Fin s) ℝ ASDAdjoint.AdjointModel)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (p : ℕ) (χ : Model 4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ AdjointTensorChartReadout.chartDomain E J a →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (Ω0 Ω1 : Set (ASDGeometry.Complement G)), MeasurableSet Ω0 → MeasurableSet Ω1 →
      Ω0 ⊆ (extChartAt (𝓡 4) a).source →
      (∀ q ∈ Ω0, χ ((extChartAt (𝓡 4) a) q) = 1) →
      (∀ z ∈ tsupport χ, (extChartAt (𝓡 4) a).symm z ∈ Ω1) →
    ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ j : Fin 2, AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b
          (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val q)‖) (μ.restrict Ω1)) →
      eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)‖) 4 (μ.restrict Ω0) ≤
        C * ∑ j : Fin 2, eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
          (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b
            (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val q)‖) 2 (μ.restrict Ω1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r s g a μ hμ bF b A D p χ hχ hc hs
  obtain ⟨C0,hC0,hC0b⟩ := original_actual_regular_native_L4_by_same_chart_cutoff
    E J g a μ hμ bF b χ hχ hc hs
  obtain ⟨C1,hC1,hC1b⟩ := original_actual_regular_chart_cutoff_L4_by_same_first_jet_L2
    E J g A D a bF p χ hχ hc hs
  obtain ⟨M,hM,hMb⟩ := original_actual_compact_chart_L2_by_regional_native_scalar_norm
    E J g a μ hμ bF b (tsupport χ) hc hs
  refine ⟨C0*C1*M,ENNReal.mul_ne_top (ENNReal.mul_ne_top hC0 hC1) hM,?_⟩
  intro Ω0 Ω1 hΩ0 hΩ1 hsource hplateau hFoot T hT hNative
  let e := extChartAt (𝓡 4) a
  have hsub : Ω0 ⊆ Ω1 := by
    intro q hq
    have hz : e q ∈ tsupport χ := subset_closure (by
      change χ (e q) ≠ 0
      rw [hplateau q hq]
      exact one_ne_zero)
    have ht := hFoot (e q) hz
    change e.symm (e q) ∈ Ω1 at ht
    simpa only [e.left_inv (hsource hq)] using ht
  have hN0 : AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)‖) (μ.restrict Ω0) := by
    have h0 := (hNative (0 : Fin 2)).mono_measure (Measure.restrict_mono_set μ hsub)
    change AEStronglyMeasurable (fun q => ‖CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)‖) (μ.restrict Ω0) at h0
    exact h0
  let L := fun j : Fin 2 => eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val q)‖) 2 (μ.restrict Ω1)
  have hj (j : Fin 2) : eLpNorm (originalActualTensorJetChartFamily E J g A D a bF p T hT j.val)
      2 (volume.restrict (tsupport χ)) ≤ M*L j :=
    hMb Ω1 hΩ1 hFoot (CovariantSobolev.tensorRank p j.val)
      (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT j.val)
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT j.val) (hNative j)
  calc
    _ ≤ C0*eLpNorm (fun z => χ z • AdjointTensorChartReadout.localReadout E J g a bF T z) 4 volume :=
      hC0b Ω0 hΩ0 hsource hplateau p T hT hN0
    _ ≤ C0*(C1*∑ j : Fin 2, eLpNorm (originalActualTensorJetChartFamily E J g A D a bF p T hT j.val)
        2 (volume.restrict (tsupport χ))) := by gcongr;exact hC1b T hT
    _ ≤ C0*(C1*∑ j : Fin 2, M*L j) := by gcongr with j;exact hj j
    _ = _ := by rw [← Finset.mul_sum];ac_rfl

#print axioms original_actual_regular_region_L4_by_same_regional_native_H1
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_REGULAR_NATIVE_REGION_L4_IS_UNIFORMLY_CONTROLLED_BY_SAME_ZERO_FIRST_COVARIANT_JET_SCALAR_NORM_L2_ON_ACTUAL_SUPPORT_FOOTPRINT_REGION_CONSTANT_BEFORE_REGIONS_AND_TENSOR_READY_FOR_COMPACT_BODY_AND_END_SLAB_SUM_NO_ASSUMED_GLOBAL_EMBEDDING_NOT_PASS"
end OriginalActualRegularRegionalNativeH1L4


section SameOriginalRegularNativeCoreL4Neighborhood

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
theorem same_original_raw_regular_point_has_uniform_native_core_L4_neighborhood
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (degree : ℕ) (a : ASDGeometry.Complement S.completion),
      ∃ (V : Set (ASDGeometry.Complement S.completion)) (C : ℝ≥0∞),
        IsOpen V ∧ a ∈ V ∧ C ≠ ⊤ ∧
        ∀ (k : ℕ), 1 ≤ k →
        ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint degree k,
          eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (c.val.val q)) 4
              (S.measure.restrict V) ≤
            C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
              S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  intro degree a
  obtain ⟨χ,V,hχ,hc,hs,hFoot,hV,ha,hVall,hVsource,hplateau⟩ :=
    original_regular_point_has_chart_cutoff_inside_native_open S.bundle S.adjoint a Set.univ isOpen_univ (Set.mem_univ a)
  let bF := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  obtain ⟨C,hC,hCb⟩ := original_actual_regular_region_L4_by_same_regional_native_H1
    S.bundle S.adjoint S.metricData.metric a S.measure hS.volume bF ASDDomains.coefficientBasis
      S.reference.val.val S.nativeAdjoint degree χ hχ hc hs
  refine ⟨V,C*2,hV,ha,ENNReal.mul_ne_top hC (by norm_num),?_⟩
  intro k hk c
  let Rj := fun j : ℕ => fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 j q)
  have hMj (j : Fin 2) : AEStronglyMeasurable (Rj j.val) S.measure := by
    let j' : Fin (k+1) := ⟨j.val,Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ j.isLt) hk)⟩
    have hm := (c.val.property.2 j').aestronglyMeasurable
    have he := original_smooth_native_jet_readout_is_actual_weighted_jet S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 j.val
    rw [show Rj j.val = _ from he]
    exact hm
  have hNative (j : Fin 2) : AEStronglyMeasurable (fun q => ‖Rj j.val q‖)
      (S.measure.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact (hMj j).norm
  let N := ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint degree k c‖
  have hj (j : Fin 2) : eLpNorm (fun q => ‖Rj j.val q‖) 2 (S.measure.restrict Set.univ) ≤ N := by
    rw [Measure.restrict_univ,eLpNorm_norm _ (hMj j)]
    let j' : Fin (k+1) := ⟨j.val,Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ j.isLt) hk)⟩
    exact original_core_native_jet_L2_le_actual_full_jet_norm S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint degree k c j'
  have hsum : (∑ j : Fin 2, eLpNorm (fun q => ‖Rj j.val q‖) 2 (S.measure.restrict Set.univ)) ≤ 2*N := by
    calc
      _ ≤ ∑ _j : Fin 2, N := Finset.sum_le_sum (fun j _ => hj j)
      _ = _ := by simp [Fin.sum_univ_two,two_mul]
  have hm0 : AEStronglyMeasurable (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (c.val.val q)) S.measure := by
    have h0 := hMj (0 : Fin 2)
    change AEStronglyMeasurable (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (c.val.val q)) S.measure at h0
    exact h0
  have hb := hCb V Set.univ hV.measurableSet MeasurableSet.univ hVsource hplateau hFoot
    c.val.val c.val.property.1 hNative
  calc
    _ = eLpNorm (fun q => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (c.val.val q)‖) 4
          (S.measure.restrict V) := (eLpNorm_norm _ hm0.restrict).symm
    _ ≤ C*∑ j : Fin 2, eLpNorm (fun q => ‖Rj j.val q‖) 2 (S.measure.restrict Set.univ) := hb
    _ ≤ C*(2*N) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

#print axioms same_original_raw_regular_point_has_uniform_native_core_L4_neighborhood
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_EVERY_REGULAR_NATIVE_POINT_HAS_OPEN_NEIGHBORHOOD_WITH_UNIFORM_ORIGINAL_CFC_L4_BOUND_BY_SAME_ACTUAL_CORE_FULL_JET_NORM_ALL_ORDERS_AT_LEAST_ONE_ALL_TENSOR_RANKS_ACTUAL_JET_AES_AND_L2_COMPONENTS_SUPPLIED_NOT_GLOBAL_BODY_END_SUM_NOT_PASS"
end SameOriginalRegularNativeCoreL4Neighborhood


section OriginalFiniteRegionalL4Cover
universe w z
variable {P : Type u} [MeasurableSpace P] {F : Type w} [NormedAddCommGroup F]
  {ι : Type z}

theorem original_finite_regional_L4_bound_by_same_norm
    (μ : Measure P) (f : P → F) (hf : AEStronglyMeasurable f μ)
    (t : Finset ι) (V : ι → Set P) (B : Set P)
    (hcover : B ⊆ ⋃ i ∈ t, V i) (C : ι → ℝ≥0∞) (N : ℝ≥0∞)
    (hb : ∀ i ∈ t, eLpNorm f 4 (μ.restrict (V i)) ≤ C i*N) :
    eLpNorm f 4 (μ.restrict B) ≤ (∑ i ∈ t, C i^4) ^ (1/4 : ℝ)*N := by
  classical
  let g := fun q => ENNReal.ofReal (‖f q‖^4)
  have hu : ∀ s : Finset ι, (∫⁻ q in ⋃ i ∈ s, V i, g q ∂μ) ≤
      ∑ i ∈ s, ∫⁻ q in V i, g q ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have he : (⋃ j ∈ insert i s, V j) = V i ∪ ⋃ j ∈ s, V j := by
        ext q
        simp only [Set.mem_iUnion,Finset.mem_insert,Set.mem_union]
        aesop
      rw [he,Finset.sum_insert hi]
      exact (lintegral_union_le g _ _).trans (add_le_add le_rfl ih)
  apply original_fourth_moment_bound_controls_same_L4_norm (μ.restrict B) f hf.restrict
  calc
    _ ≤ ∫⁻ q in ⋃ i ∈ t, V i, g q ∂μ := lintegral_mono_set hcover
    _ ≤ ∑ i ∈ t, ∫⁻ q in V i, g q ∂μ := hu t
    _ = ∑ i ∈ t, eLpNorm f 4 (μ.restrict (V i))^4 := by
      apply Finset.sum_congr rfl
      intro i hi
      exact original_lintegral_norm_fourth_eq_eLpNorm_fourth _ f hf.restrict
    _ ≤ ∑ i ∈ t, (C i*N)^4 := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_left' (hb i hi) 4
    _ = (∑ i ∈ t, C i^4)*N^4 := by simp only [mul_pow,Finset.sum_mul]

#print axioms original_finite_regional_L4_bound_by_same_norm
end OriginalFiniteRegionalL4Cover

section SameOriginalActualCompactAmbientCoreL4

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 2800000 in
theorem same_original_raw_actual_compact_ambient_core_L4_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (q0 : ASDGeometry.Complement S.completion) (degree : ℕ)
      (B : Set (Completion.Ambient disk)), IsCompact B →
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (k : ℕ), 1 ≤ k →
      ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint degree k,
        eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
          ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (c.val.val q)) 4
            (S.measure.restrict {q : ASDGeometry.Complement S.completion | q.val ∈ B}) ≤
          C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
            S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro q0 degree B hB
  classical
  have hlocal : ∀ x : B, ∃ (V : Set (Completion.Ambient disk)) (C : ℝ≥0∞),
      IsOpen V ∧ x.val ∈ V ∧ C ≠ ⊤ ∧
        ∀ (k : ℕ), 1 ≤ k →
        ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint degree k,
          eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (c.val.val q)) 4
              (S.measure.restrict {q : ASDGeometry.Complement S.completion | q.val ∈ V}) ≤
            C * ENNReal.ofReal ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas
              S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k c‖ := by
    intro x
    by_cases haxis : x.val ∈ Set.range (Completion.surfaceMap disk)
    · obtain ⟨s,hs⟩ := haxis
      obtain ⟨V,C,hV,hx,hC,hb⟩ :=
        same_original_raw_axis_point_has_uniform_native_core_L4_neighborhood S hS q0 degree s
      exact ⟨V,C,hV,hs ▸ hx,hC,hb⟩
    · let a : ASDGeometry.Complement S.completion := ⟨x.val,haxis⟩
      obtain ⟨V,C,hV,ha,hC,hb⟩ :=
        same_original_raw_regular_point_has_uniform_native_core_L4_neighborhood S hS degree a
      let W : Set (Completion.Ambient disk) := Subtype.val '' V
      have hW : IsOpen W :=
        S.completion.complementOpen.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV
      have hpre : {q : ASDGeometry.Complement S.completion | q.val ∈ W} = V := by
        ext q
        constructor
        · rintro ⟨y,hy,hyq⟩
          exact (Subtype.ext hyq : y=q) ▸ hy
        · intro hq
          exact ⟨q,hq,rfl⟩
      refine ⟨W,C,hW,⟨a,ha,rfl⟩,hC,?_⟩
      rw [hpre]
      exact hb
  choose V C hV hx hC hb using hlocal
  have hcover : B ⊆ ⋃ x : B, V x := by
    intro x hxB
    exact Set.mem_iUnion.mpr ⟨⟨x,hxB⟩,hx ⟨x,hxB⟩⟩
  obtain ⟨t,ht⟩ := hB.elim_finite_subcover V hV hcover
  refine ⟨(∑ x ∈ t, C x^4) ^ (1/4 : ℝ),
    ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.sum_ne_top.mpr (fun x hx => ENNReal.pow_ne_top (hC x))),?_⟩
  intro k hk c
  have hm0 : AEStronglyMeasurable
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) c.val.val 0) S.measure :=
    (c.val.property.2 (0 : Fin (k+1))).aestronglyMeasurable
  have he0 := original_smooth_native_jet_readout_is_actual_weighted_jet S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint c.val.val c.val.property.1 0
  have hm : AEStronglyMeasurable (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (c.val.val q)) S.measure :=
    he0.symm ▸ hm0
  apply original_finite_regional_L4_bound_by_same_norm S.measure _ hm t
    (fun x => {q : ASDGeometry.Complement S.completion | q.val ∈ V x}) _ _ C _
      (fun x hx => hb x k hk c)
  intro q hq
  obtain ⟨x,hxV⟩ := Set.mem_iUnion.mp (ht hq)
  obtain ⟨hxt,hqV⟩ := Set.mem_iUnion.mp hxV
  exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hxt,hqV⟩⟩

#print axioms same_original_raw_actual_compact_ambient_core_L4_bound
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_COMPACT_AMBIENT_REGION_INCLUDING_AXIS_HAS_UNIFORM_NATIVE_CFC_L4_BOUND_BY_SAME_CORE_FULL_JET_NORM_ALL_RANKS_ALL_K_AT_LEAST_ONE_FINITE_COVER_FOURTH_MOMENT_ORIGINAL_MEASURE_NOT_GLOBAL_TWO_END_SUM_NOT_PASS"
end SameOriginalActualCompactAmbientCoreL4


end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
