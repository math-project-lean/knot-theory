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

section OriginalModelTensorCovariantCancellation

set_option maxHeartbeats 600000 in
theorem original_model_tensor_derivative_evaluation (p : ℕ)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (Y : Fin p → Model 4 → Model 4) (z x : Model 4)
    (hF : DifferentiableAt ℝ F z) (hY : ∀ i, DifferentiableAt ℝ (Y i) z) :
    fderiv ℝ (fun w => F w (fun i => Y i w)) z x =
      (fderiv ℝ F z x) (fun i => Y i z) +
        ∑ i : Fin p, F z (Function.update (fun j => Y j z) i (fderiv ℝ (Y i) z x)) := by
  have hd := (hF.hasFDerivAt.continuousMultilinearMap_apply (fun i => (hY i).hasFDerivAt)).fderiv
  rw [hd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
    ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply]

set_option maxHeartbeats 600000 in
/-- Every finite-rank slot derivative cancels its SAME LC correction.
This is the actual finite multilinear Leibniz identity, retaining all slots. -/
theorem original_model_tensor_covariant_cancellation (p : ℕ)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel)
    (Y : Fin p → Model 4 → Model 4)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 → Model 4 → Model 4) (z x : Model 4)
    (hF : DifferentiableAt ℝ F z) (hY : ∀ i, DifferentiableAt ℝ (Y i) z) :
    fderiv ℝ (fun w => F w (fun i => Y i w)) z x + B z x (F z (fun i => Y i z)) -
        ∑ i : Fin p, F z (Function.update (fun j => Y j z) i
          (fderiv ℝ (Y i) z x + Γ z x (Y i z))) =
      (fderiv ℝ F z x) (fun i => Y i z) + B z x (F z (fun i => Y i z)) -
        ∑ i : Fin p, F z (Function.update (fun j => Y j z) i (Γ z x (Y i z))) := by
  rw [original_model_tensor_derivative_evaluation p F Y z x hF hY]
  simp only [ContinuousMultilinearMap.map_update_add, Finset.sum_add_distrib]
  abel

#print axioms original_model_tensor_covariant_cancellation
run_cmd Lean.logInfo "AGY30:ALL_FINITE_COVARIANT_TENSOR_SLOTS_HAVE_LITERAL_MULTILINEAR_LEIBNIZ_AND_LC_CORRECTION_CANCELLATION_NOT_NATIVE_PULLBACK_OR_FULL_AXIS_JET_BOUND_NOT_PASS"
end OriginalModelTensorCovariantCancellation


section OriginalNativeGeneralTensorDerivativeEvaluation

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_smooth_tensor_evaluated_on_global_fields
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor E p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      (∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y i q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)))) →
      ASDAdjoint.SmoothSection E J (fun q => T q (fun i => Y i q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p T hT Y hY
  exact contMDiffOn_univ.mp (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT
    Set.univ isOpen_univ Y (fun i => (hY i).contMDiffOn))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_native_tensor_derivative_evaluation
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      {p : ℕ} (T : ASDAdjoint.CovariantTensor E p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G)
      (X : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G))
      (Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun w => (⟨w,X w⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
      (∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun w => (⟨w,Y i w⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q) →
      AdjointFirstCovariantTensor.firstTensor E J g D T hT q (Fin.cons (X q) (fun i => Y i q)) =
        D (fun w => T w (fun i => Y i w)) q (X q) -
          ∑ i : Fin p, T q (fun j =>
            Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X) j q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g D p T hT q X Y hX hY
  let Z : Fin (p+1) → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) := Fin.cons X Y
  have hfields (i : Fin (p+1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun w => (⟨w,Z i w⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Z, Fin.cons_zero] using hX
    · simpa only [Z, Fin.cons_succ] using hY j
  have he := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D T hT q Z hfields
  have hv : (fun i : Fin (p+1) => Z i q) = Fin.cons (X q) (fun i => Y i q) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hv] at he
  rw [← he]
  rfl

#print axioms original_native_tensor_derivative_evaluation
run_cmd Lean.logInfo "AGY30:SAME_NATIVE_COVARIANT_TENSOR_ALL_FINITE_RANK_FIRST_DERIVATIVE_HAS_LITERAL_CONNECTION_AND_ALL_LC_SLOT_CORRECTIONS_NOT_FULL_AXIS_PULLBACK_NOT_PASS"
end OriginalNativeGeneralTensorDerivativeEvaluation


-- Diagnostic-only actual full TYPE queries; not an import or contract change.
set_option pp.explicit false in
set_option pp.universes true in
set_option pp.proofs true in
#check @constructedEndScalarInverse
set_option pp.explicit false in
set_option pp.universes true in
set_option pp.proofs true in
#check @same_original_scalar_dual_and_cutoff_flux
set_option pp.explicit false in
set_option pp.universes true in
set_option pp.proofs true in
#check @original_carrier_full_jet_clm
set_option pp.explicit false in
set_option pp.universes true in
set_option pp.proofs true in
#check @scalarSecondJetTrace_value

section OriginalGeneralTensorCovariantCoverPullback

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
/-- The SAME actual native first covariant tensor pulls back, in every
finite rank, to its literal full-axis coefficient formula. The section
test, actual cover differential, and every LC slot correction are retained. -/
theorem original_general_tensor_covariant_cover_pullback_formula
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition E C J A D B →
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel),
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource G ν C.chart) →
      (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Model 4),
        F z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
    ∀ (gc : SmoothMetric (n := 4) (Model 4)) (f : Model 4 → ASDGeometry.Complement G)
      (U : Set (Model 4)) (hU : IsOpen U)
      (hUOff : U ⊆ ASDAdjoint.OffAxisSource (G := G) ν C.chart),
      (∀ (w : Model 4) (hw : w ∈ U), f w = ASDAdjoint.coverPoint ν C.chart ⟨w,hUOff hw⟩) →
      (∀ w ∈ U, ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f w) →
      (∀ w ∈ U, (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f w).IsInvertible) →
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ U →
    ∀ (X : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G))
      (Y : Fin p → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      (∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y i q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)))) →
      (∀ i, CovariantSobolev.leviCivitaFormula gc (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (Y i))
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X) z.val =
          _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (CovariantSobolev.leviCivitaFormula g (Y i) X) z.val) →
      let x := NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X z.val)
      let y := fun i => NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (Y i) z.val)
      C.fiberIsometry z (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT
        (ASDAdjoint.coverPoint ν C.chart z)
          (Fin.cons (X (ASDAdjoint.coverPoint ν C.chart z)) (fun i => Y i (ASDAdjoint.coverPoint ν C.chart z)))) =
        (fderiv ℝ F z.val x) y + B z.val x (F z.val y) -
          ∑ i : Fin p, F z.val (Function.update y i (originalCoverChristoffel gc z.val x (y i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C B hB p T hT F hF hread gc f U hU hUOff hpoint hf hfi z hz X Y hX hY hLC
  let pX := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X
  let pY := fun i => _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (Y i)
  let xc := fun w => NormedSpace.fromTangentSpace (𝕜 := ℝ) w (pX w)
  let yc := fun i w => NormedSpace.fromTangentSpace (𝕜 := ℝ) w (pY i w)
  let σ : ASDAdjoint.Section E := fun q => T q (fun i => Y i q)
  have hσ : ASDAdjoint.SmoothSection E J σ := original_smooth_tensor_evaluated_on_global_fields E J T hT Y hY
  have hσread (w : Model 4) (hw : w ∈ U) : F w (fun i => yc i w) =
      C.fiberIsometry ⟨w,hUOff hw⟩ (σ (ASDAdjoint.coverPoint ν C.chart ⟨w,hUOff hw⟩)) :=
    original_tensor_cover_pullback_value E C p T F hread f U hU hUOff hpoint
      ⟨w,hUOff hw⟩ hw (hf w hw) (hfi w hw) Y
  have hd := actual_cover_connection_on_scalar_local_germ E J A D C B hB σ hσ
    (fun w => F w (fun i => yc i w)) U hU hUOff hσread z hz (xc z.val)
  have hx := original_cover_tangent_on_pulled_back_field G ν C.chart f U hU hUOff hpoint
    z hz (hf z.val hz) (hfi z.val hz) X
  change ASDAdjoint.coverTangent ν C.chart z (xc z.val) = X (ASDAdjoint.coverPoint ν C.chart z) at hx
  rw [hx] at hd
  have he := original_native_tensor_derivative_evaluation E J g D.val T hT
    (ASDAdjoint.coverPoint ν C.chart z) X Y
    (hX.contMDiffAt.mdifferentiableAt (by simp))
    (fun i => (hY i).contMDiffAt.mdifferentiableAt (by simp))
  have hc (i : Fin p) :
      F z.val (Function.update (fun j => yc j z.val) i
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (CovariantSobolev.leviCivitaFormula gc (pY i) pX z.val))) =
      C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
        (fun j => Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X) j
          (ASDAdjoint.coverPoint ν C.chart z))) := by
    have hargs : Function.update (fun j => yc j z.val) i
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (CovariantSobolev.leviCivitaFormula gc (pY i) pX z.val)) =
        fun j => NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
          (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f
            (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X) j) z.val) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self]
        rw [hLC i]
      · simp only [Function.update_of_ne hji]
        rfl
    rw [hargs]
    exact original_tensor_cover_pullback_value E C p T F hread f U hU hUOff hpoint
      z hz (hf z.val hz) (hfi z.val hz) (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X))
  have hFd : DifferentiableAt ℝ F z.val :=
    (hF.contDiffAt (C.uniformizing_open.mem_nhds z.property.1)).differentiableAt (by simp)
  have hyd (i : Fin p) : DifferentiableAt ℝ (yc i) z.val := by
    have hp : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun w => (⟨w,pY i w⟩ : TangentBundle (𝓡 4) (Model 4))) z.val :=
      (hY i).contMDiffAt.mpullback_vectorField_preimage (hf z.val hz) (hfi z.val hz) (by simp)
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp hp).differentiableAt (by simp)
  have hs : (∑ i : Fin p, C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
      (fun j => Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) X) j
        (ASDAdjoint.coverPoint ν C.chart z)))) =
      ∑ i : Fin p, F z.val (Function.update (fun j => yc j z.val) i
        (fderiv ℝ (yc i) z.val (xc z.val) + originalCoverChristoffel gc z.val (xc z.val) (yc i z.val))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← hc i, original_model_levi_civita_derivative_add_christoffel]
  change C.fiberIsometry z _ = (fderiv ℝ F z.val (xc z.val)) (fun i => yc i z.val) +
    B z.val (xc z.val) (F z.val (fun i => yc i z.val)) -
      ∑ i : Fin p, F z.val (Function.update (fun j => yc j z.val) i
        (originalCoverChristoffel gc z.val (xc z.val) (yc i z.val)))
  rw [he, map_sub, map_sum, hd, hs]
  exact original_model_tensor_covariant_cancellation p F yc B
    (fun w x y => originalCoverChristoffel gc w x y) z.val (xc z.val) hFd hyd

#print axioms original_general_tensor_covariant_cover_pullback_formula
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_GENERAL_FINITE_TENSOR_FIRST_COVARIANT_DERIVATIVE_READS_SAME_FULL_AXIS_CONNECTION_AND_LC_COORDINATE_FORMULA_NOT_HIGHER_JET_SMOOTH_EXTENSION_OR_GLOBAL_ESTIMATE_NOT_PASS"
end OriginalGeneralTensorCovariantCoverPullback


-- Diagnostic-only existing generic cover-jet API availability, not new assumptions.
#check @KnotHolonomy.Dots.Development.GaugeGeometry.trivialNativeCovariantDerivative
#check @TrivialTensorChartSmoothness.original_smooth_iff_chart

section OriginalCoverTensorSlotLower

-- Aliases of the SAME existing normed structures; no replacement norm is defined.
local instance originalCoverAdjointNormedGroup : NormedAddCommGroup ASDAdjoint.AdjointModel := inferInstance
local instance originalCoverAdjointNormedSpace : NormedSpace ℝ ASDAdjoint.AdjointModel := inferInstance
local instance originalCoverModelEndNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] Model 4) := inferInstance
local instance originalCoverModelEndNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] Model 4) := inferInstance

abbrev OriginalCoverTensorSpace (p : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel

local instance originalCoverTensorNormedGroup (p : ℕ) : NormedAddCommGroup (OriginalCoverTensorSpace p) := inferInstance
local instance originalCoverTensorNormedSpace (p : ℕ) : NormedSpace ℝ (OriginalCoverTensorSpace p) := inferInstance
local instance originalCoverTensorEndNormedGroup (p : ℕ) : NormedAddCommGroup
    (OriginalCoverTensorSpace p →L[ℝ] OriginalCoverTensorSpace p) := inferInstance
local instance originalCoverTensorEndNormedSpace (p : ℕ) : NormedSpace ℝ
    (OriginalCoverTensorSpace p →L[ℝ] OriginalCoverTensorSpace p) := inferInstance
local instance originalCoverTensorDerivNormedGroup (p : ℕ) : NormedAddCommGroup
    (Model 4 →L[ℝ] OriginalCoverTensorSpace p) := inferInstance
local instance originalCoverTensorDerivNormedSpace (p : ℕ) : NormedSpace ℝ
    (Model 4 →L[ℝ] OriginalCoverTensorSpace p) := inferInstance
local instance originalCoverTensorLowerNormedGroup (p : ℕ) : NormedAddCommGroup
    (OriginalCoverTensorSpace p →L[ℝ] Model 4 →L[ℝ] OriginalCoverTensorSpace p) := inferInstance
local instance originalCoverTensorLowerNormedSpace (p : ℕ) : NormedSpace ℝ
    (OriginalCoverTensorSpace p →L[ℝ] Model 4 →L[ℝ] OriginalCoverTensorSpace p) := inferInstance
local instance originalCoverTensorRecoveryNormedGroup (p : ℕ) : NormedAddCommGroup
    ((OriginalCoverTensorSpace (p+1) × OriginalCoverTensorSpace p) →L[ℝ] Model 4 →L[ℝ] OriginalCoverTensorSpace p) := inferInstance
local instance originalCoverTensorRecoveryNormedSpace (p : ℕ) : NormedSpace ℝ
    ((OriginalCoverTensorSpace (p+1) × OriginalCoverTensorSpace p) →L[ℝ] Model 4 →L[ℝ] OriginalCoverTensorSpace p) := inferInstance

-- Finite-dimensionality follows by currying to existing finite-dimensional CLM spaces.
local instance originalCoverTensorFiniteDimensional (p : ℕ) :
    FiniteDimensional ℝ (OriginalCoverTensorSpace p) := by
  induction p with
  | zero =>
    exact FiniteDimensional.of_injective
      (continuousMultilinearCurryFin0 ℝ (Model 4) ASDAdjoint.AdjointModel).toLinearEquiv.toLinearMap
      (continuousMultilinearCurryFin0 ℝ (Model 4) ASDAdjoint.AdjointModel).injective
  | succ p ih =>
    letI : FiniteDimensional ℝ (OriginalCoverTensorSpace p) := ih
    exact FiniteDimensional.of_injective
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p+1) => Model 4)
        ASDAdjoint.AdjointModel).toLinearEquiv.toLinearMap
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p+1) => Model 4)
        ASDAdjoint.AdjointModel).injective

theorem original_cover_tensor_single_slot_value (p : ℕ) (i : Fin p)
    (A : Model 4 →L[ℝ] Model 4) (F : OriginalCoverTensorSpace p) (v : Fin p → Model 4) :
    (ContinuousMultilinearMap.compContinuousLinearMapL (F := ASDAdjoint.AdjointModel)
      (Function.update (fun _ : Fin p => ContinuousLinearMap.id ℝ (Model 4)) i A) F) v =
      F (Function.update v i (A (v i))) := by
  classical
  change F (fun j => Function.update (fun _ : Fin p => ContinuousLinearMap.id ℝ (Model 4)) i A j (v j)) = _
  apply congrArg F
  funext j
  by_cases hji : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hji]

set_option synthInstance.maxHeartbeats 100000 in
def originalCoverTensorSlotFamily (p : ℕ) (i : Fin p) :
    (Model 4 →L[ℝ] Model 4) →L[ℝ] OriginalCoverTensorSpace p →L[ℝ] OriginalCoverTensorSpace p := by
  classical
  let q : (Model 4 →L[ℝ] Model 4) →ₗ[ℝ]
      (OriginalCoverTensorSpace p →L[ℝ] OriginalCoverTensorSpace p) := {
    toFun := fun A => ContinuousMultilinearMap.compContinuousLinearMapL
      (Function.update (fun _ : Fin p => ContinuousLinearMap.id ℝ (Model 4)) i A)
    map_add' := by
      intro A D
      apply ContinuousLinearMap.ext
      intro F
      apply ContinuousMultilinearMap.ext
      intro v
      change (ContinuousMultilinearMap.compContinuousLinearMapL
        (Function.update (fun _ : Fin p => ContinuousLinearMap.id ℝ (Model 4)) i (A+D)) F) v =
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (Function.update (fun _ : Fin p => ContinuousLinearMap.id ℝ (Model 4)) i A) F) v +
        (ContinuousMultilinearMap.compContinuousLinearMapL
          (Function.update (fun _ : Fin p => ContinuousLinearMap.id ℝ (Model 4)) i D) F) v
      rw [original_cover_tensor_single_slot_value, original_cover_tensor_single_slot_value,
        original_cover_tensor_single_slot_value]
      simpa only [ContinuousLinearMap.add_apply] using F.map_update_add v i (A (v i)) (D (v i))
    map_smul' := by
      intro c A
      apply ContinuousLinearMap.ext
      intro F
      apply ContinuousMultilinearMap.ext
      intro v
      change (ContinuousMultilinearMap.compContinuousLinearMapL
        (Function.update (fun _ : Fin p => ContinuousLinearMap.id ℝ (Model 4)) i (c • A)) F) v =
        c • (ContinuousMultilinearMap.compContinuousLinearMapL
          (Function.update (fun _ : Fin p => ContinuousLinearMap.id ℝ (Model 4)) i A) F) v
      rw [original_cover_tensor_single_slot_value, original_cover_tensor_single_slot_value]
      simpa only [ContinuousLinearMap.smul_apply] using F.map_update_smul v i c (A (v i)) }
  exact q.toContinuousLinearMap

theorem original_cover_tensor_slot_family_value (p : ℕ) (i : Fin p)
    (A : Model 4 →L[ℝ] Model 4) (F : OriginalCoverTensorSpace p) (v : Fin p → Model 4) :
    originalCoverTensorSlotFamily p i A F v = F (Function.update v i (A (v i))) :=
  original_cover_tensor_single_slot_value p i A F v

set_option synthInstance.maxHeartbeats 100000 in
def originalCoverTensorLower (p : ℕ)
    (B : Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4) :
    OriginalCoverTensorSpace p →L[ℝ] Model 4 →L[ℝ] OriginalCoverTensorSpace p :=
  ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin p => Model 4)
    ASDAdjoint.AdjointModel ASDAdjoint.AdjointModel).comp B).flip -
    ∑ i : Fin p, ((originalCoverTensorSlotFamily p i).comp Γ).flip

set_option synthInstance.maxHeartbeats 100000 in
theorem original_cover_tensor_lower_value (p : ℕ)
    (B : Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (F : OriginalCoverTensorSpace p) (x : Model 4) (v : Fin p → Model 4) :
    originalCoverTensorLower p B Γ F x v =
      B x (F v) - ∑ i : Fin p, F (Function.update v i (Γ x (v i))) := by
  simp only [originalCoverTensorLower, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, sub_apply, sum_apply,
    ContinuousLinearMap.compContinuousMultilinearMapL_apply, original_cover_tensor_slot_family_value]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
theorem original_cover_tensor_lower_smooth (p : ℕ)
    (U : Set (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ContDiffOn ℝ ∞ (fun z => originalCoverTensorLower p (B z) (Γ z)) U := by
  apply contDiffOn_clm_apply.mpr
  intro F
  apply contDiffOn_clm_apply.mpr
  intro x
  let P := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin p => Model 4)
    ASDAdjoint.AdjointModel ASDAdjoint.AdjointModel
  have hb : ContDiffOn ℝ ∞ (fun z => P (B z x) F) U :=
    (P.contDiff.comp_contDiffOn (hB.clm_apply contDiffOn_const)).clm_apply contDiffOn_const
  have hg : ContDiffOn ℝ ∞ (fun z => ∑ i : Fin p, originalCoverTensorSlotFamily p i (Γ z x) F) U := by
    apply ContDiffOn.sum
    intro i _
    exact ((originalCoverTensorSlotFamily p i).contDiff.comp_contDiffOn
      (hΓ.clm_apply contDiffOn_const)).clm_apply contDiffOn_const
  simpa only [originalCoverTensorLower, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply] using hb.sub hg

#print axioms original_cover_tensor_lower_smooth
run_cmd Lean.logInfo "AGY30:ALL_FINITE_COVER_TENSOR_SLOTS_HAVE_CONCRETE_BOUNDED_COEFFICIENT_LOWER_OPERATOR_WITH_LITERAL_VALUES_AND_SMOOTH_DEPENDENCE_ON_SAME_B_AND_LC_NOT_HIGHER_JET_VALUE_LINK_OR_GLOBAL_ESTIMATE_NOT_PASS"
end OriginalCoverTensorSlotLower


section OriginalCoverTensorCovariantStep

attribute [local instance] originalCoverAdjointNormedGroup
  originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup
  originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup
  originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup
  originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup
  originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup
  originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup
  originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
def originalCoverCovariantTensorStep (p : ℕ) (F : Model 4 → OriginalCoverTensorSpace p)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4) (z : Model 4) :
    OriginalCoverTensorSpace (p+1) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p+1) => Model 4) ASDAdjoint.AdjointModel).symm
    (fderiv ℝ F z + originalCoverTensorLower p (B z) (Γ z) (F z))

set_option synthInstance.maxHeartbeats 100000 in
theorem original_cover_covariant_tensor_step_value (p : ℕ) (F : Model 4 → OriginalCoverTensorSpace p)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (z x : Model 4) (v : Fin p → Model 4) :
    originalCoverCovariantTensorStep p F B Γ z (Fin.cons x v) =
      (fderiv ℝ F z x) v + B z x (F z v) -
        ∑ i : Fin p, F z (Function.update v i (Γ z x (v i))) := by
  change (fderiv ℝ F z x) v + originalCoverTensorLower p (B z) (Γ z) (F z) x v = _
  rw [original_cover_tensor_lower_value]
  abel

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
theorem original_cover_covariant_tensor_step_smooth (p : ℕ)
    (U : Set (Model 4)) (hU : IsOpen U) (F : Model 4 → OriginalCoverTensorSpace p)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (hF : ContDiffOn ℝ ∞ F U) (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ContDiffOn ℝ ∞ (originalCoverCovariantTensorStep p F B Γ) U := by
  let unc : (Model 4 →L[ℝ] OriginalCoverTensorSpace p) →L[ℝ] OriginalCoverTensorSpace (p+1) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p+1) => Model 4)
      ASDAdjoint.AdjointModel).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact unc.contDiff.comp_contDiffOn
    ((hF.fderiv_of_isOpen (m := ∞) hU (by simp)).add
      ((original_cover_tensor_lower_smooth p U B Γ hB hΓ).clm_apply hF))

set_option synthInstance.maxHeartbeats 100000 in
def originalCoverTensorDerivativeRecovery (p : ℕ)
    (B : Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4) :
    (OriginalCoverTensorSpace (p+1) × OriginalCoverTensorSpace p) →L[ℝ]
      Model 4 →L[ℝ] OriginalCoverTensorSpace p :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p+1) => Model 4)
    ASDAdjoint.AdjointModel).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (OriginalCoverTensorSpace (p+1)) (OriginalCoverTensorSpace p)) -
    (originalCoverTensorLower p B Γ).comp
      (ContinuousLinearMap.snd ℝ (OriginalCoverTensorSpace (p+1)) (OriginalCoverTensorSpace p))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_cover_tensor_derivative_recovery_smooth (p : ℕ)
    (U : Set (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ContDiffOn ℝ ∞ (fun z => originalCoverTensorDerivativeRecovery p (B z) (Γ z)) U :=
  contDiffOn_const.sub ((original_cover_tensor_lower_smooth p U B Γ hB hΓ).clm_comp contDiffOn_const)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_cover_tensor_derivative_recovery_step_value (p : ℕ)
    (F : Model 4 → OriginalCoverTensorSpace p)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4) (z : Model 4) :
    fderiv ℝ F z = originalCoverTensorDerivativeRecovery p (B z) (Γ z)
      (originalCoverCovariantTensorStep p F B Γ z, F z) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  change (fderiv ℝ F z x) v =
    (originalCoverCovariantTensorStep p F B Γ z).curryLeft x v -
      originalCoverTensorLower p (B z) (Γ z) (F z) x v
  rw [ContinuousMultilinearMap.curryLeft_apply, original_cover_covariant_tensor_step_value,
    original_cover_tensor_lower_value]
  abel

set_option synthInstance.maxHeartbeats 100000 in
def originalCoverCovariantTensorJetFamily (p : ℕ) (F : Model 4 → OriginalCoverTensorSpace p)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4) :
    (j : ℕ) → Model 4 → OriginalCoverTensorSpace (CovariantSobolev.tensorRank p j)
  | 0 => F
  | j+1 => originalCoverCovariantTensorStep (CovariantSobolev.tensorRank p j)
      (originalCoverCovariantTensorJetFamily p F B Γ j) B Γ

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
theorem original_cover_covariant_tensor_jet_family_smooth (p : ℕ)
    (U : Set (Model 4)) (hU : IsOpen U) (F : Model 4 → OriginalCoverTensorSpace p)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (hF : ContDiffOn ℝ ∞ F U) (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U) (j : ℕ) :
    ContDiffOn ℝ ∞ (originalCoverCovariantTensorJetFamily p F B Γ j) U := by
  induction j with
  | zero => exact hF
  | succ j ih => exact original_cover_covariant_tensor_step_smooth _ U hU _ B Γ ih hB hΓ

#print axioms original_cover_covariant_tensor_jet_family_smooth
run_cmd Lean.logInfo "AGY30:ALL_FINITE_COVER_COVARIANT_TENSORS_ARE_EXPLICIT_LOCAL_SMOOTH_CML_RECURSION_WITH_LITERAL_B_LC_STEP_AND_DERIVATIVE_RECOVERY_NOT_ACTUAL_NATIVE_HIGHER_VALUE_LINK_OR_GLOBAL_ESTIMATE_NOT_PASS"
end OriginalCoverTensorCovariantStep


section OriginalCoverTensorStepNativeValue

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
theorem original_cover_tensor_step_reads_same_native_tensor
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition E C J A D B →
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor E p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (F : Model 4 → OriginalCoverTensorSpace p),
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource G ν C.chart) →
      (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Model 4),
        F z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
    ∀ (gc : SmoothMetric (n := 4) (Model 4)) (e : Model 4 → ASDGeometry.Complement G)
      (U : Set (Model 4)) (hU : IsOpen U)
      (hUOff : U ⊆ ASDAdjoint.OffAxisSource (G := G) ν C.chart),
      (∀ (w : Model 4) (hw : w ∈ U), e w = ASDAdjoint.coverPoint ν C.chart ⟨w,hUOff hw⟩) →
      (∀ w ∈ U, ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ e w) →
      (∀ w ∈ U, (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e w).IsInvertible) →
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ U →
      (∀ (X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
        MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)))
          (e z.val) →
        MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G)))
          (e z.val) →
        CovariantSobolev.leviCivitaFormula gc (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e Y)
          (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e X) z.val =
          _root_.VectorField.mpullback (𝓡 4) (𝓡 4) e (CovariantSobolev.leviCivitaFormula g Y X) z.val) →
      ∀ v : Fin (p+1) → Model 4,
        originalCoverCovariantTensorStep p F B (originalCoverChristoffelLinear gc) z.val v =
          C.fiberIsometry z (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT
            (ASDAdjoint.coverPoint ν C.chart z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C B hB p T hT F hF hread gc e U hU hUOff hpoint hf hfi z hz hLC v
  let q := ASDAdjoint.coverPoint ν C.chart z
  obtain ⟨X,hX,hXval⟩ := original_global_smooth_vector_field_with_value q (ASDAdjoint.coverTangent ν C.chart z (v 0))
  have hex (i : Fin p) := original_global_smooth_vector_field_with_value q
    (ASDAdjoint.coverTangent ν C.chart z (v i.succ))
  choose Y hY hYval using hex
  have hgerm : (Subtype.val ∘ e : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 z.val]
      ASDGeometry.uniformizingMap G ν C.chart := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg Subtype.val (hpoint w hw)
  have hcoords (W : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G))
      (a : Model 4) (ha : W q = ASDAdjoint.coverTangent ν C.chart z a) :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e W z.val) = a := by
    apply original_pullback_coordinates_from_native_value e z.val (hfi z.val hz) W a
    have hd := original_complement_cover_mfderiv_eq_native_coverTangent G ν C.chart z e (hf z.val hz) hgerm a
    have hb : @Eq (Model 4) (W (e z.val)) (W q) :=
      congrArg (fun t : ASDGeometry.Complement G => (show Model 4 from W t)) (hpoint z.val hz)
    exact hb.trans (ha.trans hd.symm)
  have hx := hcoords X (v 0) hXval
  have hy : (fun i : Fin p => NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e (Y i) z.val)) = Fin.tail v := by
    funext i
    exact hcoords (Y i) (v i.succ) (hYval i)
  have hformula := original_general_tensor_covariant_cover_pullback_formula E J g A D C B hB p T hT F hF hread
    gc e U hU hUOff hpoint hf hfi z hz X Y hX hY
    (fun i => hLC X (Y i) (hX.contMDiffAt.mdifferentiableAt (by simp))
      ((hY i).contMDiffAt.mdifferentiableAt (by simp)))
  dsimp only at hformula
  rw [hx,hy] at hformula
  have hyvalue (i : Fin p) : NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e (Y i) z.val) = Fin.tail v i :=
    hcoords (Y i) (v i.succ) (hYval i)
  simp only [hyvalue] at hformula
  have hv : Fin.cons (X q) (fun i => Y i q) = fun i => ASDAdjoint.coverTangent ν C.chart z (v i) := by
    funext i
    exact Fin.cases hXval (fun j => hYval j) i
  rw [hv] at hformula
  have hsplit : Fin.cons (v 0) (Fin.tail v) = v := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hstep := original_cover_covariant_tensor_step_value p F B (originalCoverChristoffelLinear gc)
    z.val (v 0) (Fin.tail v)
  rw [hsplit] at hstep
  simp only [original_cover_christoffel_linear_value] at hstep
  exact hstep.trans hformula.symm

#print axioms original_cover_tensor_step_reads_same_native_tensor
run_cmd Lean.logInfo "AGY30:CONCRETE_ALL_RANK_COVER_COVARIANT_STEP_READS_SAME_ORIGINAL_NATIVE_FIRST_TENSOR_AT_EVERY_OFF_AXIS_VECTOR_VALUE_NOT_HIGHER_INDUCTION_OR_GLOBAL_L2_ESTIMATE_NOT_PASS"
end OriginalCoverTensorStepNativeValue

section SameOriginalRawHigherCoverJetFamily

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
/-- The SAME Raw supplies cover coefficients and one actual cover metric
BEFORE the tensor is selected. Their explicit finite CML jet recursion
is smooth through the axis and reads every original native covariant jet.
This is a value/smoothness result, not a global original L2 estimate. -/
theorem same_original_raw_supplies_all_native_cover_tensor_jet_families
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    ∀ s : Completion.Surface disk,
      ∃ (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
        (gc : SmoothMetric (n := 4) (Model 4)),
        ASDAdjoint.CoverConnectionCondition S.bundle (S.atlas.charts s) S.adjoint
          S.reference.val.val S.nativeAdjoint B ∧
        (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
            (u v : Model 4),
          gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
          S.metricData.metric.tensor (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
            (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z u)
            (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z v)) ∧
        ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
          (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
          (F : Model 4 → OriginalCoverTensorSpace p),
          ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) →
          (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
            (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
              (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
                (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
          (∀ j : ℕ, ContDiffOn ℝ ∞
            (originalCoverCovariantTensorJetFamily p F B (originalCoverChristoffelLinear gc) j)
              (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)) ∧
          ∀ (j : ℕ) (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
            (v : Fin (CovariantSobolev.tensorRank p j) → Model 4),
            originalCoverCovariantTensorJetFamily p F B (originalCoverChristoffelLinear gc) j z.val v =
              (S.atlas.charts s).fiberIsometry z
                (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                  S.reference.val.val S.nativeAdjoint T hT j
                    (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
                      (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s
  obtain ⟨B,hB⟩ := hS.coverConnection s
  obtain ⟨gc,hgc⟩ := same_original_raw_cover_levi_civita_data S hS s
  have hcoverMetric (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
      (u v : Model 4) :
      gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
      S.metricData.metric.tensor (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
        (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z u)
        (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z v) := by
    obtain ⟨e,U,hU,hz,hUOff,hUe,hpoint,hf,hfi,hmetric,hLC⟩ := hgc z
    have hgerm : (Subtype.val ∘ e : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 z.val]
        ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact congrArg Subtype.val (hpoint ⟨w,hUOff hw⟩ hw)
    have hd (a : Model 4) := original_complement_cover_mfderiv_eq_native_coverTangent
      S.completion ν (S.atlas.charts s).chart z e (hf z.val hz) hgerm a
    have h := hmetric z.val hz ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
    rw [hd u,hd v] at h
    have hb := congrArg (fun q : ASDGeometry.Complement S.completion =>
      S.metricData.metric.tensor q
        (show Model 4 from ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z u)
        (show Model 4 from ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z v)) (hpoint z hz)
    exact h.trans hb
  refine ⟨B,gc,hB,hcoverMetric,?_⟩
  intro p T hT F hF hread
  have hfamily (j : ℕ) := original_cover_covariant_tensor_jet_family_smooth p
    (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)
    (S.atlas.charts s).uniformizing_open F B (originalCoverChristoffelLinear gc)
    hF hB.1 (original_cover_christoffel_linear_smooth gc).contDiffOn j
  refine ⟨hfamily,?_⟩
  intro j
  induction j with
  | zero => exact hread
  | succ j ih =>
    intro z v
    let Tj := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT j
    have hTj := AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT j
    obtain ⟨e,U,hU,hz,hUOff,hUe,hpoint,hf,hfi,hmetric,hLC⟩ := hgc z
    have hpoint' (w : Model 4) (hw : w ∈ U) : e w =
        ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨w,hUOff hw⟩ := hpoint ⟨w,hUOff hw⟩ hw
    have h := original_cover_tensor_step_reads_same_native_tensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint (S.atlas.charts s) B hB
      (CovariantSobolev.tensorRank p j) Tj hTj
      (originalCoverCovariantTensorJetFamily p F B (originalCoverChristoffelLinear gc) j)
      (hfamily j) ih gc e U hU hUOff hpoint' hf hfi z hz
      (fun X Y hX hY => hLC z.val hz X Y hX hY) v
    change originalCoverCovariantTensorStep (CovariantSobolev.tensorRank p j)
      (originalCoverCovariantTensorJetFamily p F B (originalCoverChristoffelLinear gc) j) B
      (originalCoverChristoffelLinear gc) z.val v = _
    rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
    exact h

#print axioms same_original_raw_supplies_all_native_cover_tensor_jet_families
run_cmd Lean.logInfo "AGY30:SAME_RAW_GEOMETRY_BEFORE_TENSOR_SELECTION_SUPPLIES_ALL_FINITE_SMOOTH_FULL_AXIS_COVARIANT_CML_JETS_WITH_EXACT_ORIGINAL_NATIVE_VALUES_NOT_ORIGINAL_CFC_L2_OR_FINITE_COVER_MEASURE_COMPARISON_NOT_GLOBAL_ESTIMATE_NOT_PASS"
end SameOriginalRawHigherCoverJetFamily

section OriginalCoverGradedMixedEstimate

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverModelEndNormedGroup originalCoverModelEndNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorEndNormedGroup originalCoverTensorEndNormedSpace
  originalCoverTensorDerivNormedGroup originalCoverTensorDerivNormedSpace
  originalCoverTensorLowerNormedGroup originalCoverTensorLowerNormedSpace
  originalCoverTensorRecoveryNormedGroup originalCoverTensorRecoveryNormedSpace
  originalCoverTensorFiniteDimensional

abbrev OriginalCoverJetSpace (p j : ℕ) := OriginalCoverTensorSpace (CovariantSobolev.tensorRank p j)

set_option synthInstance.maxHeartbeats 100000 in
def originalCoverJetPrefixDerivative (p m : ℕ)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4) (z : Model 4) :
    OriginalJetPrefix (OriginalCoverJetSpace p) (m+1) →L[ℝ]
      Model 4 →L[ℝ] OriginalJetPrefix (OriginalCoverJetSpace p) m :=
  originalJetPrefixDerivativeAssembly (OriginalCoverJetSpace p) (Model 4) m
    (fun j => originalCoverTensorDerivativeRecovery (CovariantSobolev.tensorRank p j.val) (B z) (Γ z))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
theorem original_cover_jet_prefix_derivative_smooth (p m : ℕ)
    (U : Set (Model 4))
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U) :
    ContDiffOn ℝ ∞ (originalCoverJetPrefixDerivative p m B Γ) U := by
  apply original_jet_prefix_derivative_assembly_smooth
  intro j
  exact original_cover_tensor_derivative_recovery_smooth _ U B Γ hB hΓ

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
theorem original_cover_jet_prefix_derivative_value (p m : ℕ)
    (U : Set (Model 4)) (hU : IsOpen U) (F : Model 4 → OriginalCoverTensorSpace p)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (hF : ContDiffOn ℝ ∞ F U) (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (x : Model 4) (hx : x ∈ U) :
    fderiv ℝ (fun y =>
      (fun j : Fin (m+1) => originalCoverCovariantTensorJetFamily p F B Γ j.val y :
        OriginalJetPrefix (OriginalCoverJetSpace p) m)) x =
      originalCoverJetPrefixDerivative p m B Γ x
        (fun j : Fin (m+2) => originalCoverCovariantTensorJetFamily p F B Γ j.val x) := by
  apply original_graded_jet_prefix_derivative_value (OriginalCoverJetSpace p) (Model 4) m
    (originalCoverCovariantTensorJetFamily p F B Γ)
  · intro j
    exact (((original_cover_covariant_tensor_jet_family_smooth p U hU F B Γ hF hB hΓ j) x hx).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  · intro j
    exact original_cover_tensor_derivative_recovery_step_value (CovariantSobolev.tensorRank p j.val)
      (originalCoverCovariantTensorJetFamily p F B Γ j.val) B Γ x

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
/-- The cover connection, metric coefficients and compact cutoff choose the
constant BEFORE the lifted tensor. Every actual recursively constructed
cover jet therefore satisfies the same compact mixed-derivative bound. -/
theorem original_cover_compact_uniform_mixed_derivative_estimate (p : ℕ)
    (U : Set (Model 4)) (hU : IsOpen U)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Γ : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4)
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (dirs : ℕ → Model 4) (χ : Model 4 → ℝ) (hχ : ContDiffOn ℝ ∞ χ U)
    (m : ℕ) (K : Set (Model 4)) (hK : IsCompact K) (hs : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Model 4 → OriginalCoverTensorSpace p),
      ContDiffOn ℝ ∞ F U → ∀ x ∈ K,
      ‖originalFixedDirectionalIterate (OriginalCoverJetSpace p) (Model 4) dirs
        (fun y => χ y • F y) m x‖ ≤
        C * ∑ j : Fin (m+1), ‖originalCoverCovariantTensorJetFamily p F B Γ j.val x‖ := by
  obtain ⟨C,hC,hCb⟩ := original_graded_system_compact_uniform_mixed_estimate
    (OriginalCoverJetSpace p) (Model 4) dirs χ (fun k => originalCoverJetPrefixDerivative p k B Γ)
    U hU hχ (fun k => original_cover_jet_prefix_derivative_smooth p k U B Γ hB hΓ) m K hK hs
  refine ⟨C,hC,?_⟩
  intro F hF x hx
  exact hCb (originalCoverCovariantTensorJetFamily p F B Γ)
    (fun j => original_cover_covariant_tensor_jet_family_smooth p U hU F B Γ hF hB hΓ j)
    (fun k y hy => original_cover_jet_prefix_derivative_value p k U hU F B Γ hF hB hΓ y hy) x hx

#print axioms original_cover_jet_prefix_derivative_value
#print axioms original_cover_compact_uniform_mixed_derivative_estimate
run_cmd Lean.logInfo "AGY30:SAME_EXPLICIT_FULL_AXIS_CML_JET_FAMILY_HAS_LITERAL_GRADED_PREFIX_DERIVATIVE_AND_GEOMETRY_ONLY_UNIFORM_COMPACT_MIXED_ESTIMATE_NOT_NATIVE_CFC_NORM_OR_FINITE_COVER_MEASURE_COMPARISON_NOT_GLOBAL_H4_NOT_PASS"
end OriginalCoverGradedMixedEstimate

section OriginalTensorFrameValueNormBound
universe w w'
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type w'} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 900000 in
/-- Expansion in an actual orthonormal input frame bounds every tensor value.
The output uses its existing norm, with no output frame chosen. -/
theorem original_multilinear_value_le_frame_sum {n p : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F) (v : Fin p → E) :
    ‖T v‖ ≤ (∑ a : Fin p → Fin n, ‖T (fun j => b (a j))‖) * ∏ j, ‖v j‖ := by
  classical
  have hv : v = fun j => ∑ i : Fin n, inner ℝ (b i) (v j) • b i := by
    funext j
    exact (b.sum_repr' (v j)).symm
  have he : T v = ∑ a : Fin p → Fin n,
      (∏ j, inner ℝ (b (a j)) (v j)) • T (fun j => b (a j)) := by
    conv_lhs => rw [hv]
    change T.toMultilinearMap (fun j => ∑ i : Fin n, inner ℝ (b i) (v j) • b i) = _
    rw [T.toMultilinearMap.map_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact T.toMultilinearMap.map_smul_univ _ _
  have hc (a : Fin p → Fin n) : ‖∏ j, inner ℝ (b (a j)) (v j)‖ ≤ ∏ j, ‖v j‖ := by
    rw [norm_prod]
    apply Finset.prod_le_prod₀
    · intro j _; exact norm_nonneg _
    · intro j _
      simpa only [b.norm_eq_one, one_mul] using norm_inner_le_norm (b (a j)) (v j)
  rw [he, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [norm_smul]
  calc
    _ ≤ (∏ j, ‖v j‖) * ‖T (fun j => b (a j))‖ :=
      mul_le_mul_of_nonneg_right (hc a) (norm_nonneg _)
    _ = _ := mul_comm _ _

set_option maxHeartbeats 600000 in
theorem original_multilinear_value_le_full_frame_square_sum {n p : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F)
    (R : ℝ) (hR : 0 ≤ R)
    (hSq : (∑ a : Fin p → Fin n, ‖T (fun j => b (a j))‖ ^ 2) = R^2)
    (v : Fin p → E) :
    ‖T v‖ ≤ (Fintype.card (Fin p → Fin n) : ℝ) * R * ∏ j, ‖v j‖ := by
  have hb (a : Fin p → Fin n) : ‖T (fun j => b (a j))‖ ≤ R := by
    have hs := Finset.single_le_sum (s := Finset.univ)
      (fun a _ => sq_nonneg ‖T (fun j => b (a j))‖) (Finset.mem_univ a)
    rw [hSq] at hs
    nlinarith [norm_nonneg (T (fun j => b (a j)))]
  have hsum : (∑ a : Fin p → Fin n, ‖T (fun j => b (a j))‖) ≤
      (Fintype.card (Fin p → Fin n) : ℝ) * R := by
    calc
      _ ≤ ∑ _a : Fin p → Fin n, R := Finset.sum_le_sum (fun a _ => hb a)
      _ = _ := by simp
  exact (original_multilinear_value_le_frame_sum b T v).trans
    (mul_le_mul_of_nonneg_right hsum (Finset.prod_nonneg (fun j _ => norm_nonneg _)))

#print axioms original_multilinear_value_le_full_frame_square_sum
run_cmd Lean.logInfo "AGY30:EVERY_FINITE_TENSOR_VALUE_BOUNDED_BY_ACTUAL_FULL_ORDERED_FRAME_SQUARE_SUM_WITH_EXISTING_INPUT_AND_OUTPUT_NORMS_NOT_NATIVE_CFC_OR_COVER_MEASURE_COMPARISON_NOT_PASS"
end OriginalTensorFrameValueNormBound

section OriginalNativeTensorCFCValueBound

set_option maxHeartbeats 900000 in
/-- Pointwise tensor evaluation is bounded by the SAME original CFC full
ordered-tensor norm. Input lengths use the actual physical metric carrier. -/
theorem original_native_tensor_value_le_original_CFC_norm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G)
      (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q)
        (ASDAdjoint.Fiber E q)) (v : Fin p → TangentSpace (𝓡 4) q),
      ‖T v‖ ≤ (Fintype.card (Fin p → Fin 4) : ℝ) *
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
          ASDAdjoint.AdjointModel g q b T‖ *
        ∏ j, ‖(PhysicalTangentMetric.PhysicalTangent.toNative g q).symm (v j)‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r p g q b T v
  let bE := CFCMetricReadout.originalMetricONB g q
  let Tp := PhysicalTangentMetric.PhysicalTangent.physicalTensor g q T
  let R := ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    ASDAdjoint.AdjointModel g q b T‖
  have hSq : (∑ a : Fin p → Fin 4, ‖Tp (fun j => bE (a j))‖^2) = R^2 :=
    (CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber E)
      ASDAdjoint.AdjointModel g q b bE T).symm
  exact original_multilinear_value_le_full_frame_square_sum bE Tp R (norm_nonneg _) hSq
    (fun j => (PhysicalTangentMetric.PhysicalTangent.toNative g q).symm (v j))

#print axioms original_native_tensor_value_le_original_CFC_norm
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_NATIVE_TENSOR_VALUES_BOUNDED_BY_SAME_CFC_FULL_ORDERED_JET_NORM_AND_ACTUAL_PHYSICAL_INPUT_LENGTHS_NO_REPLACEMENT_NATIVE_TANGENT_NORM_NOT_COMPACT_COVER_OR_L2_NOT_PASS"
end OriginalNativeTensorCFCValueBound

section OriginalCoverMetricCoordinateNormBound

local instance originalCoverMetricModelNormedGroup : NormedAddCommGroup (Model 4) := inferInstance
local instance originalCoverMetricModelNormedSpace : NormedSpace ℝ (Model 4) := inferInstance

local instance originalCoverMetricDualNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ℝ) := inferInstance
local instance originalCoverMetricDualNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ℝ) := inferInstance
local instance originalCoverMetricFormNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) := inferInstance
local instance originalCoverMetricFormNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) := inferInstance

def originalCoverMetricLinear (g : SmoothMetric (n := 4) (Model 4)) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ := by
  let L : Model 4 →ₗ[ℝ] (Model 4 →L[ℝ] ℝ) := {
    toFun u := (g.tensor z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
    map_add' u v := by
      apply ContinuousLinearMap.ext
      intro w
      change g.tensor z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (u+v))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w) = _
      simp only [map_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe]
    map_smul' c u := by
      apply ContinuousLinearMap.ext
      intro w
      change g.tensor z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (c • u))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w) = _
      simp only [map_smul,ContinuousLinearMap.smul_apply,RingHom.id_apply,
        ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe] }
  exact L.toContinuousLinearMap

theorem original_cover_metric_linear_value (g : SmoothMetric (n := 4) (Model 4)) (z u v : Model 4) :
    originalCoverMetricLinear g z u v = g.tensor z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) := rfl

set_option maxHeartbeats 600000 in
theorem original_cover_metric_pairing_smooth (g : SmoothMetric (n := 4) (Model 4)) (u v : Model 4) :
    ContDiff ℝ ∞ (fun z => originalCoverMetricLinear g z u v) := by
  have hfield (w : Model 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun z : Model 4 => (⟨z,(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w⟩ :
        TangentBundle (𝓡 4) (Model 4))) univ := by
    intro z hz
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const).contMDiffWithinAt
  have h := LeviCivitaSmooth.metric_pairing_contMDiffOn g univ isOpen_univ
    (fun z => (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
    (fun z => (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) (hfield u) (hfield v)
  exact (contMDiffOn_univ.mp h).contDiff

set_option synthInstance.maxHeartbeats 100000 in
theorem original_cover_metric_linear_smooth (g : SmoothMetric (n := 4) (Model 4)) :
    ContDiff ℝ ∞ (originalCoverMetricLinear g) := by
  apply contDiffOn_univ.mp
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  exact (original_cover_metric_pairing_smooth g u v).contDiffOn

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- Uniform compact upper metric bound in the original source norm. This
uses the actual smooth metric rather than the singular inverse cover map. -/
theorem original_cover_metric_coordinates_bounded_on_compact
    (g : SmoothMetric (n := 4) (Model 4)) (K : Set (Model 4)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ u : Model 4,
      g.tensor z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u) ≤ C ^ 2 * ‖u‖^2 := by
  obtain ⟨b,hb⟩ := hK.bddAbove_image
    (original_cover_metric_linear_smooth g).continuous.norm.continuousOn
  let C : ℝ := max b 0 + 1
  have hC1 : 1 ≤ C := by dsimp [C]; linarith [le_max_right b 0]
  have hCsq : C ≤ C ^ 2 := by nlinarith
  refine ⟨C,by linarith,?_⟩
  intro z hz u
  have hzbound : ‖originalCoverMetricLinear g z‖ ≤ C :=
    (hb ⟨z,hz,rfl⟩).trans (by change b ≤ max b 0+1; linarith [le_max_left b 0])
  calc
    _ = originalCoverMetricLinear g z u u := rfl
    _ ≤ ‖originalCoverMetricLinear g z u u‖ := le_abs_self _
    _ ≤ ‖originalCoverMetricLinear g z‖ * ‖u‖ * ‖u‖ :=
      (originalCoverMetricLinear g z).le_opNorm₂ u u
    _ ≤ C * ‖u‖ * ‖u‖ := by gcongr
    _ ≤ C ^ 2 * ‖u‖^2 := by nlinarith [sq_nonneg ‖u‖,mul_nonneg (sub_nonneg.mpr hCsq) (sq_nonneg ‖u‖)]

#print axioms original_cover_metric_coordinates_bounded_on_compact
run_cmd Lean.logInfo "AGY30:ACTUAL_SMOOTH_FULL_AXIS_METRIC_HAS_UNIFORM_COMPACT_UPPER_BOUND_IN_EXISTING_MODEL4_NORM_NOT_NATIVE_TENSOR_OR_FINITE_COVER_L2_COMPARISON_NOT_PASS"
end OriginalCoverMetricCoordinateNormBound

section OriginalCoverTensorNativeCFCCompactBound

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace
  originalCoverTensorFiniteDimensional

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1500000 in
/-- A compact constant compares every lifted tensor's existing CML norm to
the SAME original CFC tensor norm. The metric read is the literal cover
pullback of the original metric, including arbitrarily near the axis. -/
theorem original_cover_tensor_norm_le_original_CFC_on_compact
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (g : ASDGeometry.Metric G) (gc : SmoothMetric (n := 4) (Model 4)),
      (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (u v : Model 4),
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        g.tensor (ASDAdjoint.coverPoint ν C.chart z)
          (ASDAdjoint.coverTangent ν C.chart z u) (ASDAdjoint.coverTangent ν C.chart z v)) →
    ∀ (p r : ℕ) (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (Q : Set (Model 4)), IsCompact Q →
      ∃ M : ℝ, 0 < M ∧
        ∀ (T : ASDAdjoint.CovariantTensor E p) (F : Model 4 → OriginalCoverTensorSpace p),
          (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Model 4),
            F z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
              (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
          ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, z.val ∈ Q →
            ‖F z.val‖ ≤ M * ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
              ASDAdjoint.AdjointModel g (ASDAdjoint.coverPoint ν C.chart z) b
                (T (ASDAdjoint.coverPoint ν C.chart z))‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C g gc hmetric p r b Q hQ
  obtain ⟨A,hA,hAb⟩ := original_cover_metric_coordinates_bounded_on_compact gc Q hQ
  let M : ℝ := (Fintype.card (Fin p → Fin 4) : ℝ) * A^p
  have hcard : (0 : ℝ) < Fintype.card (Fin p → Fin 4) := by
    exact_mod_cast Fintype.card_pos
  have hM : 0 < M := mul_pos hcard (pow_pos hA _)
  refine ⟨M,hM,?_⟩
  intro T F hread z hz
  let q := ASDAdjoint.coverPoint ν C.chart z
  let R := ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    ASDAdjoint.AdjointModel g q b (T q)‖
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hM.le (norm_nonneg _))
  intro v
  let ξ := fun i : Fin p => (PhysicalTangentMetric.PhysicalTangent.toNative g q).symm
    (ASDAdjoint.coverTangent ν C.chart z (v i))
  have hξ (i : Fin p) : ‖ξ i‖ ≤ A * ‖v i‖ := by
    have hs : ‖ξ i‖^2 ≤ A^2 * ‖v i‖^2 := by
      rw [PhysicalTangentMetric.PhysicalTangent.norm_sq_eq_g]
      change g.tensor q (ASDAdjoint.coverTangent ν C.chart z (v i))
        (ASDAdjoint.coverTangent ν C.chart z (v i)) ≤ _
      rw [← hmetric z (v i) (v i)]
      exact hAb z.val hz (v i)
    nlinarith [norm_nonneg (ξ i), mul_nonneg hA.le (norm_nonneg (v i))]
  have hp : (∏ i, ‖ξ i‖) ≤ A^p * ∏ i, ‖v i‖ := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => norm_nonneg (ξ i)) (fun i _ => hξ i)
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  rw [hread z v, (C.fiberIsometry z).norm_map]
  calc
    _ ≤ (Fintype.card (Fin p → Fin 4) : ℝ) * R * ∏ i, ‖ξ i‖ :=
      original_native_tensor_value_le_original_CFC_norm E J g q b (T q)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))
    _ ≤ (Fintype.card (Fin p → Fin 4) : ℝ) * R * (A^p * ∏ i, ‖v i‖) :=
      mul_le_mul_of_nonneg_left hp (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    _ = M * R * ∏ i, ‖v i‖ := by dsimp [M]; ring

#print axioms original_cover_tensor_norm_le_original_CFC_on_compact
run_cmd Lean.logInfo "AGY30:EVERY_ORIGINAL_COVER_TENSOR_CML_NORM_HAS_GEOMETRY_ONLY_COMPACT_BOUND_BY_SAME_NATIVE_CFC_TENSOR_NORM_FROM_ACTUAL_METRIC_PULLBACK_NO_NEW_NATIVE_TANGENT_NORM_NOT_MEASURE_OR_GLOBAL_L2_NOT_PASS"
end OriginalCoverTensorNativeCFCCompactBound

section SameOriginalRawCoverMixedNativeCFC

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
/-- The SAME Raw and compact full-axis source choose a constant before the
original tensor. Every lifted cutoff tensor's actual mixed derivative is
bounded by the SAME original native CFC norms of its finite covariant jets. -/
theorem same_original_raw_cover_mixed_derivative_bound_by_native_CFC_jets
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    ∀ (s : Completion.Surface disk) (p : ℕ) (dirs : ℕ → Model 4) (χ : Model 4 → ℝ),
      ContDiffOn ℝ ∞ χ (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) →
    ∀ (m : ℕ) (Q : Set (Model 4)), IsCompact Q →
      Q ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (F : Model 4 → OriginalCoverTensorSpace p),
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) →
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
        (v : Fin p → Model 4), F z.val v = (S.atlas.charts s).fiberIsometry z
          (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
            (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)))) →
      ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart, z.val ∈ Q →
        ‖originalFixedDirectionalIterate (OriginalCoverJetSpace p) (Model 4) dirs
          (fun y => χ y • F y) m z.val‖ ≤ C * ∑ j : Fin (m+1),
            ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
              ASDAdjoint.AdjointModel S.metricData.metric (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              ASDDomains.coefficientBasis
              (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                S.reference.val.val S.nativeAdjoint T hT j.val
                  (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p dirs χ hχ m Q hQ hs
  obtain ⟨B,gc,hB,hmetric,hfamily⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hS s
  let Γ := originalCoverChristoffelLinear gc
  have hΓ : ContDiffOn ℝ ∞ Γ
      (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) :=
    (original_cover_christoffel_linear_smooth gc).contDiffOn
  obtain ⟨C,hC,hCb⟩ := original_cover_compact_uniform_mixed_derivative_estimate p
    (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)
    (S.atlas.charts s).uniformizing_open B Γ hB.1 hΓ dirs χ hχ m Q hQ hs
  have hex (j : Fin (m+1)) := original_cover_tensor_norm_le_original_CFC_on_compact S.bundle S.adjoint
    (S.atlas.charts s) S.metricData.metric gc hmetric (CovariantSobolev.tensorRank p j.val)
    (Module.finrank ℝ ASDAdjoint.AdjointModel)
    ASDDomains.coefficientBasis Q hQ
  choose M hM hMb using hex
  let A : ℝ := max (∑ j, M j) 0 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hMA (j : Fin (m+1)) : M j ≤ A :=
    (Finset.single_le_sum (fun i _ => (hM i).le) (Finset.mem_univ j)).trans
      (by dsimp [A]; linarith [le_max_left (∑ j, M j) 0])
  refine ⟨C*A,mul_pos hC hA,?_⟩
  intro T hT F hF hread z hz
  obtain ⟨hjsmooth,hjread⟩ := hfamily p T hT F hF hread
  have hmix := hCb F hF z.val hz
  have hsum : (∑ j : Fin (m+1), ‖originalCoverCovariantTensorJetFamily p F B Γ j.val z.val‖) ≤
      A * ∑ j : Fin (m+1),
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
          ASDAdjoint.AdjointModel S.metricData.metric (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
          ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint T hT j.val
              (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h := hMb j
      (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
        S.reference.val.val S.nativeAdjoint T hT j.val)
      (originalCoverCovariantTensorJetFamily p F B Γ j.val)
      (fun w v => hjread j.val w v) z hz
    exact h.trans (mul_le_mul_of_nonneg_right (hMA j) (norm_nonneg _))
  exact hmix.trans ((mul_le_mul_of_nonneg_left hsum hC.le).trans_eq (by ring))

#print axioms same_original_raw_cover_mixed_derivative_bound_by_native_CFC_jets
run_cmd Lean.logInfo "AGY30:SAME_RAW_GEOMETRY_BEFORE_TENSOR_SUPPLIES_COMPACT_FULL_AXIS_MIXED_DERIVATIVE_BOUND_BY_SAME_ORIGINAL_NATIVE_CFC_COVARIANT_JETS_NOT_FINITE_COVER_MEASURE_L2_OR_GLOBAL_CORE_ESTIMATE_NOT_PASS"
end SameOriginalRawCoverMixedNativeCFC

section OriginalNormalCoverMeasurePreserving
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

set_option maxHeartbeats 900000 in
theorem original_normal_cover_global_lintegral {ν : ℕ} (hν : ν ≠ 0)
    (F : Model 2 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : Model 2, F (coverMap ν z)) = ∫⁻ z : Model 2, F z := by
  let s : ℕ → Set (Model 2) := fun n => Metric.ball 0 n
  have hd : Directed (· ⊆ ·) s := by
    intro i j
    refine ⟨max i j,?_,?_⟩
    · exact Metric.ball_subset_ball (by exact_mod_cast le_max_left i j)
    · exact Metric.ball_subset_ball (by exact_mod_cast le_max_right i j)
  have hlim (H : Model 2 → ℝ≥0∞) : (∫⁻ z : Model 2, H z) =
      ⨆ n : ℕ, ∫⁻ z in Metric.ball (0 : Model 2) n, H z := by
    have h := setLIntegral_iUnion_of_directed (μ := (volume : Measure (Model 2))) H hd
    simpa only [s,Metric.iUnion_ball_nat,Measure.restrict_univ] using h
  rw [hlim (fun z => F (coverMap ν z)),hlim F]
  congr 1
  funext n
  exact coverMap_ball_lintegral hν n F hF

theorem original_normal_cover_measurePreserving {ν : ℕ} (hν : ν ≠ 0) :
    MeasurePreserving (coverMap ν) (volume : Measure (Model 2)) volume := by
  refine ⟨(coverMap_continuous ν).measurable,?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (coverMap_continuous ν).measurable]
  exact original_normal_cover_global_lintegral hν F hF

theorem original_product_normal_cover_measurePreserving {ν : ℕ} (hν : ν ≠ 0) :
    MeasurePreserving (Prod.map (id : Model 2 → Model 2) (coverMap ν))
      (volume : Measure (Model 2 × Model 2)) volume :=
  MeasurePreserving.prod (MeasurePreserving.id _) (original_normal_cover_measurePreserving hν)

def originalBaseNormalSplit : Model 4 ≃L[ℝ] Model 2 × Model 2 :=
  EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2)

theorem original_base_normal_split_value (z : Model 4) :
    originalBaseNormalSplit z = (ASDGeometry.baseCoordinates z,ASDGeometry.normalProjection z) := by
  apply Prod.ext
  · ext i
    fin_cases i
    · change z 0 = (ASDGeometry.baseCoordinates z) 0
      simp [ASDGeometry.baseCoordinates]
    · change z 1 = (ASDGeometry.baseCoordinates z) 1
      simp [ASDGeometry.baseCoordinates]
  · ext i
    fin_cases i
    · change z 2 = (ASDGeometry.normalProjection z) 0
      rw [original_normal_projection_coordinates]
      rfl
    · change z 3 = (ASDGeometry.normalProjection z) 1
      rw [original_normal_projection_coordinates]
      rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
theorem original_base_normal_split_measurePreserving :
    MeasurePreserving originalBaseNormalSplit (volume : Measure (Model 4)) volume := by
  let e : Model 4 ≃ₗᵢ[ℝ] WithLp 2 (Model 2 × Model 2) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin (2+2)).symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 2 ⊕ Fin 2 => ℝ))
  exact (WithLp.volume_preserving_ofLp (Model 2) (Model 2)).comp e.measurePreserving

theorem original_normal_uniformizing_split_value (ν : ℕ) (z : Model 4) :
    originalBaseNormalSplit (ASDGeometry.normalUniformizingCoordinates ν z) =
      Prod.map (id : Model 2 → Model 2) (coverMap ν) (originalBaseNormalSplit z) := by
  rw [original_base_normal_split_value,original_base_normal_split_value]
  exact Prod.ext (original_normal_uniformizing_base_and_normal ν z).1
    (original_normal_uniformizing_base_and_normal ν z).2

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- The SAME four-dimensional normal uniformizing coordinates preserve
ordinary source volume. The finite degree is already compensated by the
literal radius-preserving angular cover; no ad hoc multiplicity is inserted. -/
theorem original_normal_uniformizing_coordinates_measurePreserving {ν : ℕ} (hν : ν ≠ 0) :
    MeasurePreserving (ASDGeometry.normalUniformizingCoordinates ν)
      (volume : Measure (Model 4)) volume := by
  let e := originalBaseNormalSplit.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e (volume : Measure (Model 4)) volume :=
    original_base_normal_split_measurePreserving
  have hi : MeasurePreserving e.symm (volume : Measure (Model 2 × Model 2)) volume := he.symm
  have h := hi.comp ((original_product_normal_cover_measurePreserving hν).comp he)
  have hval : e.symm ∘ Prod.map (id : Model 2 → Model 2) (coverMap ν) ∘ e =
      ASDGeometry.normalUniformizingCoordinates ν := by
    funext z
    apply e.injective
    change e (e.symm (Prod.map id (coverMap ν) (e z))) = _
    rw [e.apply_symm_apply]
    exact (original_normal_uniformizing_split_value ν z).symm
  rw [hval] at h
  exact h

theorem original_normal_uniformizing_source_lintegral
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G)
    (F : Model 4 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in ASDGeometry.uniformizingSource G ν C,
      F (ASDGeometry.normalUniformizingCoordinates ν z)) =
      ∫⁻ y in C.chart.source, F y :=
  (original_normal_uniformizing_coordinates_measurePreserving hν).setLIntegral_comp_preimage
    C.chart.open_source.measurableSet hF

#print axioms original_normal_uniformizing_coordinates_measurePreserving
#print axioms original_normal_uniformizing_source_lintegral
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RADIUS_PRESERVING_INTEGER_ANGULAR_COVER_AND_4D_UNIFORMIZING_COORDINATES_PRESERVE_ACTUAL_EUCLIDEAN_VOLUME_NOT_ORIGINAL_MANIFOLD_METRIC_VOLUME_COMPARISON_NOT_GLOBAL_L2_NOT_PASS"
end OriginalNormalCoverMeasurePreserving

end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
