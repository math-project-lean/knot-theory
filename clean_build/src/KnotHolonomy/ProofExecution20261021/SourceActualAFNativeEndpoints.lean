import KnotHolonomy.ProofExecution20261021.SourceNativeCollarGaugeTransport
import KnotHolonomy.ProofExecution20261021.SourceNormalizedBNativeConsumers

/-! Actual SOURCE native spatial endpoints. This module consumes the same fixed
Hilbert space, metric, measure and compact-core closure from Graph03 and B8. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 600000

open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open FlatCorrespondence SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.ProofContracts20261013.AnalyticPath
open KnotHolonomy.ProofContracts20261013.AnalyticRetainedPath
open KnotHolonomy.ProofExecution20261021
open ChernSimonsFunctional SourceMarkedFamilyAlignment
open SourceExistingFamilyTransport (sourceWeyl constantFrameSmoothForm pullbackSmoothForm)
open SourceNFScalarReadbackV2 SourceOriginalCollarGaugeNormalization
open SourceNativeCollarGaugeTransport SourceNormalizedBNativeConsumers

attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261021.SourceActualAFNativeEndpoints

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceActualAFNativeEndpoints.LAST.txt" "AFN:01:START")
  Lean.logInfo "AFN:01:START"

private abbrev minOp {K : Representative} {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) :=
  minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth

private abbrev maxOp {K : Representative} {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) :=
  maximalHessian K hnu z₀ A.form A.mem_su2 A.smooth

private abbrev graphDomain {K : Representative} {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) :=
  NativeGraphDomain K hnu z₀ A.form A.mem_su2 A.smooth

private abbrev graphValue {K : Representative} {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) :=
  nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth

private abbrev radialOp (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (omega : ℝ) :=
  minimalHessian K hnu z₀ (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)

private theorem threshold_transport {K : Representative} {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (B : SmoothForm K)
    (hBG : gaugeForm A G = B)
    (hSA : IsSelfAdjoint (minOp hnu z₀ B))
    (hC : IsCompactOperator (graphValue hnu z₀ B)) :
    IsSelfAdjoint (minOp hnu z₀ A) ∧
      maxOp hnu z₀ A = minOp hnu z₀ A ∧ IsCompactOperator (graphValue hnu z₀ A) := by
  subst B
  let B := gaugeForm A G
  let U := l2Gauge nu G
  have hAdj : (minOp hnu z₀ B).adjoint = minOp hnu z₀ B :=
    LinearPMap.isSelfAdjoint_def.mp hSA
  have hMax : maxOp hnu z₀ B = minOp hnu z₀ B :=
    (native_minimalHessian_adjoint_eq_maximal K hnu z₀ B.form B.mem_su2 B.smooth).symm.trans hAdj
  refine ⟨LinearPMap.isSelfAdjoint_def.mpr ?_, ?_, ?_⟩
  · apply LinearPMap.eq_of_eq_graph
    apply Submodule.ext
    intro x
    have h := ordinaryAdjointGraph_gauge hnu z₀ A G x
    change x ∈ (minOp hnu z₀ A).adjoint.graph ↔ (U x.1, U x.2) ∈ (minOp hnu z₀ B).adjoint.graph at h
    rw [hAdj] at h
    exact h.trans (minimalGraph_gauge hnu z₀ A G x).symm
  · apply LinearPMap.eq_of_eq_graph
    apply Submodule.ext
    intro x
    have h := maximalGraph_gauge hnu z₀ A G x
    change x ∈ (maxOp hnu z₀ A).graph ↔ (U x.1, U x.2) ∈ (maxOp hnu z₀ B).graph at h
    rw [hMax] at h
    exact h.trans (minimalGraph_gauge hnu z₀ A G x).symm
  · let E := (minimalGraphGauge hnu z₀ A G).toContinuousLinearEquiv.toContinuousLinearMap
    let Ui := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hComp := (hC.comp_clm E).clm_comp Ui
    have he : Ui ∘ (graphValue hnu z₀ B ∘ E) =
        (graphValue hnu z₀ A : graphDomain hnu z₀ A → H K nu) := by
      funext x
      change U.symm (graphValue hnu z₀ B (minimalGraphGauge hnu z₀ A G x)) =
        graphValue hnu z₀ A x
      rw [minimalGraphGauge_value, LinearIsometryEquiv.symm_apply_apply]
    rw [he] at hComp
    exact hComp

private theorem radial_transport {K : Representative} {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : SmoothForm K) (G : Gauge K) (B : SmoothForm K)
    (hBG : gaugeForm A G = B)
    (R : LinearPMap (RingHom.id ℝ) (H K nu) (H K nu))
    (hD : R.domain = (minOp hnu z₀ B).domain)
    (hNorm : ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : H K nu)
      (hxB : x ∈ (minOp hnu z₀ B).domain) (hxR : x ∈ R.domain),
      max ‖x‖ ‖R ⟨x, hxR⟩‖ ≤ C * max ‖x‖ ‖minOp hnu z₀ B ⟨x, hxB⟩‖ ∧
      max ‖x‖ ‖minOp hnu z₀ B ⟨x, hxB⟩‖ ≤ C * max ‖x‖ ‖R ⟨x, hxR⟩‖) :
    let U := l2Gauge nu G
    (∀ x : H K nu, x ∈ (minOp hnu z₀ A).domain ↔ U x ∈ R.domain) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : graphDomain hnu z₀ A,
      ∃ hv : U (graphValue hnu z₀ A v) ∈ R.domain,
        max ‖U (graphValue hnu z₀ A v)‖ ‖R ⟨U (graphValue hnu z₀ A v), hv⟩‖ ≤ C * ‖v‖ ∧
        ‖v‖ ≤ C * max ‖U (graphValue hnu z₀ A v)‖ ‖R ⟨U (graphValue hnu z₀ A v), hv⟩‖ := by
  subst B
  dsimp only
  let B := gaugeForm A G
  let U := l2Gauge nu G
  constructor
  · intro x
    change x ∈ (minOp hnu z₀ A).domain ↔ U x ∈ R.domain
    rw [hD]
    constructor
    · intro hx
      let u : (minOp hnu z₀ A).domain := ⟨x, hx⟩
      exact LinearPMap.mem_domain_of_mem_graph
        ((minimalGraph_gauge hnu z₀ A G (x, minOp hnu z₀ A u)).mp ((minOp hnu z₀ A).mem_graph u))
    · intro hx
      let u : (minOp hnu z₀ B).domain := ⟨U x, hx⟩
      let y := minOp hnu z₀ B u
      have h : (U x, U (U.symm y)) ∈ (minOp hnu z₀ B).graph := by
        rw [U.apply_symm_apply y]
        exact (minOp hnu z₀ B).mem_graph u
      exact LinearPMap.mem_domain_of_mem_graph
        ((minimalGraph_gauge hnu z₀ A G (x, U.symm y)).mpr h)
  · obtain ⟨C, hC, hbound⟩ := hNorm
    refine ⟨C, hC, ?_⟩
    intro v
    let Ev := minimalGraphGauge hnu z₀ A G v
    let x := U (graphValue hnu z₀ A v)
    have hval : graphValue hnu z₀ B Ev = x := minimalGraphGauge_value hnu z₀ A G v
    have hvB : graphValue hnu z₀ B Ev ∈ (minOp hnu z₀ B).domain :=
      nativeGraphValue_mem_domain K hnu z₀ B.form B.mem_su2 B.smooth Ev
    have hxB : x ∈ (minOp hnu z₀ B).domain := hval ▸ hvB
    have hxR : x ∈ R.domain := hD.symm ▸ hxB
    have hsub : (⟨graphValue hnu z₀ B Ev, hvB⟩ : (minOp hnu z₀ B).domain) =
        ⟨x, hxB⟩ := Subtype.ext hval
    have hout : minOp hnu z₀ B ⟨x, hxB⟩ =
        nativeGraphOutput K hnu z₀ B.form B.mem_su2 B.smooth Ev :=
      (congrArg (minOp hnu z₀ B) hsub.symm).trans
        (nativeGraphOutput_eq_minimal K hnu z₀ B.form B.mem_su2 B.smooth Ev).symm
    have hO := minimalGraphGauge_output hnu z₀ A G v
    have houtU := hout.trans hO
    have hN : max ‖x‖ ‖minOp hnu z₀ B ⟨x, hxB⟩‖ = ‖v‖ := by
      calc
        _ = max ‖graphValue hnu z₀ B Ev‖ ‖nativeGraphOutput K hnu z₀ B.form B.mem_su2 B.smooth Ev‖ := by
          rw [hval, houtU, hO]
        _ = ‖Ev‖ := (norm_nativeGraphDomain K hnu z₀ B.form B.mem_su2 B.smooth Ev).symm
        _ = ‖v‖ := (minimalGraphGauge_norm hnu z₀ A G v).trans
          (norm_nativeGraphDomain K hnu z₀ A.form A.mem_su2 A.smooth v).symm
    have hb := hbound x hxB hxR
    rw [hN] at hb
    exact ⟨hxR, hb⟩

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualAFNativeEndpoints.LAST.txt" "AFN:02:GRAPH_COMPOSITION")

theorem family_at_cutoff_zero (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ) (tau : ℝ) (h : chi tau = 0) :
    fixedFamily m hm lambda chi tau = sourceResidueAF m hm lambda ∧
      familyGauge m hm lambda chi tau = residueGauge m hm lambda ∧
      familyB m hm lambda chi tau = residueB m hm lambda := by
  have ht : KnotHolonomy.FullContracts20261013.HonestLift.retainedFamily m hm lambda chi tau =
      KnotHolonomy.FullContracts20261013.HonestLift.retainedFull m hm lambda := by
    apply SmoothForm.ext_form
    change RetainedCutoffConnection m hm lambda chi tau = targetFullResidueForm m hm lambda
    simp only [RetainedCutoffConnection, nativeAffineConnection, h, sub_zero, one_smul]
    abel
  have hA : fixedFamily m hm lambda chi tau = sourceResidueAF m hm lambda :=
    congrArg (fun C => constantFrameSmoothForm sourceWeyl
      (pullbackSmoothForm (fixedComplementDiffeomorph m hm) C)) ht
  have hβ : familyBeta m hm lambda chi tau =
      targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda) := by
    simp only [familyBeta, h, sub_zero, one_smul]
    abel
  have hG : familyGauge m hm lambda chi tau = residueGauge m hm lambda := by
    apply Subtype.ext
    rw [familyGauge_function, residueGauge_function, hβ]
  refine ⟨hA, hG, ?_⟩
  rw [← familyGauge_form m hm lambda chi tau, hA, hG, residueGauge_form]

theorem family_at_cutoff_one (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ) (tau : ℝ) (h : chi tau = 1) :
    fixedFamily m hm lambda chi tau = sourceReferenceAF m hm lambda.val ∧
      familyGauge m hm lambda chi tau = referenceGauge m hm lambda.val ∧
      familyB m hm lambda chi tau = referenceB m hm lambda.val := by
  have ht : KnotHolonomy.FullContracts20261013.HonestLift.retainedFamily m hm lambda chi tau =
      KnotHolonomy.FullContracts20261013.HonestLift.retainedReference m hm lambda := by
    apply SmoothForm.ext_form
    change RetainedCutoffConnection m hm lambda chi tau = targetReferenceForm m hm lambda.val
    rw [RetainedCutoffConnection, h, sub_self, nativeAffineConnection_zero]
  have hFixed : fixedFamily m hm lambda chi tau = fixedReference m hm lambda :=
    congrArg (fun C => constantFrameSmoothForm sourceWeyl
      (pullbackSmoothForm (fixedComplementDiffeomorph m hm) C)) ht
  have hA := hFixed.trans (sourceReferenceAF_eq_fixedReference m hm lambda).symm
  have hβ : familyBeta m hm lambda chi tau = targetReferenceBeta m hm lambda.val := by
    simp only [familyBeta, h, sub_self, zero_smul, add_zero]
  have hG : familyGauge m hm lambda chi tau = referenceGauge m hm lambda.val := by
    apply Subtype.ext
    rw [familyGauge_function, referenceGauge_function, hβ]
  refine ⟨hA, hG, ?_⟩
  rw [← familyGauge_form m hm lambda chi tau, hA, hG, referenceGauge_form]

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualAFNativeEndpoints.LAST.txt" "AFN:03:ACTUAL_ENDPOINT_VALUES")

theorem reference_native_of_integer_threshold (m : ℕ) (hm : 2 ≤ m) {n : ℕ}
    (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m) :
    let K := sourceRepresentative m
    let A := sourceReferenceAF m hm lambda.val
    let T := minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth
    IsSelfAdjoint T ∧ maximalHessian K hnu z₀ A.form A.mem_su2 A.smooth = T ∧
      IsCompactOperator (nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth) := by
  have hB := reference_endpoint_native m hm hnu z₀ hlarge lambda
  have hForm : gaugeForm (sourceReferenceAF m hm lambda.val)
      (referenceGauge m hm lambda.val) = referenceB m hm lambda.val :=
    referenceGauge_form m hm lambda.val
  exact threshold_transport hnu z₀ (sourceReferenceAF m hm lambda.val)
    (referenceGauge m hm lambda.val) (referenceB m hm lambda.val) hForm
    (LinearPMap.isSelfAdjoint_def.mpr hB.2.1) hB.2.2

theorem residue_native_of_integer_threshold (m : ℕ) (hm : 2 ≤ m) {n : ℕ}
    (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m) :
    let K := sourceRepresentative m
    let A := sourceResidueAF m hm lambda
    let T := minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth
    IsSelfAdjoint T ∧ maximalHessian K hnu z₀ A.form A.mem_su2 A.smooth = T ∧
      IsCompactOperator (nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth) := by
  have hB := residue_endpoint_native m hm hnu z₀ hlarge lambda
  have hForm : gaugeForm (sourceResidueAF m hm lambda)
      (residueGauge m hm lambda) = residueB m hm lambda :=
    residueGauge_form m hm lambda
  exact threshold_transport hnu z₀ (sourceResidueAF m hm lambda)
    (residueGauge m hm lambda) (residueB m hm lambda) hForm
    (LinearPMap.isSelfAdjoint_def.mpr hB.2.1) hB.2.2

theorem full_at_residue_native_of_integer_threshold (m : ℕ) (hm : 2 ≤ m) {n : ℕ}
    (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m) :
    let K := sourceRepresentative m
    let A := sourceFullNativeAF m hm (targetFullResidueParameter m hm lambda)
    let T := minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth
    IsSelfAdjoint T ∧ maximalHessian K hnu z₀ A.form A.mem_su2 A.smooth = T ∧
      IsCompactOperator (nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth) := by
  have hB := residue_endpoint_native m hm hnu z₀ hlarge lambda
  have hForm : gaugeForm (sourceFullNativeAF m hm (targetFullResidueParameter m hm lambda))
      (fullNativeGauge m hm (targetFullResidueParameter m hm lambda)) = residueB m hm lambda :=
    (fullNativeGauge_form m hm (targetFullResidueParameter m hm lambda)).trans
      (full_native_at_residue_eq m hm lambda)
  exact threshold_transport hnu z₀ (sourceFullNativeAF m hm (targetFullResidueParameter m hm lambda))
    (fullNativeGauge m hm (targetFullResidueParameter m hm lambda)) (residueB m hm lambda) hForm
    (LinearPMap.isSelfAdjoint_def.mpr hB.2.1) hB.2.2

theorem family_native_of_integer_threshold (m : ℕ) (hm : 2 ≤ m) {n : ℕ}
    (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ) :
    let K := sourceRepresentative m
    let A := fixedFamily m hm lambda chi tau
    let T := minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth
    IsSelfAdjoint T ∧ maximalHessian K hnu z₀ A.form A.mem_su2 A.smooth = T ∧
      IsCompactOperator (nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth) := by
  have hForm : gaugeForm (fixedFamily m hm lambda chi tau)
      (familyGauge m hm lambda chi tau) = familyB m hm lambda chi tau :=
    familyGauge_form m hm lambda chi tau
  exact threshold_transport hnu z₀ (fixedFamily m hm lambda chi tau)
    (familyGauge m hm lambda chi tau) (familyB m hm lambda chi tau) hForm
    (family_minimal_isSelfAdjoint_of_integer_threshold m hm hnu z₀ hlarge lambda chi tau) (family_graph_value_isCompact_of_integer_threshold m hm hnu z₀ hlarge lambda chi tau)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualAFNativeEndpoints.LAST.txt" "AFN:04:THRESHOLD_SA_AND_COMPACT")

theorem reference_radial_graph_comparison (m : ℕ) (hm : 2 ≤ m) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :
    let K := sourceRepresentative m
    let A := sourceReferenceAF m hm lambda.val
    let U := l2Gauge nu (referenceGauge m hm lambda.val)
    let T := minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth
    let R := minimalHessian K hnu z₀ (referenceConnection K lambda.val)
      (referenceConnection_mem_su2 K lambda.val) (referenceConnection_contMDiff K lambda.val)
    (∀ x : H K nu, x ∈ T.domain ↔ U x ∈ R.domain) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : NativeGraphDomain K hnu z₀ A.form A.mem_su2 A.smooth,
      let x := U (nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth v)
      ∃ hx : x ∈ R.domain,
        max ‖x‖ ‖R ⟨x, hx⟩‖ ≤ C * ‖v‖ ∧ ‖v‖ ≤ C * max ‖x‖ ‖R ⟨x, hx⟩‖ := by
  have hB := (family_at_cutoff_one m hm lambda (fun _ => 1) 0 rfl).2.2
  have hForm : gaugeForm (sourceReferenceAF m hm lambda.val)
      (referenceGauge m hm lambda.val) = familyB m hm lambda (fun _ => 1) 0 :=
    (referenceGauge_form m hm lambda.val).trans hB.symm
  exact radial_transport hnu z₀ (sourceReferenceAF m hm lambda.val)
    (referenceGauge m hm lambda.val) (familyB m hm lambda (fun _ => 1) 0) hForm
    (radialOp (sourceRepresentative m) hnu z₀ lambda.val)
    (family_minimal_domain_eq_reference m hm hnu z₀ lambda (fun _ => 1) 0)
    (family_reference_graph_norm_equiv m hm hnu z₀ lambda (fun _ => 1) 0)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualAFNativeEndpoints.LAST.txt" "AFN:04A:REFERENCE_RADIAL")

theorem residue_radial_graph_comparison (m : ℕ) (hm : 2 ≤ m) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :
    let K := sourceRepresentative m
    let A := sourceResidueAF m hm lambda
    let U := l2Gauge nu (residueGauge m hm lambda)
    let T := minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth
    let R := minimalHessian K hnu z₀ (referenceConnection K lambda.val)
      (referenceConnection_mem_su2 K lambda.val) (referenceConnection_contMDiff K lambda.val)
    (∀ x : H K nu, x ∈ T.domain ↔ U x ∈ R.domain) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : NativeGraphDomain K hnu z₀ A.form A.mem_su2 A.smooth,
      let x := U (nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth v)
      ∃ hx : x ∈ R.domain,
        max ‖x‖ ‖R ⟨x, hx⟩‖ ≤ C * ‖v‖ ∧ ‖v‖ ≤ C * max ‖x‖ ‖R ⟨x, hx⟩‖ := by
  have hB := (family_at_cutoff_zero m hm lambda (fun _ => 0) 0 rfl).2.2
  have hForm : gaugeForm (sourceResidueAF m hm lambda)
      (residueGauge m hm lambda) = familyB m hm lambda (fun _ => 0) 0 :=
    (residueGauge_form m hm lambda).trans hB.symm
  exact radial_transport hnu z₀ (sourceResidueAF m hm lambda)
    (residueGauge m hm lambda) (familyB m hm lambda (fun _ => 0) 0) hForm
    (radialOp (sourceRepresentative m) hnu z₀ lambda.val)
    (family_minimal_domain_eq_reference m hm hnu z₀ lambda (fun _ => 0) 0)
    (family_reference_graph_norm_equiv m hm hnu z₀ lambda (fun _ => 0) 0)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualAFNativeEndpoints.LAST.txt" "AFN:04B:RESIDUE_RADIAL")

theorem full_at_residue_radial_graph_comparison (m : ℕ) (hm : 2 ≤ m) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :
    let K := sourceRepresentative m
    let A := sourceFullNativeAF m hm (targetFullResidueParameter m hm lambda)
    let U := l2Gauge nu (fullNativeGauge m hm (targetFullResidueParameter m hm lambda))
    let T := minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth
    let R := minimalHessian K hnu z₀ (referenceConnection K lambda.val)
      (referenceConnection_mem_su2 K lambda.val) (referenceConnection_contMDiff K lambda.val)
    (∀ x : H K nu, x ∈ T.domain ↔ U x ∈ R.domain) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : NativeGraphDomain K hnu z₀ A.form A.mem_su2 A.smooth,
      let x := U (nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth v)
      ∃ hx : x ∈ R.domain,
        max ‖x‖ ‖R ⟨x, hx⟩‖ ≤ C * ‖v‖ ∧ ‖v‖ ≤ C * max ‖x‖ ‖R ⟨x, hx⟩‖ := by
  have hB := (family_at_cutoff_zero m hm lambda (fun _ => 0) 0 rfl).2.2
  have hForm : gaugeForm (sourceFullNativeAF m hm (targetFullResidueParameter m hm lambda))
      (fullNativeGauge m hm (targetFullResidueParameter m hm lambda)) = familyB m hm lambda (fun _ => 0) 0 :=
    (fullNativeGauge_form m hm (targetFullResidueParameter m hm lambda)).trans
      ((full_native_at_residue_eq m hm lambda).trans hB.symm)
  exact radial_transport hnu z₀ (sourceFullNativeAF m hm (targetFullResidueParameter m hm lambda))
    (fullNativeGauge m hm (targetFullResidueParameter m hm lambda)) (familyB m hm lambda (fun _ => 0) 0) hForm
    (radialOp (sourceRepresentative m) hnu z₀ lambda.val)
    (family_minimal_domain_eq_reference m hm hnu z₀ lambda (fun _ => 0) 0)
    (family_reference_graph_norm_equiv m hm hnu z₀ lambda (fun _ => 0) 0)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualAFNativeEndpoints.LAST.txt" "AFN:04C:FULL_AT_RESIDUE_RADIAL")

theorem family_radial_graph_comparison (m : ℕ) (hm : 2 ≤ m) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ) :
    let K := sourceRepresentative m
    let A := fixedFamily m hm lambda chi tau
    let U := l2Gauge nu (familyGauge m hm lambda chi tau)
    let T := minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth
    let R := minimalHessian K hnu z₀ (referenceConnection K lambda.val)
      (referenceConnection_mem_su2 K lambda.val) (referenceConnection_contMDiff K lambda.val)
    (∀ x : H K nu, x ∈ T.domain ↔ U x ∈ R.domain) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : NativeGraphDomain K hnu z₀ A.form A.mem_su2 A.smooth,
      let x := U (nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth v)
      ∃ hx : x ∈ R.domain,
        max ‖x‖ ‖R ⟨x, hx⟩‖ ≤ C * ‖v‖ ∧ ‖v‖ ≤ C * max ‖x‖ ‖R ⟨x, hx⟩‖ := by
  have hForm : gaugeForm (fixedFamily m hm lambda chi tau)
      (familyGauge m hm lambda chi tau) = familyB m hm lambda chi tau :=
    familyGauge_form m hm lambda chi tau
  exact radial_transport hnu z₀ (fixedFamily m hm lambda chi tau)
    (familyGauge m hm lambda chi tau) (familyB m hm lambda chi tau) hForm
    (radialOp (sourceRepresentative m) hnu z₀ lambda.val)
    (family_minimal_domain_eq_reference m hm hnu z₀ lambda chi tau)
    (family_reference_graph_norm_equiv m hm hnu z₀ lambda chi tau)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualAFNativeEndpoints.LAST.txt" "AFN:04D:FAMILY_RADIAL")

end KnotHolonomy.ProofExecution20261021.SourceActualAFNativeEndpoints

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualAFNativeEndpoints.LAST.txt" "AFN:05:SOURCE_EOF_NOT_PASS")

