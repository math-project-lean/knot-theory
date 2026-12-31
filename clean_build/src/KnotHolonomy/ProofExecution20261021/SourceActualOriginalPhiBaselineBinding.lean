import KnotHolonomy.ProofExecution20261021.SourceActualAFNativeEndpoints

/-! The actual pulled SOURCE baseline and its literal reference-at-birth graph. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Dots.Development ChernSimonsFunctional
open SingularAnalysis.FixedCone FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.ProofContracts20261013.AnalyticPath
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261021 SourceMarkedFamilyAlignment
open SourceNFScalarReadbackV2 SourceActualAFNativeEndpoints
open SourceExistingFamilyTransport (sourceWeyl)
open SourceNativePullbackNaturality (framedPullback)
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

open KnotHolonomy.Dots.Development.SingularAnalysis
local notation "sourceRepresentative" => SourceMarkedFamilyAlignment.sourceRepresentative

namespace KnotHolonomy.ProofExecution20261021.SourceActualOriginalPhiBaselineBinding

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceActualOriginalPhiBaselineBinding.LAST.txt"
    "PHIB:01:REFERENCE_AT_BIRTH_NOT_PASS")
  Lean.logInfo "PHIB:01:REFERENCE_AT_BIRTH_NOT_PASS"

theorem sourceReferenceAF_birth_eq_pulledBaseline (m : ℕ) (hm : 2 ≤ m) :
    let D : SmoothForm (targetRepresentative m) :=
      ⟨(targetBaseline m hm).form, (targetBaseline m hm).mem_su2, (targetBaseline m hm).smooth⟩
    sourceReferenceAF m hm (HonestLift.birthResidue m hm).val =
      framedPullback (fixedComplementDiffeomorph m hm) sourceWeyl D := by
  dsimp only
  unfold sourceReferenceAF
  apply congrArg (framedPullback (fixedComplementDiffeomorph m hm) sourceWeyl)
  apply SmoothForm.ext_form
  change targetReferenceForm m hm (birthTargetLowerResidue m) = (targetBaseline m hm).form
  exact (congrArg (targetReferenceForm m hm) (targetBirthFrequency_eq_lower m hm).symm).trans
    (targetReferenceForm_birth m hm)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualOriginalPhiBaselineBinding.LAST.txt"
    "PHIB:02:LITERAL_BASELINE_GRAPH_NOT_PASS")
  Lean.logInfo "PHIB:02:LITERAL_BASELINE_GRAPH_NOT_PASS"

theorem pulledBaseline_native_of_integer_threshold (m : ℕ) (hm : 2 ≤ m) {nu : ℕ}
    (hnu : 0 < (nu : ℝ)) (z₀ : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (nu : ℝ)) :
    let K := sourceRepresentative m
    let D : SmoothForm (targetRepresentative m) :=
      ⟨(targetBaseline m hm).form, (targetBaseline m hm).mem_su2, (targetBaseline m hm).smooth⟩
    let A := framedPullback (fixedComplementDiffeomorph m hm) sourceWeyl D
    let T := minimalHessian K hnu z₀ A.form A.mem_su2 A.smooth
    IsSelfAdjoint T ∧ maximalHessian K hnu z₀ A.form A.mem_su2 A.smooth = T ∧
      IsCompactOperator (nativeGraphValue K hnu z₀ A.form A.mem_su2 A.smooth) := by
  dsimp only
  let P : SmoothForm (sourceRepresentative m) → Prop := fun A =>
    let T := minimalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth
    IsSelfAdjoint T ∧
      maximalHessian (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth = T ∧
      IsCompactOperator (nativeGraphValue (sourceRepresentative m) hnu z₀ A.form A.mem_su2 A.smooth)
  have href : P (sourceReferenceAF m hm (HonestLift.birthResidue m hm).val) :=
    reference_native_of_integer_threshold m hm hnu z₀ hlarge (HonestLift.birthResidue m hm)
  exact Eq.mp (congrArg P (sourceReferenceAF_birth_eq_pulledBaseline m hm)) href

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualOriginalPhiBaselineBinding.LAST.txt" "PHIB:03:SOURCE_EOF_NOT_PASS")
  Lean.logInfo "PHIB:03:SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ProofExecution20261021.SourceActualOriginalPhiBaselineBinding
