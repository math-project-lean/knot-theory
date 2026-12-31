import KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
import KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
import KnotHolonomy.Dots.Development.FlatCorrespondence.FrameGaugeTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFlatHolonomy
import KnotHolonomy.Dots.Development.GaugeGeometry.GlobalCurvatureCovariance

/-! Exact based holonomy of the auxiliary normalized B endpoints.
The original SOURCE remains the literal fixed-W pullback A_F. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Bundle Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261021
open SourceMarkedFamilyAlignment SourceNativePullbackNaturality SourceClockBetaPrimitive
open SourceOriginalCollarGaugeNormalization
namespace KnotHolonomy.ProofExecution20261021.SourceNormalizedBHolonomyReadback
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceNormalizedBHolonomyReadback.LAST.txt" "BH:01:GENERIC_BASED_CONNECTION_NOT_PASS")
  Lean.logInfo "BH:01:GENERIC_BASED_CONNECTION_NOT_PASS"

private theorem normalize_flat (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (beta : CircleForm) (hb : BetaSmooth beta)
    (A : KnotHolonomy.Dots.Development.ChernSimonsFunctional.SmoothForm (sourceRepresentative m))
    (hA : ∀ p, complementCurvature (sourceRepresentative m) A.form p = 0) :
    ∀ p, complementCurvature (sourceRepresentative m)
      (normalize m hm omega beta hb A).form p = 0 := by
  intro p
  exact (complementCurvature_manifoldGaugeTransform_eq_zero_iff
    (sourceRepresentative m) A.form A.mem_su2 A.smooth
    (gaugeFunction m hm omega beta) (gaugeFunction_contMDiff m hm omega beta hb) p).2 (hA p)

private theorem normalize_based_holonomy (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (beta : CircleForm) (hb : BetaSmooth beta)
    (A : KnotHolonomy.Dots.Development.ChernSimonsFunctional.SmoothForm (sourceRepresentative m))
    (hA : ∀ p, complementCurvature (sourceRepresentative m) A.form p = 0) :
    complementFlatHolonomy (sourceRepresentative m) (normalize m hm omega beta hb A).form
      (normalize m hm omega beta hb A).mem_su2 (normalize m hm omega beta hb A).smooth
      (normalize_flat m hm omega beta hb A hA) (SourceCanonicalHolonomyReadback.sourceBasepoint m) =
    complementFlatHolonomy (sourceRepresentative m) A.form A.mem_su2 A.smooth hA
      (SourceCanonicalHolonomyReadback.sourceBasepoint m) := by
  let B := normalize m hm omega beta hb A
  let hB := normalize_flat m hm omega beta hb A hA
  have he := parallelFrameHolonomy_basedGauge (E := ComplementCoordinates)
    (complementParallelCover (sourceRepresentative m) A.form A.mem_su2 A.smooth hA)
    A.form (complementParallelFrame (sourceRepresentative m) A.form A.mem_su2 A.smooth hA)
    (complementParallelFrame_mdifferentiableAt (sourceRepresentative m) A.form A.mem_su2 A.smooth hA)
    (complementParallelFrame_mvfderiv (sourceRepresentative m) A.form A.mem_su2 A.smooth hA)
    (complementParallelCover (sourceRepresentative m) B.form B.mem_su2 B.smooth hB)
    B.form (complementParallelFrame (sourceRepresentative m) B.form B.mem_su2 B.smooth hB)
    (complementParallelFrame_mdifferentiableAt (sourceRepresentative m) B.form B.mem_su2 B.smooth hB)
    (complementParallelFrame_mvfderiv (sourceRepresentative m) B.form B.mem_su2 B.smooth hB)
    (gaugeFunction m hm omega beta)
    ((gaugeFunction_contMDiff m hm omega beta hb).mdifferentiable (by simp))
    (show manifoldGaugeTransform (𝓡 3) A.form (gaugeFunction m hm omega beta) = B.form from rfl)
    (SourceCanonicalHolonomyReadback.sourceBasepoint m) (gauge_based m hm omega beta)
  simpa only [complementFlatHolonomy, B, hB] using he.symm

private theorem referenceBetaSmooth (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    BetaSmooth (targetReferenceBeta m hm omega) :=
  (targetReferenceBeta_joint_contMDiff m hm).comp (contMDiff_id.prodMk contMDiff_const)

private theorem residueBetaSmooth (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    BetaSmooth (targetFullNativeBeta m hm (ActualTargetBirthInputs.targetFullResidueParameter m hm lambda)) :=
  targetFullResidueBeta_contMDiff m hm lambda

private theorem referenceAF_flat (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    ∀ p, complementCurvature (sourceRepresentative m)
      (SourceNFScalarReadbackV2.sourceReferenceAF m hm lambda.val).form p = 0 := by
  rw [SourceNFScalarReadbackV2.sourceReferenceAF_eq_fixedReference m hm lambda,
    SourceCanonicalHolonomyReadback.fixedReference_eq_framedPullback m hm lambda]
  exact framedPullback_flat (SourceCanonicalHolonomyReadback.fixedMap m hm)
    SourceExistingFamilyTransport.sourceWeyl (HonestLift.retainedReference m hm lambda)
    (SourceCanonicalHolonomyReadback.retainedReference_flat m hm lambda)

private theorem residueAF_flat (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    ∀ p, complementCurvature (sourceRepresentative m)
      (SourceNFScalarReadbackV2.sourceResidueAF m hm lambda).form p = 0 := by
  change ∀ p, complementCurvature (sourceRepresentative m) (fixedFull m hm lambda).form p = 0
  rw [SourceCanonicalHolonomyReadback.fixedFull_eq_framedPullback m hm lambda]
  exact framedPullback_flat (SourceCanonicalHolonomyReadback.fixedMap m hm)
    SourceExistingFamilyTransport.sourceWeyl (HonestLift.retainedFull m hm lambda)
    (SourceCanonicalHolonomyReadback.retainedFull_flat m hm lambda)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNormalizedBHolonomyReadback.LAST.txt" "BH:02:ACTUAL_ENDPOINT_FLATNESS_NOT_PASS")
  Lean.logInfo "BH:02:ACTUAL_ENDPOINT_FLATNESS_NOT_PASS"

theorem referenceB_flat (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    ∀ p, complementCurvature (sourceRepresentative m) (referenceB m hm lambda.val).form p = 0 := by
  exact normalize_flat m hm lambda.val (targetReferenceBeta m hm lambda.val)
    (referenceBetaSmooth m hm lambda.val) (SourceNFScalarReadbackV2.sourceReferenceAF m hm lambda.val)
    (referenceAF_flat m hm lambda)

theorem residueB_flat (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    ∀ p, complementCurvature (sourceRepresentative m) (residueB m hm lambda).form p = 0 := by
  exact normalize_flat m hm lambda.val
    (targetFullNativeBeta m hm (ActualTargetBirthInputs.targetFullResidueParameter m hm lambda))
    (residueBetaSmooth m hm lambda) (SourceNFScalarReadbackV2.sourceResidueAF m hm lambda)
    (residueAF_flat m hm lambda)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNormalizedBHolonomyReadback.LAST.txt" "BH:03:EXACT_BASED_HOLONOMY_NOT_PASS")
  Lean.logInfo "BH:03:EXACT_BASED_HOLONOMY_NOT_PASS"

theorem referenceB_based_holonomy (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    complementFlatHolonomy (sourceRepresentative m) (referenceB m hm lambda.val).form
      (referenceB m hm lambda.val).mem_su2 (referenceB m hm lambda.val).smooth
      (referenceB_flat m hm lambda) (SourceCanonicalHolonomyReadback.sourceBasepoint m) =
    SourceCanonicalHolonomyReadback.nativeSourceRepresentation m hm
      (HonestLift.retainedReference m hm lambda)
      (SourceCanonicalHolonomyReadback.retainedReference_flat m hm lambda) := by
  have he := normalize_based_holonomy m hm lambda.val (targetReferenceBeta m hm lambda.val)
    (referenceBetaSmooth m hm lambda.val) (SourceNFScalarReadbackV2.sourceReferenceAF m hm lambda.val)
    (referenceAF_flat m hm lambda)
  simpa only [referenceB, SourceNFScalarReadbackV2.sourceReferenceAF,
    SourceNFScalarReadbackV2.targetReferenceSmooth, HonestLift.retainedReference,
    SourceCanonicalHolonomyReadback.nativeSourceRepresentation,
    SourceCanonicalHolonomyReadback.fixedMap] using he

theorem residueB_based_holonomy (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    complementFlatHolonomy (sourceRepresentative m) (residueB m hm lambda).form
      (residueB m hm lambda).mem_su2 (residueB m hm lambda).smooth
      (residueB_flat m hm lambda) (SourceCanonicalHolonomyReadback.sourceBasepoint m) =
    SourceCanonicalHolonomyReadback.nativeSourceRepresentation m hm
      (HonestLift.retainedFull m hm lambda)
      (SourceCanonicalHolonomyReadback.retainedFull_flat m hm lambda) := by
  have he := normalize_based_holonomy m hm lambda.val
    (targetFullNativeBeta m hm (ActualTargetBirthInputs.targetFullResidueParameter m hm lambda))
    (residueBetaSmooth m hm lambda) (SourceNFScalarReadbackV2.sourceResidueAF m hm lambda)
    (residueAF_flat m hm lambda)
  simpa only [residueB, SourceNFScalarReadbackV2.sourceResidueAF,
    SourceCanonicalHolonomyReadback.fixedFull_eq_framedPullback,
    SourceCanonicalHolonomyReadback.nativeSourceRepresentation] using he

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNormalizedBHolonomyReadback.LAST.txt" "BH:04:ORIGINAL_REPRESENTATION_READBACK_NOT_PASS")
  Lean.logInfo "BH:04:ORIGINAL_REPRESENTATION_READBACK_NOT_PASS"

theorem referenceB_original_model (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    complementFlatHolonomy (sourceRepresentative m) (referenceB m hm lambda.val).form
      (referenceB m hm lambda.val).mem_su2 (referenceB m hm lambda.val).smooth
      (referenceB_flat m hm lambda) (SourceCanonicalHolonomyReadback.sourceBasepoint m) =
    (MulAut.conj (SourceCanonicalHolonomyReadback.canonicalReadbackFrame m hm
      (HonestLift.retainedReference m hm lambda)
      (SourceCanonicalHolonomyReadback.retainedReference_flat m hm lambda))).toMonoidHom.comp
        (SourceCanonicalHolonomyReadback.sourceReferenceModel m hm lambda) := by
  exact (referenceB_based_holonomy m hm lambda).trans
    (SourceCanonicalHolonomyReadback.nativeReference_original m hm lambda)

theorem residueB_original_model (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :
    complementFlatHolonomy (sourceRepresentative m) (residueB m hm lambda).form
      (residueB m hm lambda).mem_su2 (residueB m hm lambda).smooth
      (residueB_flat m hm lambda) (SourceCanonicalHolonomyReadback.sourceBasepoint m) =
    (MulAut.conj (SourceCanonicalHolonomyReadback.canonicalReadbackFrame m hm
      (HonestLift.retainedFull m hm lambda)
      (SourceCanonicalHolonomyReadback.retainedFull_flat m hm lambda) *
        SourceOriginalRepresentationComparison.residueComparisonFrame m hm lambda)).toMonoidHom.comp
          (SourceOriginalRepresentationComparison.fullSourceRepresentation m hm lambda) := by
  exact (residueB_based_holonomy m hm lambda).trans
    (SourceCanonicalHolonomyReadback.full_canonical_original_model m hm lambda)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNormalizedBHolonomyReadback.LAST.txt" "BH:05:SOURCE_EOF_NOT_PASS")
  Lean.logInfo "BH:05:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261021.SourceNormalizedBHolonomyReadback
