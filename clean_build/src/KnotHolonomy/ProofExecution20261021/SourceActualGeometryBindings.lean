import KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment
import KnotHolonomy.ProofExecution20261021.SourceAnalyticTransport
import KnotHolonomy.ProofExecution20261021.SourceSmoothCoreTransport
import KnotHolonomy.ProofExecution20261021.SourceNativePullbackNaturality

/-! Actual SOURCE instantiations of the SAME fixed movie/reflection and native
metric, measure, L2 and ALL smooth compact pairs. These are real source-point
objects. No Hodge/Hessian/min-max/singular-domain or canonical-holonomy claim.
UNREGISTERED mutable draft: Native is forbidden until every parent is published
and Root has bound its complete model/contracts. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
open Set Function Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.TargetConvention
open SourceExistingFamilyTransport SourceAnalyticTransport SourceSmoothCoreTransport
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology

private abbrev birthTargetResidueInterval (m : ℕ) : Set ℝ :=
  KnotHolonomy.Handoff20261011.birthTargetResidueInterval m

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceActualGeometryBindings.LAST.txt" "SOURCE_ACTUAL_GEOMETRY_START_FIXED_MOVIE_NOT_A_PASS")
  Lean.logInfo "SOURCE_ACTUAL_GEOMETRY_START_FIXED_MOVIE_NOT_A_PASS"

abbrev sourceK (m : ℕ) : Representative := OrientedDoubleTwistEmbedding.actualRepresentative m
abbrev targetK (m : ℕ) : Representative := targetRepresentative m
abbrev actualF (m : ℕ) (hm : 2 ≤ m) :=
  SourceMarkedFamilyAlignment.fixedComplementDiffeomorph m hm

@[simp] theorem actualF_apply_coe (m : ℕ) (hm : 2 ≤ m) (p : Complement (sourceK m)) :
    (actualF m hm p : S3) = TwoTermRationalNumerator.spherePlaneMirror
      (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm (p : S3)) :=
  SourceMarkedFamilyAlignment.fixedComplementDiffeomorph_apply_coe m hm p

def actualMetric (m : ℕ) (hm : 2 ≤ m) (nu : ℝ) (p : Complement (sourceK m))
    (u v : TangentSpace (𝓡 3) p) : ℝ := pulledConeInner (actualF m hm) nu p u v

theorem actualMetric_positive (m : ℕ) (hm : 2 ≤ m) {nu : ℝ} (hnu : nu ≠ 0)
    (p : Complement (sourceK m)) (u : TangentSpace (𝓡 3) p) (hu : u ≠ 0) :
    0 < actualMetric m hm nu p u u :=
  pulledConeInner_self_pos (actualF m hm) hnu p u hu

def actualMeasure (m : ℕ) (hm : 2 ≤ m) (nu : ℝ) : Measure (Complement (sourceK m)) :=
  pulledConeMeasure (actualF m hm) nu

/-- Actual positive sqrt(det g_s) volume, in the actual source chart F. -/
theorem actualMeasure_coordinate_density (m : ℕ) (hm : 2 ≤ m) (nu : ℝ) (z0 : Circle) :
    Measure.map (pulledCoordinates (actualF m hm) z0) (actualMeasure m hm nu) =
      (volume : Measure R3).withDensity (pulledCoordinateVolumeDensity (actualF m hm) nu z0) :=
  pulledConeMeasure_map_coordinates (actualF m hm) nu z0

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceActualGeometryBindings.LAST.txt" "SOURCE_ACTUAL_GEOMETRY_MEASURE_DENSITY_DEFINED")
  Lean.logInfo "SOURCE_ACTUAL_GEOMETRY_MEASURE_DENSITY_DEFINED"

/-- Source and target are real point spaces with their displayed positive measures. -/
theorem actualF_measurePreserving (m : ℕ) (hm : 2 ≤ m) (nu : ℝ) :
    MeasurePreserving (actualF m hm) (actualMeasure m hm nu) (patchedConeMeasure (targetK m) nu) :=
  measurePreserving_pulledCone (actualF m hm) nu

abbrev actualH (m : ℕ) (hm : 2 ≤ m) (nu : ℝ) := PulledH (actualF m hm) nu
abbrev actualU (m : ℕ) (hm : 2 ≤ m) (nu : ℝ) := sourceU (actualF m hm) nu
abbrev actualV (m : ℕ) (hm : 2 ≤ m) (nu : ℝ) := sourceV (actualF m hm) nu

theorem actualU_native (m : ℕ) (hm : 2 ≤ m) (nu : ℝ) (z0 : Circle)
    (u : NativeField (targetK m)) (hu : NativeMemL2 (targetK m) nu z0 u) :
    actualU m hm nu (toH (targetK m) nu z0 u hu) =
      toPulledH (actualF m hm) nu z0 (pullExtendedField (actualF m hm) u)
        (pullExtendedField_memL2 (actualF m hm) nu z0 u hu) :=
  sourceU_native_realization (actualF m hm) nu z0 u hu

theorem actualV_native (m : ℕ) (hm : 2 ≤ m) (nu : ℝ) (z0 : Circle)
    (u : NativeField (targetK m)) (hu : NativeMemL2 (targetK m) nu z0 u) :
    actualV m hm nu (toH (targetK m) nu z0 u hu) =
      toPulledH (actualF m hm) nu z0 (signedPullExtendedField (actualF m hm) u)
        (signedPullExtendedField_memL2 (actualF m hm) nu z0 u hu) :=
  sourceV_native_realization (actualF m hm) nu z0 u hu

/-- All actual source smooth compact pairs, not an image definition. -/
abbrev actualCore (m : ℕ) (hm : 2 ≤ m) (nu : ℝ) (z0 : Circle) :=
  pulledCompactSmoothCore (actualF m hm) nu z0
abbrev actualCoreU (m : ℕ) (hm : 2 ≤ m) (nu : ℝ) (z0 : Circle) :=
  compactCoreU (actualF m hm) nu z0
abbrev actualCoreV (m : ℕ) (hm : 2 ≤ m) (nu : ℝ) (z0 : Circle) :=
  compactCoreV (actualF m hm) nu z0

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceActualGeometryBindings.LAST.txt" "SOURCE_ACTUAL_GEOMETRY_WHOLE_NATIVE_CORE")
  Lean.logInfo "SOURCE_ACTUAL_GEOMETRY_WHOLE_NATIVE_CORE"

/-- The linear carrier is tied below to every actual native SOURCE core value. -/
def actualCoreToH (m : ℕ) (hm : 2 ≤ m) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle) :
    actualCore m hm nu z0 →ₗ[ℝ] actualH m hm nu :=
  (actualU m hm nu).toLinearEquiv.toLinearMap.comp
    ((compactCoreToH (targetK m) z0 hnu).comp (actualCoreU m hm nu z0).symm.toLinearMap)

theorem actualCoreToH_native (m : ℕ) (hm : 2 ≤ m) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (u : actualCore m hm nu z0) :
    actualCoreToH m hm hnu z0 u =
      compactCoreToPulledH (actualF m hm) hnu z0 u := by
  change sourceU (actualF m hm) nu
    (compactCoreToH (targetK m) z0 hnu ((compactCoreU (actualF m hm) nu z0).symm u)) = _
  simpa only [LinearEquiv.apply_symm_apply] using
    (compactCoreU_L2 (actualF m hm) hnu z0 ((compactCoreU (actualF m hm) nu z0).symm u)).symm

theorem actualCoreU_L2 (m : ℕ) (hm : 2 ≤ m) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (u : compactSmoothCore (targetK m) nu z0) :
    actualCoreToH m hm hnu z0 (actualCoreU m hm nu z0 u) =
      actualU m hm nu (compactCoreToH (targetK m) z0 hnu u) := by
  rw [actualCoreToH_native]
  exact compactCoreU_L2 (actualF m hm) hnu z0 u

theorem actualCoreV_L2 (m : ℕ) (hm : 2 ≤ m) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (u : compactSmoothCore (targetK m) nu z0) :
    actualCoreToH m hm hnu z0 (actualCoreV m hm nu z0 u) =
      actualV m hm nu (compactCoreToH (targetK m) z0 hnu u) := by
  rw [actualCoreToH_native]
  exact compactCoreV_L2 (actualF m hm) hnu z0 u

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceActualGeometryBindings.LAST.txt" "SOURCE_ACTUAL_GEOMETRY_WHOLE_COMPACT_CORE_NATIVE_READBACK_DECLARED")
  Lean.logInfo "SOURCE_ACTUAL_GEOMETRY_WHOLE_COMPACT_CORE_NATIVE_READBACK_DECLARED"

/-- Exactly the same smooth full endpoint as the fixed marked-model provider. -/
abbrev actualFull (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m) :=
  SourceMarkedFamilyAlignment.fixedFull m hm lam
abbrev actualReference (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m) :=
  SourceMarkedFamilyAlignment.fixedReference m hm lam

theorem actualFull_flat (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m)
    (p : Complement (sourceK m)) :
    complementCurvature (sourceK m) (actualFull m hm lam).form p = 0 := by
  change complementCurvature (sourceK m)
    (SourceNativePullbackNaturality.framedPullback (actualF m hm) sourceWeyl
      (KnotHolonomy.FullContracts20261013.HonestLift.retainedFull m hm lam)).form p = 0
  exact SourceNativePullbackNaturality.framedPullback_retainedFull_flat m hm lam (actualF m hm) sourceWeyl p

theorem actualReference_flat (m : ℕ) (hm : 2 ≤ m) (lam : birthTargetResidueInterval m)
    (p : Complement (sourceK m)) :
    complementCurvature (sourceK m) (actualReference m hm lam).form p = 0 := by
  change complementCurvature (sourceK m)
    (SourceNativePullbackNaturality.framedPullback (actualF m hm) sourceWeyl
      (KnotHolonomy.FullContracts20261013.HonestLift.retainedReference m hm lam)).form p = 0
  exact SourceNativePullbackNaturality.framedPullback_retainedReference_flat m hm lam (actualF m hm) sourceWeyl p

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceActualGeometryBindings.LAST.txt" "SOURCE_ACTUAL_GEOMETRY_EOF_NOT_HESSIAN_OR_DOMAIN_PASS")
  Lean.logInfo "SOURCE_ACTUAL_GEOMETRY_EOF_NOT_HESSIAN_OR_DOMAIN_PASS"
end KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
