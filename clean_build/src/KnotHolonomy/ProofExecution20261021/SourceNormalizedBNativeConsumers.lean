import KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollaredCommonDomain
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeSelfAdjoint
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeBirthCompactness
import KnotHolonomy.Handoff20261011.NativeGraphCompactDomainTransfer
import KnotHolonomy.Handoff20261011.ActualTargetFullDomain

/-!
Pointwise consequences for the actually constructed normalized SOURCE connections.
The existing radial reference on the same native cone compares the domains and
provides compactness through the existing native graph inclusion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false
set_option maxHeartbeats 200000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Handoff20261011 ActualTargetBirthInputs
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open FlatCorrespondence SingularAnalysis SingularAnalysis.FixedCone
open SU2HilbertTrace SU2OneForm FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Handoff20261011.NativeGraphCompactDomainTransfer
open KnotHolonomy.ProofExecution20261021 SourceMarkedFamilyAlignment SourceOriginalCollarGaugeNormalization
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
attribute [local instance] KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261021.SourceNormalizedBNativeConsumers

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceNormalizedBNativeConsumers.LAST.txt" "B_NATIVE:01:PREFIX_SYNC_200K_NOT_PASS")
  Lean.logInfo "B_NATIVE:01:PREFIX_SYNC_200K_NOT_PASS"

theorem family_minimal_domain_eq_reference :
  ∀ (m : ℕ) (hm : 2 ≤ m) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ),
  (minimalHessian (sourceRepresentative m) hnu z₀
      (referenceConnection (sourceRepresentative m) lambda.val)
      (referenceConnection_mem_su2 (sourceRepresentative m) lambda.val)
      (referenceConnection_contMDiff (sourceRepresentative m) lambda.val)).domain = (minimalHessian (sourceRepresentative m) hnu z₀ (familyB m hm lambda chi tau).form
      (familyB m hm lambda chi tau).mem_su2 (familyB m hm lambda chi tau).smooth).domain := by
  intro m hm nu hnu z₀ lambda chi tau
  exact native_collared_minimal_domain_eq_reference (sourceRepresentative m) hnu z₀
    (familyB m hm lambda chi tau).form (familyB m hm lambda chi tau).mem_su2 (familyB m hm lambda chi tau).smooth
    lambda.val (sourceBeta m hm lambda.val (SourceNFScalarReadbackV2.familyBeta m hm lambda chi tau))
    (family_longitude_smooth m hm lambda chi tau)
    (r0 m hm) (radius_spec m hm).1 (family_collar m hm lambda chi tau)

theorem family_reference_graph_norm_equiv :
  ∀ (m : ℕ) (hm : 2 ≤ m) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ),
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : H (sourceRepresentative m) nu)
    (hx : x ∈ (minimalHessian (sourceRepresentative m) hnu z₀ (familyB m hm lambda chi tau).form
      (familyB m hm lambda chi tau).mem_su2 (familyB m hm lambda chi tau).smooth).domain)
    (hxR : x ∈ (minimalHessian (sourceRepresentative m) hnu z₀
      (referenceConnection (sourceRepresentative m) lambda.val)
      (referenceConnection_mem_su2 (sourceRepresentative m) lambda.val)
      (referenceConnection_contMDiff (sourceRepresentative m) lambda.val)).domain),
    max ‖x‖ ‖minimalHessian (sourceRepresentative m) hnu z₀
      (referenceConnection (sourceRepresentative m) lambda.val)
      (referenceConnection_mem_su2 (sourceRepresentative m) lambda.val)
      (referenceConnection_contMDiff (sourceRepresentative m) lambda.val) ⟨x, hxR⟩‖ ≤ C * max ‖x‖ ‖minimalHessian (sourceRepresentative m) hnu z₀ (familyB m hm lambda chi tau).form
      (familyB m hm lambda chi tau).mem_su2 (familyB m hm lambda chi tau).smooth ⟨x, hx⟩‖ ∧
    max ‖x‖ ‖minimalHessian (sourceRepresentative m) hnu z₀ (familyB m hm lambda chi tau).form
      (familyB m hm lambda chi tau).mem_su2 (familyB m hm lambda chi tau).smooth ⟨x, hx⟩‖ ≤ C * max ‖x‖ ‖minimalHessian (sourceRepresentative m) hnu z₀
      (referenceConnection (sourceRepresentative m) lambda.val)
      (referenceConnection_mem_su2 (sourceRepresentative m) lambda.val)
      (referenceConnection_contMDiff (sourceRepresentative m) lambda.val) ⟨x, hxR⟩‖ := by
  intro m hm nu hnu z₀ lambda chi tau
  exact native_collared_reference_graph_norm_equiv (sourceRepresentative m) hnu z₀
    (familyB m hm lambda chi tau).form (familyB m hm lambda chi tau).mem_su2 (familyB m hm lambda chi tau).smooth
    lambda.val (sourceBeta m hm lambda.val (SourceNFScalarReadbackV2.familyBeta m hm lambda chi tau))
    (family_longitude_smooth m hm lambda chi tau)
    (r0 m hm) (radius_spec m hm).1 (family_collar m hm lambda chi tau)

private theorem upper_lt_half (m : ℕ) (hm : 2 ≤ m) :
    birthTargetUpperResidue m < (1 : ℝ) / 2 :=
  (birthTargetResidue_bounds m hm).2.2.trans (by norm_num)

private theorem threshold_gap (m : ℕ) (hm : 2 ≤ m) {n : ℕ}
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ)) :
    1 < (n : ℝ) * boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m) :=
  (div_lt_iff₀ (boundaryGap_pos (birthTargetResidue_bounds m hm).1 (upper_lt_half m hm))).mp
    ((le_max_right _ _).trans_lt hlarge)

theorem family_minimal_isSelfAdjoint_of_integer_threshold :
  ∀ (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ),
  IsSelfAdjoint (minimalHessian (sourceRepresentative m) hnu z₀ (familyB m hm lambda chi tau).form
      (familyB m hm lambda chi tau).mem_su2 (familyB m hm lambda chi tau).smooth) := by
  intro m hm n hnu z₀ hlarge lambda chi tau
  exact native_collared_minimal_isSelfAdjoint_of_integer_threshold (sourceRepresentative m) hnu z₀
    (birthTargetResidue_bounds m hm).1 (birthTargetResidue_bounds m hm).2.1 (upper_lt_half m hm) hlarge
    (familyB m hm lambda chi tau).form (familyB m hm lambda chi tau).mem_su2 (familyB m hm lambda chi tau).smooth
    lambda.property (sourceBeta m hm lambda.val (SourceNFScalarReadbackV2.familyBeta m hm lambda chi tau))
    (family_longitude_smooth m hm lambda chi tau)
    (r0 m hm) (radius_spec m hm).1 (family_collar m hm lambda chi tau)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNormalizedBNativeConsumers.LAST.txt" "B_NATIVE:02:FAMILY_SAME_RESIDUE_AND_SA_NOT_PASS")
  Lean.logInfo "B_NATIVE:02:FAMILY_SAME_RESIDUE_AND_SA_NOT_PASS"

private theorem collared_domain_eq_lower (m : ℕ) (hm : 2 ≤ m) {n : ℕ}
    (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m)
    (B : ChernSimonsFunctional.SmoothForm (sourceRepresentative m)) (beta : CircleForm)
    (hbeta : BetaSmooth beta)
    (hcollar : NativeCollarNormalForm (sourceRepresentative m) B.form lambda.val beta (r0 m hm)) :
    (minimalHessian (sourceRepresentative m) hnu z₀
      (referenceConnection (sourceRepresentative m) (birthTargetLowerResidue m))
      (referenceConnection_mem_su2 (sourceRepresentative m) (birthTargetLowerResidue m))
      (referenceConnection_contMDiff (sourceRepresentative m) (birthTargetLowerResidue m))).domain =
      (minimalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).domain :=
  native_birth_minimal_domain_eq (sourceRepresentative m) hnu z₀
    (birthTargetResidue_bounds m hm).1 (upper_lt_half m hm) lambda.property (threshold_gap m hm hlarge)
    B.form B.mem_su2 B.smooth beta hbeta (r0 m hm) (radius_spec m hm).1 hcollar

private theorem compact_of_domain_eq_lower (m : ℕ) (hm : 2 ≤ m) {n : ℕ}
    (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (B : ChernSimonsFunctional.SmoothForm (sourceRepresentative m))
    (hd : (minimalHessian (sourceRepresentative m) hnu z₀
      (referenceConnection (sourceRepresentative m) (birthTargetLowerResidue m))
      (referenceConnection_mem_su2 (sourceRepresentative m) (birthTargetLowerResidue m))
      (referenceConnection_contMDiff (sourceRepresentative m) (birthTargetLowerResidue m))).domain =
      (minimalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).domain) :
    IsCompactOperator (nativeGraphValue (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth) := by
  have hc := nativeBirthGraphValue_isCompact_of_integer_threshold (sourceRepresentative m) hnu z₀
    (birthTargetResidue_bounds m hm).1 (birthTargetResidue_bounds m hm).2.1
    (upper_lt_half m hm) hlarge
  exact nativeGraphValue_compact_of_domain_le (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth
    (referenceConnection (sourceRepresentative m) (birthTargetLowerResidue m))
    (referenceConnection_mem_su2 (sourceRepresentative m) (birthTargetLowerResidue m))
    (referenceConnection_contMDiff (sourceRepresentative m) (birthTargetLowerResidue m)) hd.symm.le hc

theorem family_minimal_domain_eq_lower_reference :
  ∀ (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ),
  (minimalHessian (sourceRepresentative m) hnu z₀
      (referenceConnection (sourceRepresentative m) (birthTargetLowerResidue m))
      (referenceConnection_mem_su2 (sourceRepresentative m) (birthTargetLowerResidue m))
      (referenceConnection_contMDiff (sourceRepresentative m) (birthTargetLowerResidue m))).domain = (minimalHessian (sourceRepresentative m) hnu z₀ (familyB m hm lambda chi tau).form
      (familyB m hm lambda chi tau).mem_su2 (familyB m hm lambda chi tau).smooth).domain := by
  intro m hm n hnu z₀ hlarge lambda chi tau
  exact collared_domain_eq_lower m hm hnu z₀ hlarge lambda (familyB m hm lambda chi tau)
    (sourceBeta m hm lambda.val (SourceNFScalarReadbackV2.familyBeta m hm lambda chi tau)) (family_longitude_smooth m hm lambda chi tau)
    (family_collar m hm lambda chi tau)

theorem family_graph_value_isCompact_of_integer_threshold :
  ∀ (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ),
  IsCompactOperator (nativeGraphValue (sourceRepresentative m) hnu z₀ (familyB m hm lambda chi tau).form
      (familyB m hm lambda chi tau).mem_su2 (familyB m hm lambda chi tau).smooth) := by
  intro m hm n hnu z₀ hlarge lambda chi tau
  exact compact_of_domain_eq_lower m hm hnu z₀ hlarge (familyB m hm lambda chi tau)
    (family_minimal_domain_eq_lower_reference m hm hnu z₀ hlarge lambda chi tau)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNormalizedBNativeConsumers.LAST.txt" "B_NATIVE:03:FAMILY_FIXED_LOWER_AND_COMPACT_NOT_PASS")
  Lean.logInfo "B_NATIVE:03:FAMILY_FIXED_LOWER_AND_COMPACT_NOT_PASS"

private theorem endpoint_native (m : ℕ) (hm : 2 ≤ m) {n : ℕ}
    (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m)
    (B : ChernSimonsFunctional.SmoothForm (sourceRepresentative m)) (beta : CircleForm)
    (hbeta : BetaSmooth beta)
    (hcollar : NativeCollarNormalForm (sourceRepresentative m) B.form lambda.val beta (r0 m hm)) :
    (minimalHessian (sourceRepresentative m) hnu z₀
      (referenceConnection (sourceRepresentative m) (birthTargetLowerResidue m))
      (referenceConnection_mem_su2 (sourceRepresentative m) (birthTargetLowerResidue m))
      (referenceConnection_contMDiff (sourceRepresentative m) (birthTargetLowerResidue m))).domain =
      (minimalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).domain ∧
    (minimalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth).adjoint =
      minimalHessian (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth ∧
    IsCompactOperator (nativeGraphValue (sourceRepresentative m) hnu z₀ B.form B.mem_su2 B.smooth) := by
  have hd := collared_domain_eq_lower m hm hnu z₀ hlarge lambda B beta hbeta hcollar
  exact ⟨hd, native_collared_minimal_adjoint_eq_self_of_integer_threshold (sourceRepresentative m) hnu z₀
    (birthTargetResidue_bounds m hm).1 (birthTargetResidue_bounds m hm).2.1 (upper_lt_half m hm)
    hlarge B.form B.mem_su2 B.smooth lambda.property beta hbeta (r0 m hm) (radius_spec m hm).1 hcollar,
    compact_of_domain_eq_lower m hm hnu z₀ hlarge B hd⟩

theorem reference_endpoint_native :
  ∀ (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m),
  (minimalHessian (sourceRepresentative m) hnu z₀
      (referenceConnection (sourceRepresentative m) (birthTargetLowerResidue m))
      (referenceConnection_mem_su2 (sourceRepresentative m) (birthTargetLowerResidue m))
      (referenceConnection_contMDiff (sourceRepresentative m) (birthTargetLowerResidue m))).domain = (minimalHessian (sourceRepresentative m) hnu z₀ (referenceB m hm lambda.val).form
      (referenceB m hm lambda.val).mem_su2 (referenceB m hm lambda.val).smooth).domain ∧
  (minimalHessian (sourceRepresentative m) hnu z₀ (referenceB m hm lambda.val).form
      (referenceB m hm lambda.val).mem_su2 (referenceB m hm lambda.val).smooth).adjoint = minimalHessian (sourceRepresentative m) hnu z₀ (referenceB m hm lambda.val).form
      (referenceB m hm lambda.val).mem_su2 (referenceB m hm lambda.val).smooth ∧
  IsCompactOperator (nativeGraphValue (sourceRepresentative m) hnu z₀ (referenceB m hm lambda.val).form
      (referenceB m hm lambda.val).mem_su2 (referenceB m hm lambda.val).smooth) := by
  intro m hm n hnu z₀ hlarge lambda
  exact endpoint_native m hm hnu z₀ hlarge lambda (referenceB m hm lambda.val)
    (sourceBeta m hm lambda.val (targetReferenceBeta m hm lambda.val)) (reference_longitude_smooth m hm lambda.val) (reference_collar m hm lambda.val)

theorem residue_endpoint_native :
  ∀ (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hlarge : max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
      (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) < (n : ℝ))
    (lambda : birthTargetResidueInterval m),
  (minimalHessian (sourceRepresentative m) hnu z₀
      (referenceConnection (sourceRepresentative m) (birthTargetLowerResidue m))
      (referenceConnection_mem_su2 (sourceRepresentative m) (birthTargetLowerResidue m))
      (referenceConnection_contMDiff (sourceRepresentative m) (birthTargetLowerResidue m))).domain = (minimalHessian (sourceRepresentative m) hnu z₀ (residueB m hm lambda).form
      (residueB m hm lambda).mem_su2 (residueB m hm lambda).smooth).domain ∧
  (minimalHessian (sourceRepresentative m) hnu z₀ (residueB m hm lambda).form
      (residueB m hm lambda).mem_su2 (residueB m hm lambda).smooth).adjoint = minimalHessian (sourceRepresentative m) hnu z₀ (residueB m hm lambda).form
      (residueB m hm lambda).mem_su2 (residueB m hm lambda).smooth ∧
  IsCompactOperator (nativeGraphValue (sourceRepresentative m) hnu z₀ (residueB m hm lambda).form
      (residueB m hm lambda).mem_su2 (residueB m hm lambda).smooth) := by
  intro m hm n hnu z₀ hlarge lambda
  exact endpoint_native m hm hnu z₀ hlarge lambda (residueB m hm lambda)
    (sourceBeta m hm lambda.val
      (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda))) (residue_longitude_smooth m hm lambda) (residue_collar m hm lambda)

theorem full_native_at_residue_eq :
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m),
  fullNativeB m hm (targetFullResidueParameter m hm lambda) = residueB m hm lambda := by
  intro m hm lambda
  unfold fullNativeB residueB
  rw [targetFullResidueParameter_frequency m hm lambda,
    SourceNFScalarReadbackV2.sourceResidueAF_eq_fullNativeAF m hm lambda]

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNormalizedBNativeConsumers.LAST.txt" "B_NATIVE:04:SOURCE_EOF_NOT_PASS")
  Lean.logInfo "B_NATIVE:04:SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ProofExecution20261021.SourceNormalizedBNativeConsumers
attribute [local instance] KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
