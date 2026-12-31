import KnotHolonomy.ProofExecution20261021.SourceExistingFamilyTransport
import KnotHolonomy.Handoff20261011.ActualTargetBirthFullCohomology
import KnotHolonomy.ProofExecution20261018.Task0204PreferredIdentification
import KnotHolonomy.ProofExecution20261020.Task0204PreferredPresentation

/-! Fixed actual movie + reflection and its exact existing marked based group.
No arbitrary class-equality choice is used. This stable provider supplies the
same physical map to metric/core transport. Connection holonomy/closed graph
readback remains separately owned; defining a representation is not that proof.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ChernSimonsFunctional
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open SourceExistingFamilyTransport
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology

run_cmd Lean.logInfo "SOURCE_MARKED_START_FIXED_MOVIE"

abbrev sourceRepresentative (m : ℕ) : Representative :=
  OrientedDoubleTwistEmbedding.actualRepresentative m

/-- The ALREADY PROVED actual whole movie, with its pointwise clock/orientation data. -/
abbrev fixedEndpointDiffeomorph (m : ℕ) (hm : 2 ≤ m) :=
  TargetActualMeridian.actualEndpointComplementDiffeomorph m hm

/-- Exact movie followed by the existing literal orientation-reversing reflection. -/
def fixedComplementDiffeomorph (m : ℕ) (hm : 2 ≤ m) :
    KnotComplement.Complement (sourceRepresentative m) ≃ₘ⟮𝓡 3, 𝓡 3⟯
      KnotComplement.Complement (targetRepresentative m) :=
  (fixedEndpointDiffeomorph m hm).trans (sourceEndpointTargetComplementDiffeomorph m)

@[simp] theorem fixedComplementDiffeomorph_apply_coe (m : ℕ) (hm : 2 ≤ m)
    (p : KnotComplement.Complement (sourceRepresentative m)) :
    (fixedComplementDiffeomorph m hm p : S3) =
      TwoTermRationalNumerator.spherePlaneMirror
        (TargetActualMeridian.actualEndpointSphereDiffeomorph m hm (p : S3)) := rfl

/-- The source endpoint clock is the existing positive clock, not a newly selected reparametrization. -/
theorem fixed_movie_core_clock (m : ℕ) (hm : 2 ≤ m) (z : Circle) :
    TargetActualMeridian.actualEndpointSphereDiffeomorph m hm
      (sourceRepresentative m z) =
        sourceEndpointRepresentative m (TwoBoxSourceClock.sourceDiffeomorph m z) :=
  TargetActualMeridian.actualEndpointSphereDiffeomorph_pointwise m hm z

/-- Both canonical basepoints and the two geometric joining paths are retained. -/
abbrev fixedBasedGroupEquiv (m : ℕ) (hm : 2 ≤ m) :=
  TargetActualMeridian.canonicalActualTargetGroupEquiv m hm

theorem fixedBasedGroupEquiv_meridian (m : ℕ) (hm : 2 ≤ m) :
    fixedBasedGroupEquiv m hm
      (KnotExteriorPeripheralLoops.complementMeridian (sourceRepresentative m)) =
        (KnotExteriorPeripheralLoops.complementMeridian (targetRepresentative m))⁻¹ :=
  TargetActualMeridian.canonicalActualTargetGroupEquiv_meridian m hm

theorem fixedBasedGroupEquiv_preferredLongitude (m : ℕ) (hm : 2 ≤ m) :
    fixedBasedGroupEquiv m hm (DoubleTwistCanonicalPeripheral.preferredLongitude m) =
      KnotHolonomy.ProofContracts20261013.Representation.Preferred.targetPreferredLongitude m hm :=
  KnotHolonomy.ProofExecution20261018.Task0204.PreferredIdentification.preferredLongitudeTransportGoal m hm

/-- Preserve the full J o P map; fixed W is not asserted to undo J on the entire representation. -/
theorem targetPresentation_fixedBasedGroupEquiv (m : ℕ) (hm : 2 ≤ m)
    (gamma : KnotExteriorPeripheralLoops.ComplementGroup (sourceRepresentative m)) :
    targetPresentation m hm (fixedBasedGroupEquiv m hm gamma) =
      presentedMeridianFlip m
        (DoubleTwistPresentationComparison.positiveComplementPi1EquivCPresentation m gamma) :=
  targetPresentation_actualGroupEquiv_apply m hm gamma

run_cmd Lean.logInfo "SOURCE_MARKED_GEOMETRIC_MU_LAMBDA_SUPPLIED"

/-- Literal actual smooth pullback/conjugation; no holonomy identification is assumed. -/
def fixedReference (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    SmoothForm (sourceRepresentative m) :=
  constantFrameSmoothForm sourceWeyl
    (pullbackSmoothForm (fixedComplementDiffeomorph m hm)
      (KnotHolonomy.FullContracts20261013.HonestLift.retainedReference m hm lambda))

def fixedFull (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    SmoothForm (sourceRepresentative m) :=
  constantFrameSmoothForm sourceWeyl
    (pullbackSmoothForm (fixedComplementDiffeomorph m hm)
      (KnotHolonomy.FullContracts20261013.HonestLift.retainedFull m hm lambda))

def fixedFamily (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) (chi : ℝ → ℝ) :
    KnotHolonomy.FullContracts20261013.HonestLift.NativeFamily (sourceRepresentative m) := fun t =>
  constantFrameSmoothForm sourceWeyl
    (pullbackSmoothForm (fixedComplementDiffeomorph m hm)
      (KnotHolonomy.FullContracts20261013.HonestLift.retainedFamily m hm lambda chi t))

/-- Exact native coefficient evaluation on the SAME fixed actual geometric F and literal W. -/
@[simp] theorem fixedFamily_form_apply (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m)
    (chi : ℝ → ℝ) (t : ℝ) (p : KnotComplement.Complement (sourceRepresentative m))
    (u : TangentSpace (𝓡 3) p) :
    (fixedFamily m hm lambda chi t).form p u = sourceWeylMatrix *
      (KnotHolonomy.FullContracts20261013.HonestLift.retainedFamily m hm lambda chi t).form
        (fixedComplementDiffeomorph m hm p)
        (mfderiv (𝓡 3) (𝓡 3) (fixedComplementDiffeomorph m hm) p u) *
          !![0, -Complex.I; -Complex.I, 0] := by
  simp only [fixedFamily, constantFrameSmoothForm_form_apply, pullbackSmoothForm_form_apply,
    sourceWeyl_coe, sourceWeyl_inverse_coe]

/-- Genuine actual based group representation, before native holonomy readback.
The geometric based map and J remain explicit; no equality to the old model is postulated. -/
def pulledRepresentation (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    KnotExteriorPeripheralLoops.ComplementGroup (sourceRepresentative m) →* SU2 :=
  (MulAut.conj sourceWeyl).toMonoidHom.comp
    ((targetFullResidueRepresentation m hm lambda).comp (fixedBasedGroupEquiv m hm).toMonoidHom)

@[simp] theorem pulledRepresentation_apply (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m)
    (gamma : KnotExteriorPeripheralLoops.ComplementGroup (sourceRepresentative m)) :
    pulledRepresentation m hm lambda gamma = sourceWeyl *
      targetFullResidueRepresentation m hm lambda (fixedBasedGroupEquiv m hm gamma) *
        sourceWeyl⁻¹ := rfl

run_cmd Lean.logInfo "SOURCE_EOF_FIXED_MARKED_MAP_NOT_WHOLE_ALIGNMENT_PASS"
end KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment
