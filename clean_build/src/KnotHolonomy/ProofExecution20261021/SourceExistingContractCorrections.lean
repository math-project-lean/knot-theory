import KnotHolonomy.FullContracts20261013.FloerRepresentativeTransport
import KnotHolonomy.ProofExecution20261021.SourceExistingFamilyTransport

/-!
Existing OPEN contract corrections only; this module proves no physical Stokes,
CS, index or ASD theorem. The mirrored native objects stay mirrored. The SOURCE
family below lives on the endpoint SOURCE representative, proved in actualKnot's
class; no equality with the frozen actual representative or its metric is used.
Regular admission is referenced to the exact E20 Pro definition in the
separate integration specification; no unqualified local Raw substitute is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise

run_cmd Lean.logInfo "SOURCE_BOUNDARY_START_ACTUAL_NATIVE_OPEN_GOAL_CORRECTIONS"

namespace KnotHolonomy.ProofExecution20261021.SourceExistingContractCorrections
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofContracts20261013.AnalyticPath
open HonestLift SourceExistingFamilyTransport
open KnotHolonomy.Dots.Development.SphereIntegration

private theorem pullback_preserves_affine
    {K L : KnotHolonomy.Unknotting.KnotType.Representative}
    (e : KnotHolonomy.Family.KnotComplement.Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯
      KnotHolonomy.Family.KnotComplement.Complement L)
    (B R A : KnotHolonomy.Dots.Development.ChernSimonsFunctional.SmoothForm L)
    (c : ℝ) (h : B.form = R.form + c • (A.form - R.form)) :
    (pullbackSmoothForm e B).form = (pullbackSmoothForm e R).form + c •
      ((pullbackSmoothForm e A).form - (pullbackSmoothForm e R).form) := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  exact congrArg (fun F : KnotHolonomy.Dots.Development.ManifoldConnections.TangentMatrixForm
    (𝓡 3) (M := KnotHolonomy.Family.KnotComplement.Complement L) =>
      F (e p) (mfderiv (𝓡 3) (𝓡 3) e p u)) h

/-- The EXISTING ambient motion supplied by actual SOURCE knot-class equality.
It is smooth, unlike inferring smoothness from the direct homeomorph alone.
Its circle parametrization, marked peripherals and tubular adaptation stay OPEN. -/
def actualSourceToEndpointDiffeomorph (m : ℕ) (hm : 2 ≤ m) :
    KnotHolonomy.Family.KnotComplement.Complement
        (KnotHolonomy.Family.OrientedDoubleTwistEmbedding.actualRepresentative m) ≃ₘ⟮𝓡 3, 𝓡 3⟯
      KnotHolonomy.Family.KnotComplement.Complement (analyticSourceRepresentative m) :=
  (FloerRepresentativeTransport.ambientOfKnotEquality
    (K := KnotHolonomy.Family.OrientedDoubleTwistEmbedding.actualRepresentative m)
    (L := analyticSourceRepresentative m) (actualKnot_eq_sourceEndpoint m hm)).complement

/-- Actual SOURCE representative: the smooth pullback of Ad_W F*R.
No identification with the canonical marked SOURCE flat form is inferred. -/
def actualSourceReference (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) :
    KnotHolonomy.Dots.Development.ChernSimonsFunctional.SmoothForm
      (KnotHolonomy.Family.OrientedDoubleTwistEmbedding.actualRepresentative m) :=
  pullbackSmoothForm (actualSourceToEndpointDiffeomorph m hm)
    (endpointSourceReference m hm lambda)

def actualSourceFull (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) :
    KnotHolonomy.Dots.Development.ChernSimonsFunctional.SmoothForm
      (KnotHolonomy.Family.OrientedDoubleTwistEmbedding.actualRepresentative m) :=
  pullbackSmoothForm (actualSourceToEndpointDiffeomorph m hm)
    (endpointSourceFull m hm lambda)

/-- Explicit smooth native family on the SAME frozen actual representative.
The metric/cover/core/marked holonomy comparison is not supplied by this def. -/
def actualSourceFamily (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) :
    HonestLift.NativeFamily
      (KnotHolonomy.Family.OrientedDoubleTwistEmbedding.actualRepresentative m) := fun t =>
  pullbackSmoothForm (actualSourceToEndpointDiffeomorph m hm)
    (endpointSourceFamily m hm lambda chi t)

@[simp] theorem actualSourceFamily_form_apply (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (t : ℝ)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (KnotHolonomy.Family.OrientedDoubleTwistEmbedding.actualRepresentative m))
    (u : TangentSpace (𝓡 3) p) :
    (actualSourceFamily m hm lambda chi t).form p u =
      (endpointSourceFamily m hm lambda chi t).form
        (actualSourceToEndpointDiffeomorph m hm p)
        (mfderiv (𝓡 3) (𝓡 3) (actualSourceToEndpointDiffeomorph m hm) p u) := rfl

/-- Same full-to-reference affine formula on the frozen actual representative. -/
theorem actualSourceFamily_form_affine (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (t : ℝ) :
    (actualSourceFamily m hm lambda chi t).form =
      (actualSourceReference m hm lambda).form + (1 - chi t) •
        ((actualSourceFull m hm lambda).form - (actualSourceReference m hm lambda).form) := by
  exact pullback_preserves_affine (actualSourceToEndpointDiffeomorph m hm)
    (endpointSourceFamily m hm lambda chi t) (endpointSourceReference m hm lambda)
    (endpointSourceFull m hm lambda) (1 - chi t)
    (endpointSourceFamily_form_affine m hm lambda chi t)

run_cmd Lean.logInfo "SOURCE_BOUNDARY_ACTUAL_REP_NATIVE_FORMS_DECLARED"

/-- Corrected native Stokes specification for the UNCHANGED MIRRORED objects.
All integrability/convergence/orientation obligations remain outputs and OPEN. -/
def MirrorRetainedExteriorStokesGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ), CutoffConditions chi → ∀ z₀ : Circle,
      Integrable (exteriorFZDensity z₀ (retainedReference m hm lambda))
        (complementMeasure (targetRepresentative m)) ∧
      Integrable (exteriorFZDensity z₀ (retainedFull m hm lambda))
        (complementMeasure (targetRepresentative m)) ∧
      Tendsto (truncatedFZ z₀ (retainedReference m hm lambda))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (exteriorFZ z₀ (retainedReference m hm lambda))) ∧
      Tendsto (truncatedFZ z₀ (retainedFull m hm lambda))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (exteriorFZ z₀ (retainedFull m hm lambda))) ∧
      exteriorFZ z₀ (retainedReference m hm lambda) = 0 ∧
      kappa z₀ (retainedFamily m hm lambda chi) =
        exteriorFZ z₀ (retainedReference m hm lambda) -
          exteriorFZ z₀ (retainedFull m hm lambda) +
          lambda.val * retainedLongitudinalDifference m hm lambda


/-- Corrected signed action of the UNCHANGED MIRRORED full-to-reference family.
This is an OPEN goal, not a theorem or a new input to an old completed proof. -/
def MirrorRetainedActionGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ), CutoffConditions chi → ∀ z₀ : Circle,
      cylinderCSValue z₀ (retainedFamily m hm lambda chi) =
        -(KnotHolonomy.concretePhaseModel m hm).action (residueToPhaseParameter m lambda) ∧
      -4 * lambda.val ≤ cylinderCSValue z₀ (retainedFamily m hm lambda chi) ∧
      cylinderCSValue z₀ (retainedFamily m hm lambda chi) ≤ 0

/-- OPEN physical SOURCE action on the explicit Ad_W F* native family.
Same original closed residue interval and all admissible cutoffs/anchors. -/
def EndpointSourceActionGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ), CutoffConditions chi → ∀ z₀ : Circle,
      cylinderCSValue z₀ (endpointSourceFamily m hm lambda chi) =
        (KnotHolonomy.concretePhaseModel m hm).action (residueToPhaseParameter m lambda) ∧
      0 ≤ cylinderCSValue z₀ (endpointSourceFamily m hm lambda chi) ∧
      cylinderCSValue z₀ (endpointSourceFamily m hm lambda chi) ≤ 4 * lambda.val

/-- The original birth anchor remains a separate output obligation for SOURCE. -/
def EndpointSourceBirthNormalizationGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (chi : ℝ → ℝ), CutoffConditions chi →
    ∀ z₀ : Circle,
      cylinderCSValue z₀ (endpointSourceFamily m hm (birthResidue m hm) chi) = 0

/-- The same OPEN +e action statement on the frozen actual SOURCE representative.
This adds no input to Pro's original contract and proves no CS identity. -/
def ActualSourceActionGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ), CutoffConditions chi → ∀ z₀ : Circle,
      cylinderCSValue z₀ (actualSourceFamily m hm lambda chi) =
        (KnotHolonomy.concretePhaseModel m hm).action (residueToPhaseParameter m lambda) ∧
      0 ≤ cylinderCSValue z₀ (actualSourceFamily m hm lambda chi) ∧
      cylinderCSValue z₀ (actualSourceFamily m hm lambda chi) ≤ 4 * lambda.val

run_cmd Lean.logInfo "SOURCE_EOF_EXISTING_CONTRACT_CORRECTIONS_NOT_A_PASS"

end KnotHolonomy.ProofExecution20261021.SourceExistingContractCorrections
