import KnotHolonomy.ProofContracts20261013.Representation04SourcePeripheral
import KnotHolonomy.Dots.V2.RepresentationInput
import KnotHolonomy.FullContracts20261013.HonestLift
import KnotHolonomy.Dots.Development.ReferenceConnection.Pullback
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldGauge
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!
Existing-result SOURCE adapters only. This is an UNREGISTERED, UNCHECKED draft.
All representation/peripheral/phase conclusions below directly apply existing
SOURCE theorems. Raw endpoint pullback native forms are explicitly constructed. Literal W and its conjugated endpoint native forms are constructed; no agreement
with a marked SOURCE representation, pulled metric, cover, L2 unitary,
core/Hessian intertwiner, actual CS, ASD, count or Gamma is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
open Set
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofExecution20261021.SourceExistingFamilyTransport

/-- Exact original residue set; fixes namespace resolution without changing its domain. -/
abbrev birthTargetResidueInterval (m : ℕ) : Set ℝ :=
  KnotHolonomy.Handoff20261011.birthTargetResidueInterval m

run_cmd Lean.logInfo "SOURCE_BOUNDARY_START_EXISTING_FAMILY"

open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.V2
open KnotHolonomy.Handoff20261011.TargetConvention
open DoubleTwistCutMeridians KnotExteriorPeripheralLoops

/-- The existing actual SOURCE representative, without a mirror replacement. -/
abbrev sourceRepresentative (m : ℕ) : Representative :=
  OrientedDoubleTwistEmbedding.actualRepresentative m

/-- Existing SOURCE representation on its original actual based complement group. -/
abbrev sourceRepresentation (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) := RepresentationInput.representation m hm x hx

/-- Existing SAME nonzero vector; no new basis or eigenline is chosen. -/
abbrev sourceEigenvector (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) := RepresentationInput.eigenvector m hm x hx

/-- This representation's actual representative has the manuscript SOURCE class. -/
theorem sourceRepresentative_class (m : ℕ) :
    mk (sourceRepresentative m) = OrientedDoubleTwistEmbedding.actualKnot m := rfl

/-- Apply the existing actual preferred-longitude theorem, with beta, not -beta.
The parameter domain remains exactly the original rational strict interior. -/
theorem source_actual_preferred_eigenphases
    (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (hx : x ∈ spectralParameters m) :
    sourceEigenvector m hm x hx ≠ 0 ∧
      (sourceRepresentation m hm x hx
        (complementMeridian (sourceRepresentative m)) : SU2Characters.CMatrix).mulVec
          (sourceEigenvector m hm x hx) =
        RepresentationInput.meridianPhase m hm x • sourceEigenvector m hm x hx ∧
      (sourceRepresentation m hm x hx
        (DoubleTwistCanonicalPeripheral.preferredLongitude m) : SU2Characters.CMatrix).mulVec
          (sourceEigenvector m hm x hx) =
        Complex.exp ((((KnotHolonomy.concretePhaseModel m hm).beta
          (RepresentationInput.angle m x) : ℝ) : ℂ) * Complex.I) •
          sourceEigenvector m hm x hx :=
  DoubleTwistSpatialLongitudeWord.actual_same_vector_preferred_eigenvalues m hm x hx

/-- Exact explicit ratio phase, also already proved on the SOURCE preferred loop. -/
theorem source_actual_explicit_preferred_eigenphases
    (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (hx : x ∈ spectralParameters m) :
    sourceEigenvector m hm x hx ≠ 0 ∧
      (sourceRepresentation m hm x hx
        (complementMeridian (sourceRepresentative m)) : SU2Characters.CMatrix).mulVec
          (sourceEigenvector m hm x hx) =
        RepresentationInput.meridianPhase m hm x • sourceEigenvector m hm x hx ∧
      (sourceRepresentation m hm x hx
        (DoubleTwistCanonicalPeripheral.preferredLongitude m) : SU2Characters.CMatrix).mulVec
          (sourceEigenvector m hm x hx) =
        DoubleTwistPreferredLongitudeCalibration.explicitLongitudePhase m hm x •
          sourceEigenvector m hm x hx :=
  DoubleTwistPreferredLongitudeCalibration.actual_same_vector_explicit_eigenphases m hm x hx

/-- Exact pre-existing group-word theorem; this alias retains its full dependent type. -/
abbrev existing_source_preferred_word :=
  @DoubleTwistPreferredLongitudeCalibration.actual_preferred_explicit_model_word

/-- Exact pre-existing full meridian matrix, at theta=2*pi*omega. -/
abbrev existing_source_meridian_matrix :=
  @RepresentationInput.representation_meridian_exponential

/-- An alternative analytic representative with an ALREADY DEFINED mirror diffeomorphism.
This is not substituted for the frozen SourceSpectralPoint.representative. -/
abbrev analyticSourceRepresentative (m : ℕ) : Representative :=
  sourceEndpointRepresentative m

/-- The alternative is in the actual SOURCE knot class for every original m>=2. -/
theorem analyticSourceRepresentative_class (m : ℕ) (hm : 2 ≤ m) :
    mk (analyticSourceRepresentative m) = OrientedDoubleTwistEmbedding.actualKnot m :=
  (actualKnot_eq_sourceEndpoint m hm).symm

/-- Existing actual smooth complement reflection; endpoint SOURCE, not actual source. -/
def analyticSourceToMirrorComplementDiffeomorph (m : ℕ) :
    KnotComplement.Complement (analyticSourceRepresentative m) ≃ₘ⟮𝓡 3, 𝓡 3⟯
      KnotComplement.Complement (targetRepresentative m) :=
  sourceEndpointTargetComplementDiffeomorph m

@[simp] theorem analyticSourceToMirrorComplementDiffeomorph_apply_coe (m : ℕ)
    (p : KnotComplement.Complement (analyticSourceRepresentative m)) :
    (analyticSourceToMirrorComplementDiffeomorph m p : S3) =
      KnotHolonomy.Family.TwoTermRationalNumerator.spherePlaneMirror
        (p : S3) := rfl

/-- By contrast, the current direct actual-SOURCE adapter has homeomorph type.
Its declaration alone is not a source of smooth-form/metric/measure transport. -/
abbrev existing_actualSourceToMirrorComplementHomeomorph :=
  @actualTargetComplementHomeomorph


run_cmd Lean.logInfo "SOURCE_BOUNDARY_SOURCE_PERIPHERAL_DONE"

open Manifold
open KnotHolonomy.Dots.Development
open KnotHolonomy.Analysis.SU2AngularConnection
open ChernSimonsFunctional ManifoldConnections ReferenceConnection GaugeGeometry
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.FullContracts20261013
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology

/-- Bundle the existing native tangent pullback through the actual diffeomorphism.
There is no new smoothness premise: smoothness comes from A and e themselves. -/
def pullbackSmoothForm {K L : Representative}
    (e : KnotComplement.Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotComplement.Complement L)
    (A : SmoothForm L) : SmoothForm K where
  form := manifoldPullback (𝓡 3) (𝓡 3) A.form e
  mem_su2 p u := manifoldPullback_mem_su2 (𝓡 3) (𝓡 3) A.form e p u (A.mem_su2 (e p))
  smooth := by
    have h := manifoldPullback_contMDiffOn (𝓡 3) (𝓡 3) A.form e
      (s := Set.univ) (t := Set.univ) isOpen_univ e.contMDiff.contMDiffOn
      (fun _ _ => Set.mem_univ _) A.smooth.contMDiffOn
    exact contMDiffOn_univ.mp (by simpa using h)

@[simp] theorem pullbackSmoothForm_form_apply {K L : Representative}
    (e : KnotComplement.Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ KnotComplement.Complement L)
    (A : SmoothForm L) (p : KnotComplement.Complement K)
    (u : TangentSpace (𝓡 3) p) :
    (pullbackSmoothForm e A).form p u =
      A.form (e p) (mfderiv (𝓡 3) (𝓡 3) e p u) := rfl

/-- Actual constant SU2 frame change. This generic constructor does not choose W.
Calling this on a raw pullback does not assert it is an allowed framed gauge. -/
def constantFrameSmoothForm {K : Representative}
    (g : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) (A : SmoothForm K) : SmoothForm K where
  form := manifoldGaugeTransform (𝓡 3) A.form (fun _ => g)
  mem_su2 p u := manifoldGaugeTransform_mem_su2 (𝓡 3) A.form (fun _ => g) p u
    (A.mem_su2 p u) mdifferentiableAt_const
  smooth := manifoldGaugeTransform_contMDiff (𝓡 3) A.form (fun _ => g)
    A.smooth contMDiff_const

@[simp] theorem constantFrameSmoothForm_form_apply {K : Representative}
    (g : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) (A : SmoothForm K)
    (p : KnotComplement.Complement K) (u : TangentSpace (𝓡 3) p) :
    (constantFrameSmoothForm g A).form p u =
      (g : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * A.form p u *
        ((g⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) :
          KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) := by
  simp [constantFrameSmoothForm, manifoldGaugeTransform_apply, mvfderiv_const]
/-- Exact raw F* reference on the endpoint SOURCE complement.
The W frame correction and peripheral equality are separate, unproved edges. -/
def rawEndpointReference (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) : SmoothForm (analyticSourceRepresentative m) :=
  pullbackSmoothForm (analyticSourceToMirrorComplementDiffeomorph m)
    (HonestLift.retainedReference m hm lambda)

/-- Exact raw F* full form; it keeps the original retained pointwise choice. -/
def rawEndpointFull (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) : SmoothForm (analyticSourceRepresentative m) :=
  pullbackSmoothForm (analyticSourceToMirrorComplementDiffeomorph m)
    (HonestLift.retainedFull m hm lambda)

/-- Actual raw pullback of the original full-to-reference temporal family.
No contraction, based quotient/lift, metric or Hessian theorem is implied. -/
def rawEndpointFamily (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) :
    HonestLift.NativeFamily (analyticSourceRepresentative m) := fun t =>
  pullbackSmoothForm (analyticSourceToMirrorComplementDiffeomorph m)
    (HonestLift.retainedFamily m hm lambda chi t)

@[simp] theorem rawEndpointFamily_form_apply (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (t : ℝ)
    (p : KnotComplement.Complement (analyticSourceRepresentative m))
    (u : TangentSpace (𝓡 3) p) :
    (rawEndpointFamily m hm lambda chi t).form p u =
      (HonestLift.retainedFamily m hm lambda chi t).form
        (analyticSourceToMirrorComplementDiffeomorph m p)
        (mfderiv (𝓡 3) (𝓡 3) (analyticSourceToMirrorComplementDiffeomorph m) p u) := rfl

run_cmd Lean.logInfo "SOURCE_BOUNDARY_RAW_PULLBACK_DECLARED"

/-- The exact fixed W of the sign proposal; not ASDNormalConventions.weylMatrix. -/
def sourceWeylMatrix : Matrix2 := !![0, Complex.I; Complex.I, 0]

theorem sourceWeylMatrix_mem_unitary :
    sourceWeylMatrix ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceWeylMatrix, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]

theorem sourceWeylMatrix_det : sourceWeylMatrix.det = 1 := by
  simp [sourceWeylMatrix, Matrix.det_fin_two]

/-- The literal W bundled in Mathlib's actual determinant-one unitary group. -/
def sourceWeyl : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2 :=
  ⟨sourceWeylMatrix, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨sourceWeylMatrix_mem_unitary, sourceWeylMatrix_det⟩⟩

@[simp] theorem sourceWeyl_coe : (sourceWeyl : Matrix2) = sourceWeylMatrix := rfl

theorem sourceWeyl_inverse_coe :
    ((sourceWeyl⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : Matrix2) =
      !![0, -Complex.I; -Complex.I, 0] := by
  change star sourceWeylMatrix = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceWeylMatrix]

theorem sourceWeyl_conjugate_diagonal (a b : ℂ) :
    (sourceWeyl : Matrix2) * !![a, 0; 0, b] *
      ((sourceWeyl⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : Matrix2) =
        !![b, 0; 0, a] := by
  rw [sourceWeyl_coe, sourceWeyl_inverse_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceWeylMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf
  all_goals simp

theorem sourceWeyl_conjugate_H :
    (sourceWeyl : Matrix2) * KnotHolonomy.Analysis.SU2AngularConnection.H *
      ((sourceWeyl⁻¹ : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : Matrix2) =
        -KnotHolonomy.Analysis.SU2AngularConnection.H := by
  rw [KnotHolonomy.Analysis.SU2AngularConnection.H, sourceWeyl_conjugate_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Literal raw pullback affine identity; the temporal direction is unchanged. -/
theorem rawEndpointFamily_form_affine (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (t : ℝ) :
    (rawEndpointFamily m hm lambda chi t).form =
      (rawEndpointReference m hm lambda).form + (1 - chi t) •
        ((rawEndpointFull m hm lambda).form - (rawEndpointReference m hm lambda).form) := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  rfl

/-- The actual endpoint SOURCE reference form Ad_W F*R_t in the chosen frame. -/
def endpointSourceReference (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) : SmoothForm (analyticSourceRepresentative m) :=
  constantFrameSmoothForm sourceWeyl (rawEndpointReference m hm lambda)

/-- The actual endpoint SOURCE full form Ad_W F*A_t in the chosen frame. -/
def endpointSourceFull (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) : SmoothForm (analyticSourceRepresentative m) :=
  constantFrameSmoothForm sourceWeyl (rawEndpointFull m hm lambda)

/-- Actual endpoint SOURCE native form family Ad_W F*B_t.
This definition alone proves no flatness, holonomy, singular domain or CS theorem. -/
def endpointSourceFamily (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) :
    HonestLift.NativeFamily (analyticSourceRepresentative m) := fun t =>
  constantFrameSmoothForm sourceWeyl (rawEndpointFamily m hm lambda chi t)

/-- The concrete mfderiv and literal W evaluation; no hidden derivative term. -/
@[simp] theorem endpointSourceFamily_form_apply (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (t : ℝ)
    (p : KnotComplement.Complement (analyticSourceRepresentative m))
    (u : TangentSpace (𝓡 3) p) :
    (endpointSourceFamily m hm lambda chi t).form p u =
      sourceWeylMatrix *
        (HonestLift.retainedFamily m hm lambda chi t).form
          (analyticSourceToMirrorComplementDiffeomorph m p)
          (mfderiv (𝓡 3) (𝓡 3) (analyticSourceToMirrorComplementDiffeomorph m) p u) *
            !![0, -Complex.I; -Complex.I, 0] := by
  simp only [endpointSourceFamily, constantFrameSmoothForm_form_apply,
    rawEndpointFamily_form_apply, sourceWeyl_coe, sourceWeyl_inverse_coe]

/-- Exact full-to-reference affine formula for the constructed endpoint forms. -/
theorem endpointSourceFamily_form_affine (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (t : ℝ) :
    (endpointSourceFamily m hm lambda chi t).form =
      (endpointSourceReference m hm lambda).form + (1 - chi t) •
        ((endpointSourceFull m hm lambda).form - (endpointSourceReference m hm lambda).form) := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  simp only [endpointSourceFamily, endpointSourceReference, endpointSourceFull,
    constantFrameSmoothForm_form_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply]
  have hraw := congrArg (fun A : TangentMatrixForm (𝓡 3)
    (M := KnotComplement.Complement (analyticSourceRepresentative m)) => A p u)
      (rawEndpointFamily_form_affine m hm lambda chi t)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply] at hraw
  rw [hraw]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
run_cmd Lean.logInfo "SOURCE_EOF_EXISTING_FAMILY_NOT_A_PASS"

end KnotHolonomy.ProofExecution20261021.SourceExistingFamilyTransport





