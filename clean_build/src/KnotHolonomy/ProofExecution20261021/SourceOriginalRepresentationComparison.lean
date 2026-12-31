import KnotHolonomy.ProofExecution20261021.SourceExistingFamilyTransport
import KnotHolonomy.Handoff20261011.ActualTargetBirthFullCohomology
import KnotHolonomy.Handoff20261011.PresentedMeridianFlip
import KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment
import Mathlib.Tactic

/-! Exact original full SOURCE model comparison. UNREGISTERED/UNCHECKED draft.
The actual forms/F/U/V and all peripheral signs are unchanged. In particular,
fixed W is not asserted to remove J. All conjugators below are actual SU2
expressions. This module does not supply analytic/gauge/domain conclusions. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.BirthMeridionalFullInterval
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.V2
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceExistingFamilyTransport

namespace KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
attribute [local instance] KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalRepresentationComparison.LAST.txt" "SOURCE_ORIGINAL_COMPARISON_START")
  Lean.logInfo "SOURCE_ORIGINAL_COMPARISON_START"

/-- No normalization denominator or conjugacy choice occurs, even at birth. -/
def birthSwapInverseFrame (m : ℕ) (u : ℝ) : SU2 :=
  birthRotation (birthPhaseS m u) * birthSignGauge * SourceExistingFamilyTransport.sourceWeyl

def fullBirthConjugator (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) : SU2 :=
  fullBirthRepresentation m hm t ((CPresentation.presentedWord m)^m) * birthSwapInverseFrame m t.val

def residueComparisonFrame (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) : SU2 :=
  SourceExistingFamilyTransport.sourceWeyl * fullBirthConjugator m hm
    ⟨birthTargetParameter m hm lambda.val, birthTargetParameter_mem_full m hm lambda.property⟩

/-- Full algebraic model on the actual SOURCE group; old spectral-domain usage
is compared separately, without extending its hx input. -/
def fullSourceRepresentation (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    KnotExteriorPeripheralLoops.ComplementGroup
      (SourceExistingFamilyTransport.sourceRepresentative m) →* SU2 :=
  (fullTargetResidueRepresentation m hm lambda).comp
    (positiveComplementPi1EquivCPresentation m).toMonoidHom

/-- The two actual closed subtype domains have the same literal endpoints. -/
def oldResidue (m : ℕ) (x : ParameterInterval m) :
    KnotHolonomy.Handoff20261011.birthTargetResidueInterval m := ⟨x.val, x.property⟩

theorem oldResidue_val (m : ℕ) (x : ParameterInterval m) :
    (oldResidue m x).val = x.val := rfl

theorem sourceWeyl_birthRotation_commute (s : ℝ) :
    SourceExistingFamilyTransport.sourceWeyl * birthRotation s =
      birthRotation s * SourceExistingFamilyTransport.sourceWeyl := by
  apply Subtype.ext
  change sourceWeylMatrix * birthRotationMatrix s = birthRotationMatrix s * sourceWeylMatrix
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceWeylMatrix, birthRotationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem sourceWeyl_meridian_inverse (theta : ℝ) :
    SourceExistingFamilyTransport.sourceWeyl * SU2Characters.meridian theta *
      SourceExistingFamilyTransport.sourceWeyl⁻¹ = (SU2Characters.meridian theta)⁻¹ := by
  apply Subtype.ext
  change (SourceExistingFamilyTransport.sourceWeyl : Matrix2) *
    SU2Characters.meridianMatrix theta *
    ((SourceExistingFamilyTransport.sourceWeyl⁻¹ : SU2) : Matrix2) =
      star (SU2Characters.meridianMatrix theta)
  unfold SU2Characters.meridianMatrix
  rw [sourceWeyl_conjugate_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_eq_conjTranspose]

/-- Actual two-generator swap/inverse, on every original signed parameter. -/
theorem birthSwapInverseFrame_pair (m : ℕ) (u : ℝ) :
    birthSwapInverseFrame m u * birthMeridian m u * (birthSwapInverseFrame m u)⁻¹ =
        (birthPartner m u)⁻¹ ∧
      birthSwapInverseFrame m u * birthPartner m u * (birthSwapInverseFrame m u)⁻¹ =
        (birthMeridian m u)⁻¹ := by
  let R : SU2 := birthRotation (birthPhaseS m u)
  let A : SU2 := birthMeridian m u
  let H : SU2 := birthSignGauge
  let W : SU2 := SourceExistingFamilyTransport.sourceWeyl
  have hHA : H * A * H⁻¹ = A := birthSignGauge_meridian (birthPhaseAngle m u)
  have hHR : H * R * H⁻¹ = R⁻¹ := by
    simpa only [birthRotation_neg] using birthSignGauge_rotation (birthPhaseS m u)
  have hWR : W * R = R * W := sourceWeyl_birthRotation_commute _
  have hWA : W * A * W⁻¹ = A⁻¹ := sourceWeyl_meridian_inverse _
  have hHAi : H * A⁻¹ * H⁻¹ = A⁻¹ := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg (fun q : SU2 => q⁻¹) hHA
  have hHRi : H * R⁻¹ * H⁻¹ = R := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg (fun q : SU2 => q⁻¹) hHR
  have hWRc : W * R * W⁻¹ = R := by rw [hWR]; group
  have hWRic : W * R⁻¹ * W⁻¹ = R⁻¹ := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg (fun q : SU2 => q⁻¹) hWRc
  have hWB : W * (R * A * R⁻¹) * W⁻¹ = R * A⁻¹ * R⁻¹ := by
    calc
      _ = (W * R * W⁻¹) * (W * A * W⁻¹) * (W * R⁻¹ * W⁻¹) := by group
      _ = _ := by rw [hWRc, hWA, hWRic]
  change (R * H * W) * A * (R * H * W)⁻¹ = (R * A * R⁻¹)⁻¹ ∧
    (R * H * W) * (R * A * R⁻¹) * (R * H * W)⁻¹ = A⁻¹
  constructor
  · calc
      _ = R * (H * (W * A * W⁻¹) * H⁻¹) * R⁻¹ := by group
      _ = R * A⁻¹ * R⁻¹ := by rw [hWA, hHAi]
      _ = _ := by group
  · calc
      _ = R * (H * (W * (R * A * R⁻¹) * W⁻¹) * H⁻¹) * R⁻¹ := by group
      _ = R * ((H * R * H⁻¹) * (H * A⁻¹ * H⁻¹) * (H * R⁻¹ * H⁻¹)) * R⁻¹ := by
        rw [hWB]
        group
      _ = A⁻¹ := by rw [hHR, hHAi, hHRi]; group

/-- Unlike the meridian, J's second generator is not simply inverted. -/
theorem presentedMeridianFlip_secondGenerator (m : ℕ) :
    presentedMeridianFlip m (CPresentation.secondGenerator m) =
      (CPresentation.presentedWord m)^m * (CPresentation.meridian m)⁻¹ *
        ((CPresentation.presentedWord m)^m)⁻¹ := by
  rw [presentedMeridianFlip_apply]
  rfl

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalRepresentationComparison.LAST.txt" "SOURCE_ORIGINAL_COMPARISON_TWO_GENERATORS_DECLARED")
  Lean.logInfo "SOURCE_ORIGINAL_COMPARISON_TWO_GENERATORS_DECLARED"

/-- Genuine whole-homomorphism comparison, with actual Q=T*R*H*W. -/
theorem fullBirth_flip_conjugacy (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    (fullBirthRepresentation m hm t).comp (presentedMeridianFlip m).toMonoidHom =
      (MulAut.conj (fullBirthConjugator m hm t)).toMonoidHom.comp
        (fullBirthRepresentation m hm t) := by
  let rho := fullBirthRepresentation m hm t
  let A : SU2 := birthMeridian m t.val
  let B : SU2 := birthPartner m t.val
  let T : SU2 := rho ((CPresentation.presentedWord m)^m)
  let K : SU2 := birthSwapInverseFrame m t.val
  have ha : rho (CPresentation.meridian m) = A := by
    simpa only [CPresentation.meridian, birthGenerators_a] using fullBirthRepresentation_generator m hm t .a
  have hb : rho (CPresentation.secondGenerator m) = B := by
    simpa only [CPresentation.secondGenerator, birthGenerators_b] using fullBirthRepresentation_generator m hm t .b
  have hrel : A * T = T * B := by
    simpa only [map_mul, ha, hb] using congrArg rho (CPresentation.relation m)
  have hTB : T * B * T⁻¹ = A := by rw [← hrel]; group
  have hTBi : T * B⁻¹ * T⁻¹ = A⁻¹ := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg (fun q : SU2 => q⁻¹) hTB
  obtain ⟨hKA, hKB⟩ := birthSwapInverseFrame_pair m t.val
  apply PresentedGroup.ext
  intro gen
  cases gen with
  | a =>
    change rho (presentedMeridianFlip m (CPresentation.meridian m)) =
      (T * K) * rho (CPresentation.meridian m) * (T * K)⁻¹
    rw [presentedMeridianFlip_meridian, map_inv, ha]
    calc
      A⁻¹ = T * B⁻¹ * T⁻¹ := hTBi.symm
      _ = T * (K * A * K⁻¹) * T⁻¹ := by rw [hKA]
      _ = _ := by group
  | b =>
    change rho (presentedMeridianFlip m (CPresentation.secondGenerator m)) =
      (T * K) * rho (CPresentation.secondGenerator m) * (T * K)⁻¹
    rw [presentedMeridianFlip_secondGenerator, map_mul, map_mul, map_inv, map_inv, ha, hb]
    change T * A⁻¹ * T⁻¹ = (T * K) * B * (T * K)⁻¹
    calc
      _ = T * (K * B * K⁻¹) * T⁻¹ := by rw [hKB]
      _ = _ := by group

/-- Exact old-domain full-model comparison: no endpoint or rationality input is enlarged. -/
theorem old_full_model_eq_concrete (m : ℕ) (hm : 2 ≤ m)
    (x : ParameterInterval m) (hx : x ∈ spectralParameters m) :
    fullTargetResidueRepresentation m hm (oldResidue m x) =
      SU2Representation.concreteRepresentation m hm (RepresentationInput.angle m x)
        (RepresentationInput.angle_mem_strict_birth m hm x hx) := by
  let u : ℝ := birthTargetParameter m hm x.val
  have hfull : u ∈ fullBirthParameterOpen m hm := birthTargetParameter_mem_full m hm x.property
  have hpos : 0 < u := birthTargetParameter_pos m hm x.property hx.1
  obtain ⟨hu, hq, htheta, hs⟩ := fullBirthParameter_bounds m hm hfull
  obtain ⟨hzero, hhalf, hs0, hs1, _, _⟩ :=
    birthPositive_bounds_of_physical m hm hpos hu hq htheta hs
  have hphase : birthPhaseAngle m u = RepresentationInput.angle m x :=
    birthTargetParameter_phase m hm x.property
  have hy : SU2Representation.concreteY m hm (RepresentationInput.angle m x) =
      2 * Real.cos (u / (m : ℝ)) := by
    simp only [SU2Representation.concreteY, KnotHolonomy.concretePhaseModel_u,
      RepresentationInput.angle, u, birthTargetParameter]
  apply PresentedGroup.ext
  intro gen
  simp only [fullTargetResidueRepresentation, fullBirthRepresentation_generator,
    SU2Representation.concreteRepresentation, SU2Representation.representation_generator]
  cases gen with
  | a =>
    change birthMeridian m u = SU2Characters.meridian (RepresentationInput.angle m x)
    exact congrArg SU2Characters.meridian hphase
  | b =>
    apply Subtype.ext
    change (birthPartner m u : Matrix2) = SU2Characters.partnerMatrix
      (RepresentationInput.angle m x) (SU2Representation.concreteY m hm (RepresentationInput.angle m x))
    rw [birthPartner_eq_canonical_matrix m u (SU2Characters.sin_pos hzero hhalf).ne' hs0.le hs1.le,
      hphase, hy]

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalRepresentationComparison.LAST.txt" "SOURCE_ORIGINAL_COMPARISON_FULL_AND_OLD_PRESENTED_DECLARED")
  Lean.logInfo "SOURCE_ORIGINAL_COMPARISON_FULL_AND_OLD_PRESENTED_DECLARED"

/-- Literal equality on the original old SOURCE x,hx domain only. -/
theorem old_sourceRepresentation_eq_full (m : ℕ) (hm : 2 ≤ m)
    (x : ParameterInterval m) (hx : x ∈ spectralParameters m) :
    SourceExistingFamilyTransport.sourceRepresentation m hm x hx =
      fullSourceRepresentation m hm (oldResidue m x) := by
  change DoubleTwistComplementRepresentations.pullback m
      (SU2Representation.concreteRepresentation m hm (RepresentationInput.angle m x)
        (RepresentationInput.angle_mem_strict_birth m hm x hx)) =
    (fullTargetResidueRepresentation m hm (oldResidue m x)).comp
      (positiveComplementPi1EquivCPresentation m).toMonoidHom
  rw [old_full_model_eq_concrete m hm x hx]
  rfl

/-- Same actual full lambda and based map; the correction C=WQ is explicit. -/
theorem pulledRepresentation_full_conjugacy (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    SourceMarkedFamilyAlignment.pulledRepresentation m hm lambda =
      (MulAut.conj (residueComparisonFrame m hm lambda)).toMonoidHom.comp
        (fullSourceRepresentation m hm lambda) := by
  apply MonoidHom.ext
  intro gamma
  rw [SourceMarkedFamilyAlignment.pulledRepresentation_apply]
  change SourceExistingFamilyTransport.sourceWeyl *
    fullTargetResidueRepresentation m hm lambda
      (ActualTargetBirthInputs.targetPresentation m hm
        (SourceMarkedFamilyAlignment.fixedBasedGroupEquiv m hm gamma)) *
      SourceExistingFamilyTransport.sourceWeyl⁻¹ =
    residueComparisonFrame m hm lambda *
      fullTargetResidueRepresentation m hm lambda (positiveComplementPi1EquivCPresentation m gamma) *
        (residueComparisonFrame m hm lambda)⁻¹
  rw [SourceMarkedFamilyAlignment.targetPresentation_fixedBasedGroupEquiv]
  have hf := congrArg (fun r : CPresentation.Presented m →* SU2 =>
      r (positiveComplementPi1EquivCPresentation m gamma))
    (fullBirth_flip_conjugacy m hm
      ⟨birthTargetParameter m hm lambda.val, birthTargetParameter_mem_full m hm lambda.property⟩)
  change fullTargetResidueRepresentation m hm lambda
      (presentedMeridianFlip m (positiveComplementPi1EquivCPresentation m gamma)) =
    fullBirthConjugator m hm
      ⟨birthTargetParameter m hm lambda.val, birthTargetParameter_mem_full m hm lambda.property⟩ *
        fullTargetResidueRepresentation m hm lambda (positiveComplementPi1EquivCPresentation m gamma) *
      (fullBirthConjugator m hm
        ⟨birthTargetParameter m hm lambda.val, birthTargetParameter_mem_full m hm lambda.property⟩)⁻¹ at hf
  rw [hf]
  unfold residueComparisonFrame
  group

/-- The preceding full comparison consumes the original old representation only
where its original spectral-domain argument actually exists. -/
theorem pulledRepresentation_old_conjugacy (m : ℕ) (hm : 2 ≤ m)
    (x : ParameterInterval m) (hx : x ∈ spectralParameters m) :
    SourceMarkedFamilyAlignment.pulledRepresentation m hm (oldResidue m x) =
      (MulAut.conj (residueComparisonFrame m hm (oldResidue m x))).toMonoidHom.comp
        (SourceExistingFamilyTransport.sourceRepresentation m hm x hx) := by
  rw [pulledRepresentation_full_conjugacy, old_sourceRepresentation_eq_full]

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalRepresentationComparison.LAST.txt" "SOURCE_EOF")
  Lean.logInfo "SOURCE_EOF"
end KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison

/- Exactly the same module-local instances also govern appended full-type applications. -/
attribute [local instance] KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
