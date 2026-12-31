import KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment
import KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
import KnotHolonomy.ProofExecution20261021.SourceFlatTransportPullback
import Mathlib.Tactic

/-! UNREGISTERED/UNCHECKED canonical pointwise holonomy readback draft.
The ALL-continuous covariance parent is strict PENDING, not a proved import at
this drafting stage. No source gauge transform changes F/forms/U/V. Full/ref
joining transports remain separate and no q/C regularity is asserted. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261021.SourceNativePullbackNaturality

namespace KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceCanonicalHolonomyReadback.LAST.txt" "SOURCE_CANONICAL_READBACK_START")
  Lean.logInfo "SOURCE_CANONICAL_READBACK_START"

abbrev sourceRep : ℕ → Representative := SourceMarkedFamilyAlignment.sourceRepresentative
abbrev targetRep : ℕ → Representative := TargetConvention.targetRepresentative
abbrev fixedMap (m : ℕ) (hm : 2 ≤ m) :
    Complement (sourceRep m) ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement (targetRep m) :=
  SourceMarkedFamilyAlignment.fixedComplementDiffeomorph m hm
abbrev sourceBasepoint (m : ℕ) : Complement (sourceRep m) :=
  CanonicalCollarMeridian.canonicalBasepoint (sourceRep m)
abbrev targetBasepoint (m : ℕ) : Complement (targetRep m) := ActualTargetBirthInputs.targetBasepoint m

/-- Both joining legs are the literal existing movie/reflection paths. -/
def fixedJoiningPath (m : ℕ) (hm : 2 ≤ m) :
    Path (fixedMap m hm (sourceBasepoint m)) (targetBasepoint m) :=
  ((TargetActualMeridian.actualCanonicalMeridianJoiningPath m hm).map
    (TargetConvention.sourceEndpointTargetComplementDiffeomorph m).toHomeomorph.continuous).trans
      (TargetCanonicalMeridian.canonicalMeridianJoiningPath m)

/-- Entire based group comparison, in the original homotopy quotient. -/
theorem fixedBasedGroupEquiv_toPath (m : ℕ) (hm : 2 ≤ m)
    (gamma : KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m)) :
    FundamentalGroup.toPath (SourceMarkedFamilyAlignment.fixedBasedGroupEquiv m hm gamma) =
      ((Path.Homotopic.Quotient.mk (fixedJoiningPath m hm)).symm.trans
        ((FundamentalGroup.toPath gamma).map
          ⟨fixedMap m hm, (fixedMap m hm).toHomeomorph.continuous⟩)).trans
            (Path.Homotopic.Quotient.mk (fixedJoiningPath m hm)) := by
  let E := TargetActualMeridian.actualEndpointComplementDiffeomorph m hm
  let R := TargetConvention.sourceEndpointTargetComplementDiffeomorph m
  let de := TargetActualMeridian.actualCanonicalMeridianJoiningPath m hm
  let dr := TargetCanonicalMeridian.canonicalMeridianJoiningPath m
  induction gamma using Path.Homotopic.Quotient.ind with
  | mk gamma =>
    change Path.Homotopic.Quotient.mk
        (dr.symm.trans (((de.symm.trans ((gamma.map E.toHomeomorph.continuous).trans de)).map
          R.toHomeomorph.continuous).trans dr)) =
      Path.Homotopic.Quotient.mk
        ((((de.map R.toHomeomorph.continuous).trans dr).symm.trans
          (gamma.map (R.toHomeomorph.continuous.comp E.toHomeomorph.continuous))).trans
            ((de.map R.toHomeomorph.continuous).trans dr))
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.map_map]
    simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]

/-- Literal full endpoint flatness supplied by the existing selected native form. -/
theorem retainedFull_flat (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m)
    (p : Complement (targetRep m)) :
    complementCurvature (targetRep m) (HonestLift.retainedFull m hm lambda).form p = 0 :=
  targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) p

theorem retainedReference_flat (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m)
    (p : Complement (targetRep m)) :
    complementCurvature (targetRep m) (HonestLift.retainedReference m hm lambda).form p = 0 :=
  targetReferenceForm_flat m hm lambda.val p

def joiningTransport (m : ℕ) (hm : 2 ≤ m) (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0) : SU2 :=
  complementFlatTransport (targetRep m) A.form A.mem_su2 A.smooth hflat
    (Path.Homotopic.Quotient.mk (fixedJoiningPath m hm))

def canonicalReadbackFrame (m : ℕ) (hm : 2 ≤ m) (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0) : SU2 :=
  SourceExistingFamilyTransport.sourceWeyl * (joiningTransport m hm A hflat)⁻¹ *
    SourceExistingFamilyTransport.sourceWeyl⁻¹

def nativeTargetRepresentation (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0) :
    KnotExteriorPeripheralLoops.ComplementGroup (targetRep m) →* SU2 :=
  complementFlatHolonomy (targetRep m) A.form A.mem_su2 A.smooth hflat (targetBasepoint m)

/-- Source flatness is supplied by the actual pending naturality theorem. -/
def nativeSourceRepresentation (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0) :
    KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m) →* SU2 :=
  complementFlatHolonomy (sourceRep m)
    (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
    (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2
    (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).smooth
    (framedPullback_flat (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A hflat)
    (sourceBasepoint m)

def nativePulledRepresentation (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0) :
    KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m) →* SU2 :=
  (MulAut.conj SourceExistingFamilyTransport.sourceWeyl).toMonoidHom.comp
    ((nativeTargetRepresentation m hm A hflat).comp
      (SourceMarkedFamilyAlignment.fixedBasedGroupEquiv m hm).toMonoidHom)

def targetReferenceRepresentation (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    KnotExteriorPeripheralLoops.ComplementGroup (targetRep m) →* SU2 :=
  (birthAbelianRepresentation m (lambda.val * (2 * Real.pi))).comp
    (ActualTargetBirthInputs.targetPresentation m hm).toMonoidHom

def pulledReferenceRepresentation (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m) →* SU2 :=
  (MulAut.conj SourceExistingFamilyTransport.sourceWeyl).toMonoidHom.comp
    ((targetReferenceRepresentation m hm lambda).comp
      (SourceMarkedFamilyAlignment.fixedBasedGroupEquiv m hm).toMonoidHom)

theorem retainedFull_holonomy (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    nativeTargetRepresentation m hm (HonestLift.retainedFull m hm lambda)
      (retainedFull_flat m hm lambda) = ActualTargetBirthInputs.targetFullResidueRepresentation m hm lambda :=
  targetFullNativeForm_holonomy m hm (targetFullResidueParameter m hm lambda)

theorem retainedReference_holonomy (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    nativeTargetRepresentation m hm (HonestLift.retainedReference m hm lambda)
      (retainedReference_flat m hm lambda) = targetReferenceRepresentation m hm lambda :=
  targetReferenceForm_holonomy m hm lambda.val

theorem fixedFull_eq_framedPullback (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    SourceMarkedFamilyAlignment.fixedFull m hm lambda =
      framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl
        (HonestLift.retainedFull m hm lambda) := rfl

theorem fixedReference_eq_framedPullback (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    SourceMarkedFamilyAlignment.fixedReference m hm lambda =
      framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl
        (HonestLift.retainedReference m hm lambda) := rfl

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceCanonicalHolonomyReadback.LAST.txt" "SOURCE_CANONICAL_PATH_AND_ENDPOINT_SUPPLIERS_DECLARED")
  Lean.logInfo "SOURCE_CANONICAL_PATH_AND_ENDPOINT_SUPPLIERS_DECLARED"

/-- Chronological transport gives h*T(Fgamma)*h^-1, in that exact direction. -/
theorem nativeTarget_based_transport (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0)
    (gamma : KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m)) :
    nativeTargetRepresentation m hm A hflat (SourceMarkedFamilyAlignment.fixedBasedGroupEquiv m hm gamma) =
      joiningTransport m hm A hflat * complementFlatTransport (targetRep m) A.form A.mem_su2 A.smooth hflat
        ((FundamentalGroup.toPath gamma).map ⟨fixedMap m hm, (fixedMap m hm).toHomeomorph.continuous⟩) *
          (joiningTransport m hm A hflat)⁻¹ := by
  change complementFlatTransport (targetRep m) A.form A.mem_su2 A.smooth hflat
      (FundamentalGroup.toPath (SourceMarkedFamilyAlignment.fixedBasedGroupEquiv m hm gamma)) = _
  rw [fixedBasedGroupEquiv_toPath]
  simp only [complementFlatTransport, parallelFrameTransport_trans,
    parallelFrameTransport_symm, joiningTransport, mul_assoc]

/-- Genuine pending ALL-continuous covariance is consumed, without a holonomy
certificate or extra based-gauge assumption. -/
theorem nativeSource_canonical_readback (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (hflat : ∀ p, complementCurvature (targetRep m) A.form p = 0) :
    nativeSourceRepresentation m hm A hflat =
      (MulAut.conj (canonicalReadbackFrame m hm A hflat)).toMonoidHom.comp
        (nativePulledRepresentation m hm A hflat) := by
  apply MonoidHom.ext
  intro gamma
  have hs := SourceFlatTransportPullback.complementFlatHolonomy_covariance
    (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A hflat (sourceBasepoint m) gamma
  change nativeSourceRepresentation m hm A hflat gamma =
    SourceExistingFamilyTransport.sourceWeyl *
      complementFlatTransport (targetRep m) A.form A.mem_su2 A.smooth hflat
        ((FundamentalGroup.toPath gamma).map ⟨fixedMap m hm, (fixedMap m hm).toHomeomorph.continuous⟩) *
      SourceExistingFamilyTransport.sourceWeyl⁻¹ at hs
  change nativeSourceRepresentation m hm A hflat gamma =
    canonicalReadbackFrame m hm A hflat *
      (SourceExistingFamilyTransport.sourceWeyl *
        nativeTargetRepresentation m hm A hflat (SourceMarkedFamilyAlignment.fixedBasedGroupEquiv m hm gamma) *
        SourceExistingFamilyTransport.sourceWeyl⁻¹) * (canonicalReadbackFrame m hm A hflat)⁻¹
  rw [hs, nativeTarget_based_transport m hm A hflat gamma]
  unfold canonicalReadbackFrame
  group

theorem full_canonical_readback (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    nativeSourceRepresentation m hm (HonestLift.retainedFull m hm lambda) (retainedFull_flat m hm lambda) =
      (MulAut.conj (canonicalReadbackFrame m hm (HonestLift.retainedFull m hm lambda)
        (retainedFull_flat m hm lambda))).toMonoidHom.comp
          (SourceMarkedFamilyAlignment.pulledRepresentation m hm lambda) := by
  have hp : nativePulledRepresentation m hm (HonestLift.retainedFull m hm lambda)
      (retainedFull_flat m hm lambda) = SourceMarkedFamilyAlignment.pulledRepresentation m hm lambda := by
    unfold nativePulledRepresentation
    rw [retainedFull_holonomy]
    rfl
  rw [nativeSource_canonical_readback, hp]

theorem reference_canonical_readback (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    nativeSourceRepresentation m hm (HonestLift.retainedReference m hm lambda) (retainedReference_flat m hm lambda) =
      (MulAut.conj (canonicalReadbackFrame m hm (HonestLift.retainedReference m hm lambda)
        (retainedReference_flat m hm lambda))).toMonoidHom.comp
          (pulledReferenceRepresentation m hm lambda) := by
  have hp : nativePulledRepresentation m hm (HonestLift.retainedReference m hm lambda)
      (retainedReference_flat m hm lambda) = pulledReferenceRepresentation m hm lambda := by
    unfold nativePulledRepresentation
    rw [retainedReference_holonomy]
    rfl
  rw [nativeSource_canonical_readback, hp]

theorem full_canonical_original_model (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    nativeSourceRepresentation m hm (HonestLift.retainedFull m hm lambda) (retainedFull_flat m hm lambda) =
      (MulAut.conj (canonicalReadbackFrame m hm (HonestLift.retainedFull m hm lambda)
        (retainedFull_flat m hm lambda) *
          SourceOriginalRepresentationComparison.residueComparisonFrame m hm lambda)).toMonoidHom.comp
            (SourceOriginalRepresentationComparison.fullSourceRepresentation m hm lambda) := by
  rw [full_canonical_readback, SourceOriginalRepresentationComparison.pulledRepresentation_full_conjugacy]
  apply MonoidHom.ext
  intro gamma
  let q : SU2 := canonicalReadbackFrame m hm (HonestLift.retainedFull m hm lambda)
    (retainedFull_flat m hm lambda)
  let C : SU2 := SourceOriginalRepresentationComparison.residueComparisonFrame m hm lambda
  let v : SU2 := SourceOriginalRepresentationComparison.fullSourceRepresentation m hm lambda gamma
  change q * (C * v * C⁻¹) * q⁻¹ = (q * C) * v * (q * C)⁻¹
  group

theorem full_frame_readback (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m)
    (gamma : KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m)) :
    (canonicalReadbackFrame m hm (HonestLift.retainedFull m hm lambda) (retainedFull_flat m hm lambda))⁻¹ *
      nativeSourceRepresentation m hm (HonestLift.retainedFull m hm lambda) (retainedFull_flat m hm lambda) gamma *
        canonicalReadbackFrame m hm (HonestLift.retainedFull m hm lambda) (retainedFull_flat m hm lambda) =
      SourceMarkedFamilyAlignment.pulledRepresentation m hm lambda gamma := by
  have h := congrArg (fun rho : KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m) →* SU2 => rho gamma)
    (full_canonical_readback m hm lambda)
  change nativeSourceRepresentation m hm _ _ gamma =
    canonicalReadbackFrame m hm _ _ * SourceMarkedFamilyAlignment.pulledRepresentation m hm lambda gamma *
      (canonicalReadbackFrame m hm _ _)⁻¹ at h
  rw [h]
  group

theorem full_original_frame_readback (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m)
    (gamma : KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m)) :
    (canonicalReadbackFrame m hm (HonestLift.retainedFull m hm lambda) (retainedFull_flat m hm lambda) *
      SourceOriginalRepresentationComparison.residueComparisonFrame m hm lambda)⁻¹ *
      nativeSourceRepresentation m hm (HonestLift.retainedFull m hm lambda) (retainedFull_flat m hm lambda) gamma *
      (canonicalReadbackFrame m hm (HonestLift.retainedFull m hm lambda) (retainedFull_flat m hm lambda) *
        SourceOriginalRepresentationComparison.residueComparisonFrame m hm lambda) =
      SourceOriginalRepresentationComparison.fullSourceRepresentation m hm lambda gamma := by
  have h := congrArg (fun rho : KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m) →* SU2 => rho gamma)
    (full_canonical_original_model m hm lambda)
  change nativeSourceRepresentation m hm _ _ gamma =
    (canonicalReadbackFrame m hm _ _ * SourceOriginalRepresentationComparison.residueComparisonFrame m hm lambda) *
      SourceOriginalRepresentationComparison.fullSourceRepresentation m hm lambda gamma *
    (canonicalReadbackFrame m hm _ _ * SourceOriginalRepresentationComparison.residueComparisonFrame m hm lambda)⁻¹ at h
  rw [h]
  group

/-- The original actual SOURCE pullback constructor, at the exact reference
phase. No new physical reference form or native gauge is chosen. -/
def sourceReferenceModel (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    KnotExteriorPeripheralLoops.ComplementGroup (sourceRep m) →* SU2 :=
  DoubleTwistComplementRepresentations.pullback m
    (birthAbelianRepresentation m (lambda.val * (2 * Real.pi)))

/-- Exact all-word abelian reversal. Both literal generators are checked,
including the full SU2 center and every real phase. -/
private theorem abelianFlip_conjugacy (m : ℕ) (theta : ℝ) :
    (MulAut.conj SourceExistingFamilyTransport.sourceWeyl).toMonoidHom.comp
      ((birthAbelianRepresentation m theta).comp (presentedMeridianFlip m).toMonoidHom) =
        birthAbelianRepresentation m theta := by
  let rho := birthAbelianRepresentation m theta
  let M : SU2 := SU2Characters.meridian theta
  let W : SU2 := SourceExistingFamilyTransport.sourceWeyl
  have ha : rho (CPresentation.meridian m) = M := by
    simpa only [CPresentation.meridian] using birthAbelianRepresentation_generator m theta .a
  have hb : rho (CPresentation.secondGenerator m) = M := by
    simpa only [CPresentation.secondGenerator] using birthAbelianRepresentation_generator m theta .b
  have hword : rho (CPresentation.presentedWord m) = 1 := by
    change FreeGroup.lift (fun _ : CPresentation.Generator => SU2Characters.meridian theta)
      (CPresentation.word m) = 1
    simp [CPresentation.word]
  have hT : rho ((CPresentation.presentedWord m)^m) = 1 := by rw [map_pow, hword, one_pow]
  have hWi : W * M⁻¹ * W⁻¹ = M := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using
      congrArg (fun q : SU2 => q⁻¹) (SourceOriginalRepresentationComparison.sourceWeyl_meridian_inverse theta)
  apply PresentedGroup.ext
  intro gen
  cases gen with
  | a =>
    change W * rho (presentedMeridianFlip m (CPresentation.meridian m)) * W⁻¹ =
      rho (CPresentation.meridian m)
    rw [presentedMeridianFlip_meridian, map_inv, ha]
    exact hWi
  | b =>
    change W * rho (presentedMeridianFlip m (CPresentation.secondGenerator m)) * W⁻¹ =
      rho (CPresentation.secondGenerator m)
    rw [SourceOriginalRepresentationComparison.presentedMeridianFlip_secondGenerator,
      map_mul, map_mul, map_inv, map_inv, hT, ha, hb]
    simpa only [one_mul, mul_one, inv_one] using hWi

/-- Literal full-homomorphism equality with the original abelian SOURCE model,
using its actual Psource and the same real residue phase. -/
theorem pulledReference_original (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    pulledReferenceRepresentation m hm lambda = sourceReferenceModel m hm lambda := by
  apply MonoidHom.ext
  intro gamma
  change SourceExistingFamilyTransport.sourceWeyl *
      birthAbelianRepresentation m (lambda.val * (2 * Real.pi))
        (ActualTargetBirthInputs.targetPresentation m hm
          (SourceMarkedFamilyAlignment.fixedBasedGroupEquiv m hm gamma)) *
      SourceExistingFamilyTransport.sourceWeyl⁻¹ =
    birthAbelianRepresentation m (lambda.val * (2 * Real.pi))
      (DoubleTwistPresentationComparison.positiveComplementPi1EquivCPresentation m gamma)
  rw [SourceMarkedFamilyAlignment.targetPresentation_fixedBasedGroupEquiv]
  exact congrArg (fun rho : CPresentation.Presented m →* SU2 =>
      rho (DoubleTwistPresentationComparison.positiveComplementPi1EquivCPresentation m gamma))
    (abelianFlip_conjugacy m (lambda.val * (2 * Real.pi)))

/-- Physical identity-frame native Reference keeps its own actual qRef; the
full-model qFull/C are not substituted into this statement. -/
theorem nativeReference_original (m : ℕ) (hm : 2 ≤ m)
    (lambda : KnotHolonomy.Handoff20261011.birthTargetResidueInterval m) :
    nativeSourceRepresentation m hm (HonestLift.retainedReference m hm lambda)
      (retainedReference_flat m hm lambda) =
      (MulAut.conj (canonicalReadbackFrame m hm (HonestLift.retainedReference m hm lambda)
        (retainedReference_flat m hm lambda))).toMonoidHom.comp (sourceReferenceModel m hm lambda) := by
  rw [reference_canonical_readback, pulledReference_original]
run_cmd do
  liftM (IO.FS.writeFile "temp/SourceCanonicalHolonomyReadback.LAST.txt" "SOURCE_CANONICAL_GENERIC_FULL_REFERENCE_ORIGINAL_DECLARED")
  Lean.logInfo "SOURCE_CANONICAL_GENERIC_FULL_REFERENCE_ORIGINAL_DECLARED"
run_cmd do
  liftM (IO.FS.writeFile "temp/SourceCanonicalHolonomyReadback.LAST.txt" "SOURCE_EOF")
  Lean.logInfo "SOURCE_EOF"
end KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback

/- Keep the same actual matrix instances for appended whole-type applications. -/
attribute [local instance] KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
