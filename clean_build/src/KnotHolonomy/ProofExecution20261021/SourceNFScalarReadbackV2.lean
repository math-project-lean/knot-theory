import KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle
import KnotHolonomy.ProofExecution20261021.SourceClockBetaPrimitive
import KnotHolonomy.ProofExecution20261021.SourceMarkedFamilyAlignment
import KnotHolonomy.ProofExecution20261021.SourceNativePullbackNaturality
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarNativeDomain
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCollarResidual
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/- Finite scalar readback draft only; Native and typed interfaces unverified.
No G/B, cutoff, admissible singular gauge, background Regular, metric/core/domain or Raw claim.
The original phaseMaurer is defined on Circle and its native tangent, with m/hm
and the fixed F normal jet as its only geometric dependencies. Its occurrence
here is not an identification with any original full-axis Regular background.
-/
open Set Function Filter Topology Manifold MeasureTheory Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family
open KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood KnotComplement
open KnotHolonomy.Handoff20261011 ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Dots.Development SphereIntegration ManifoldConnections ReferenceConnection
open FlatCorrespondence SingularAnalysis.FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261021 SourceMarkedFamilyAlignment
open SourceNativeTubeTransition SourceNativeNormalAngle SourceNativeClockLog SourceClockBetaPrimitive
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.SourceNFScalarReadbackV2
noncomputable section

run_cmd do
  IO.FS.createDirAll "temp"
  IO.FS.writeFile "temp/SourceNFScalarReadback.LAST.txt" "NF:01:ACTUAL_RADIUS"
  Lean.logInfo "SOURCE_NF_SCALAR:NF:01:ACTUAL_RADIUS"


def targetRadius (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  min (targetFullNativeRadius m hm) (collarExtensionInnerRadius (targetRepresentative m))

private theorem targetRadius_pos (m : ℕ) (hm : 2 ≤ m) : 0 < targetRadius m hm :=
  lt_min (targetFullNativeRadius_pos m hm) (collarExtensionInnerRadius_pos _)

private theorem goodRegion_open (m : ℕ) (hm : 2 ≤ m) :
    IsOpen (transitionRegion m hm ∩ (transition m hm) ⁻¹' radialDomain (targetRadius m hm)) :=
  (transition_contMDiffOn m hm).continuousOn.isOpen_inter_preimage
    (transitionRegion_isOpen m hm) (radialDomain_isOpen _)

theorem exists_sourceNFRadius :
∀ (m : ℕ) (hm : 2 ≤ m), ∃ r : ℝ,
  0 < r ∧ r ≤ tubeRadius (sourceRepresentative m) ∧ r ≤ angleRadius m hm ∧
  r ≤ clockRadius m hm ∧ ∀ p : Source, ‖p.2‖ ≤ r →
    p ∈ transitionRegion m hm ∧ ‖(transition m hm p).2‖ < targetRadius m hm := by
  intro m hm
  let V := transitionRegion m hm ∩ (transition m hm) ⁻¹' radialDomain (targetRadius m hm)
  have haxis : KnotTubularNeighborhood.zeroSection ⊆ V := by
    rintro _ ⟨s, rfl⟩
    refine ⟨zeroSection_subset_transitionRegion m hm ⟨s,rfl⟩, ?_⟩
    change ‖(transition m hm (s,0)).2‖ < targetRadius m hm
    simpa only [transition_axis, norm_zero] using targetRadius_pos m hm
  obtain ⟨δ,hδ,hsub⟩ := zeroSection_isCompact.exists_thickening_subset_open (goodRegion_open m hm) haxis
  let r := min (δ/2) (min (tubeRadius (sourceRepresentative m)) (min (angleRadius m hm) (clockRadius m hm)))
  have hr : 0 < r := lt_min (half_pos hδ)
    (lt_min (tubeRadius_pos _) (lt_min (angleRadius_pos m hm) (clockRadius_pos m hm)))
  refine ⟨r,hr,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
  intro p hp
  exact hsub (mem_zeroSection_thickening p δ
    (lt_of_le_of_lt (hp.trans (min_le_left _ _)) (half_lt_self hδ)))

def sourceNFRadius (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  (exists_sourceNFRadius m hm).choose

theorem sourceNFRadius_spec :
∀ (m : ℕ) (hm : 2 ≤ m),
  0 < sourceNFRadius m hm ∧ sourceNFRadius m hm ≤ tubeRadius (sourceRepresentative m) ∧
  sourceNFRadius m hm ≤ angleRadius m hm ∧ sourceNFRadius m hm ≤ clockRadius m hm ∧
  ∀ p : Source, ‖p.2‖ ≤ sourceNFRadius m hm →
    p ∈ transitionRegion m hm ∧ ‖(transition m hm p).2‖ < targetRadius m hm := by
  intro m hm
  exact (exists_sourceNFRadius m hm).choose_spec

def smallSourceOpen (m : ℕ) (hm : 2 ≤ m) : TopologicalSpace.Opens Source :=
  nativeTubeSourceOpen (sourceRepresentative m) ⊓
    ⟨radialDomain (sourceNFRadius m hm), radialDomain_isOpen _⟩

def sourceInclusion (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) : nativeTubeSourceOpen (sourceRepresentative m) :=
  ⟨x.val,x.property.1⟩

private theorem sourceInclusion_smooth (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff sourceModel sourceModel ∞ (sourceInclusion m hm) := by
  apply (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen (sourceRepresentative m)) _).mp
  exact contMDiff_subtype_val

private theorem small_good (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) :
    (x : Source) ∈ transitionRegion m hm ∧ ‖(transition m hm (x : Source)).2‖ < targetRadius m hm :=
  (sourceNFRadius_spec m hm).2.2.2.2 x.val (le_of_lt x.property.2)

private theorem small_angle (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) :
    (x : Source) ∈ (angleSourceOpen m hm : Set Source) := by
  exact ⟨norm_pos_iff.mpr x.property.1.2,
    lt_of_lt_of_le x.property.2 (sourceNFRadius_spec m hm).2.2.1⟩

private theorem target_normal_ne (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) :
    (transition m hm (x : Source)).2 ≠ 0 := by
  exact actualNormal_ne_zero m hm x.val (small_angle m hm x)

private theorem target_normal_lt_inner (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) :
    ‖(transition m hm (x : Source)).2‖ < innerRadius (targetRepresentative m) :=
  lt_of_lt_of_le (small_good m hm x).2
    ((min_le_left _ _).trans (targetFullNativeRadius_le_inner m hm))

def targetNativeLift (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) : nativeTubeSourceOpen (targetRepresentative m) :=
  ⟨transition m hm x.val, ⟨
    (target_normal_lt_inner m hm x).trans ((innerRadius_lt_outerRadius _).trans (outerRadius_lt_tubeRadius _)),
    target_normal_ne m hm x⟩⟩

def targetCollarLift (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) : collarSourceOpen (innerRadius (targetRepresentative m)) :=
  ⟨transition m hm x.val, ⟨target_normal_ne m hm x, target_normal_lt_inner m hm x⟩⟩

def smallDerivativeEquiv (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) : TangentSpace sourceModel x ≃L[ℝ] TangentSpace sourceModel (x : Source) :=
  (LinearMap.linearEquivOfInjective
    (mfderiv sourceModel sourceModel (fun y : smallSourceOpen m hm => (y : Source)) x).toLinearMap
    ((TauCeti.SmoothEmbedding.ofOpens (I := sourceModel) (n := ∞) (smallSourceOpen m hm)).isImmersion.mfderiv_injective
      (by simp) x) rfl).toContinuousLinearEquiv

def smallPoint (m : ℕ) (hm : 2 ≤ m) (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm) : smallSourceOpen m hm :=
  ⟨x.val,⟨x.property,hx⟩⟩

def smallTangent (m : ℕ) (hm : 2 ≤ m) (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm) (u : TangentSpace sourceModel x) : TangentSpace sourceModel (smallPoint m hm x hx) :=
  (smallDerivativeEquiv m hm (smallPoint m hm x hx)).symm
    (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u)

def targetMap (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) : Complement (targetRepresentative m) :=
  fixedComplementDiffeomorph m hm (nativeTubeParam (sourceRepresentative m) (sourceInclusion m hm x))

def targetReferenceSmooth (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) : ChernSimonsFunctional.SmoothForm (targetRepresentative m) :=
  { form := targetReferenceForm m hm omega
    mem_su2 := targetReferenceForm_mem_su2 m hm omega
    smooth := targetReferenceForm_contMDiff m hm omega }

def targetFullNativeSmooth (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) : ChernSimonsFunctional.SmoothForm (targetRepresentative m) :=
  { form := targetFullNativeForm m hm t
    mem_su2 := targetFullNativeForm_mem_su2 m hm t
    smooth := targetFullNativeForm_contMDiff m hm t }

def sourceReferenceAF (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) : ChernSimonsFunctional.SmoothForm (sourceRepresentative m) :=
  SourceNativePullbackNaturality.framedPullback (fixedComplementDiffeomorph m hm) SourceExistingFamilyTransport.sourceWeyl (targetReferenceSmooth m hm omega)

def sourceFullNativeAF (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) : ChernSimonsFunctional.SmoothForm (sourceRepresentative m) :=
  SourceNativePullbackNaturality.framedPullback (fixedComplementDiffeomorph m hm) SourceExistingFamilyTransport.sourceWeyl (targetFullNativeSmooth m hm t)

def sourceResidueAF (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) : ChernSimonsFunctional.SmoothForm (sourceRepresentative m) :=
  fixedFull m hm lambda

def correctionNative (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (x : nativeTubeSourceOpen (sourceRepresentative m)) : ℝ :=
  omega * nativeNormalAngle m hm x - betaClockPrimitive m hm beta (x : Source)

def residualScalar (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (x : nativeTubeSourceOpen (sourceRepresentative m)) (u : TangentSpace sourceModel x) : ℝ :=
  let xi := nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u;
  -omega * sourceAngularForm (x : Source) xi + omega * phaseMaurer m hm x.val.1 xi.1 -
    beta (TwoBoxSourceClock.sourceDiffeomorph m x.val.1)
      (mfderiv sourceModel (𝓡 1) (fun p : Source => TwoBoxSourceClock.sourceDiffeomorph m p.1) (x : Source) xi)

def transitionScalar (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (x : smallSourceOpen m hm) (w : TangentSpace sourceModel x) : ℝ :=
  let xi := smallDerivativeEquiv m hm x w;
  -omega * sourceAngularForm (transition m hm (x : Source))
      (mfderiv sourceModel sourceModel (transition m hm) (x : Source) xi) +
    beta (clockSigma m hm (x : Source)) (mfderiv sourceModel (𝓡 1) (clockSigma m hm) (x : Source) xi)

def familyBeta (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ) : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
  targetReferenceBeta m hm lambda.val + (1-chi tau) •
    (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda) - targetReferenceBeta m hm lambda.val)

run_cmd do
  IO.FS.writeFile "temp/SourceNFScalarReadback.LAST.txt" "NF:02:ACTUAL_LIFTS"
  Lean.logInfo "SOURCE_NF_SCALAR:NF:02:ACTUAL_LIFTS"

private theorem smallDerivativeEquiv_apply (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm)
    (w : TangentSpace sourceModel x) :
    smallDerivativeEquiv m hm x w =
      mfderiv sourceModel sourceModel (fun y : smallSourceOpen m hm => (y : Source)) x w := rfl

private theorem targetNativeLift_smooth (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff sourceModel sourceModel ∞ (targetNativeLift m hm) := by
  apply (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen (targetRepresentative m)) _).mp
  intro x
  exact ((transition_contMDiffOn m hm).contMDiffAt
    ((transitionRegion_isOpen m hm).mem_nhds (small_good m hm x).1)).comp x
      (contMDiff_subtype_val (n := ∞)).contMDiffAt

private theorem targetCollarLift_smooth (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff sourceModel sourceModel ∞ (targetCollarLift m hm) := by
  apply (ContMDiff.subtypeVal_comp_iff (collarSourceOpen (innerRadius (targetRepresentative m))) _).mp
  intro x
  exact ((transition_contMDiffOn m hm).contMDiffAt
    ((transitionRegion_isOpen m hm).mem_nhds (small_good m hm x).1)).comp x
      (contMDiff_subtype_val (n := ∞)).contMDiffAt

private theorem targetMap_smooth (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff sourceModel (𝓡 3) ∞ (targetMap m hm) :=
  (fixedComplementDiffeomorph m hm).contMDiff.comp
    ((nativeTubeParam_contMDiff (sourceRepresentative m)).comp (sourceInclusion_smooth m hm))

private theorem sourceDerivative_commute (m : ℕ) (hm : 2 ≤ m)
    (x : smallSourceOpen m hm) (w : TangentSpace sourceModel x) :
    nativeTubeSourceDerivativeEquiv (sourceRepresentative m) (sourceInclusion m hm x)
      (mfderiv sourceModel sourceModel (sourceInclusion m hm) x w) =
        smallDerivativeEquiv m hm x w := by
  rw [nativeTubeSourceDerivativeEquiv_apply, smallDerivativeEquiv_apply]
  have h := mfderiv_comp_apply x
    ((contMDiff_subtype_val (n := ∞) :
      ContMDiff sourceModel sourceModel ∞ (fun y : nativeTubeSourceOpen (sourceRepresentative m) => (y : Source))).mdifferentiableAt (by simp))
    ((sourceInclusion_smooth m hm).mdifferentiableAt (by simp)) w
  simpa only [Function.comp_def, sourceInclusion] using h.symm

theorem all_native_tangent_lift :
∀ (m : ℕ) (hm : 2 ≤ m) (x : nativeTubeSourceOpen (sourceRepresentative m))
    (hx : ‖x.val.2‖ < sourceNFRadius m hm) (u : TangentSpace sourceModel x),
  mfderiv sourceModel sourceModel (sourceInclusion m hm) (smallPoint m hm x hx)
    (smallTangent m hm x hx u) = u := by
  intro m hm x hx u
  apply (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x).injective
  have h := sourceDerivative_commute m hm (smallPoint m hm x hx) (smallTangent m hm x hx u)
  simpa only [sourceInclusion, smallPoint, smallTangent, ContinuousLinearEquiv.apply_symm_apply] using h

theorem nativeTubeParam_commute :
∀ (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm),
  targetMap m hm x = nativeTubeParam (targetRepresentative m) (targetNativeLift m hm x) := by
  intro m hm x
  apply Subtype.ext
  change (fixedComplementDiffeomorph m hm
      (nativeTubeParam (sourceRepresentative m) (sourceInclusion m hm x)) : S3) =
    tubeMap (targetRepresentative m) (transition m hm (x : Source))
  rw [← actualAmbient_sameF]
  exact ((tubularHomeomorph (targetRepresentative m)).right_inv (small_good m hm x).1).symm

theorem collarTubeMap_commute :
∀ (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm),
  targetMap m hm x = collarTubeMap (targetRepresentative m) (targetCollarLift m hm x) := by
  intro m hm x
  rw [nativeTubeParam_commute]
  rfl

theorem nativeDerivative_commute :
∀ (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) (w : TangentSpace sourceModel x),
  nativeTubeSourceDerivativeEquiv (targetRepresentative m) (targetNativeLift m hm x)
    (mfderiv sourceModel sourceModel (targetNativeLift m hm) x w) =
  mfderiv sourceModel sourceModel (transition m hm) (x : Source) (smallDerivativeEquiv m hm x w) := by
  intro m hm x w
  rw [nativeTubeSourceDerivativeEquiv_apply, smallDerivativeEquiv_apply]
  have hleft := mfderiv_comp_apply x
    ((contMDiff_subtype_val (n := ∞) :
      ContMDiff sourceModel sourceModel ∞ (fun y : nativeTubeSourceOpen (targetRepresentative m) => (y : Source))).mdifferentiableAt (by simp))
    ((targetNativeLift_smooth m hm).mdifferentiableAt (by simp)) w
  have hright := mfderiv_comp_apply x
    (((transition_contMDiffOn m hm).contMDiffAt
      ((transitionRegion_isOpen m hm).mem_nhds (small_good m hm x).1)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) :
      ContMDiff sourceModel sourceModel ∞ (fun y : smallSourceOpen m hm => (y : Source))).mdifferentiableAt (by simp)) w
  exact hleft.symm.trans hright

private theorem collarDerivative_commute (m : ℕ) (hm : 2 ≤ m)
    (x : smallSourceOpen m hm) (w : TangentSpace sourceModel x) :
    mfderiv sourceModel sourceModel
      (fun y : collarSourceOpen (innerRadius (targetRepresentative m)) => (y : Source))
      (targetCollarLift m hm x) (mfderiv sourceModel sourceModel (targetCollarLift m hm) x w) =
    mfderiv sourceModel sourceModel (transition m hm) (x : Source) (smallDerivativeEquiv m hm x w) := by
  rw [smallDerivativeEquiv_apply]
  have hleft := mfderiv_comp_apply x
    ((contMDiff_subtype_val (n := ∞) :
      ContMDiff sourceModel sourceModel ∞ (fun y : collarSourceOpen (innerRadius (targetRepresentative m)) => (y : Source))).mdifferentiableAt (by simp))
    ((targetCollarLift_smooth m hm).mdifferentiableAt (by simp)) w
  have hright := mfderiv_comp_apply x
    (((transition_contMDiffOn m hm).contMDiffAt
      ((transitionRegion_isOpen m hm).mem_nhds (small_good m hm x).1)).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) :
      ContMDiff sourceModel sourceModel ∞ (fun y : smallSourceOpen m hm => (y : Source))).mdifferentiableAt (by simp)) w
  exact hleft.symm.trans hright

private theorem sigmaDerivative (m : ℕ) (hm : 2 ≤ m)
    (x : smallSourceOpen m hm) (w : TangentSpace sourceModel x) :
    (mfderiv sourceModel sourceModel (transition m hm) (x : Source)
      (smallDerivativeEquiv m hm x w)).1 =
    mfderiv sourceModel (𝓡 1) (clockSigma m hm) (x : Source) (smallDerivativeEquiv m hm x w) := by
  have h := mfderiv_comp_apply (x : Source) mdifferentiableAt_fst
    (((transition_contMDiffOn m hm).contMDiffAt
      ((transitionRegion_isOpen m hm).mem_nhds (small_good m hm x).1)).mdifferentiableAt (by simp))
    (smallDerivativeEquiv m hm x w)
  rw [mfderiv_fst] at h
  change mfderiv sourceModel (𝓡 1) (clockSigma m hm) (x : Source)
      (smallDerivativeEquiv m hm x w) =
    (mfderiv sourceModel sourceModel (transition m hm) (x : Source)
      (smallDerivativeEquiv m hm x w)).1 at h
  exact h.symm

private theorem collarClockDerivative (m : ℕ) (hm : 2 ≤ m)
    (x : smallSourceOpen m hm) (w : TangentSpace sourceModel x) :
    mfderiv sourceModel (𝓡 1) (collarClock (innerRadius (targetRepresentative m)))
      (targetCollarLift m hm x) (mfderiv sourceModel sourceModel (targetCollarLift m hm) x w) =
    mfderiv sourceModel (𝓡 1) (clockSigma m hm) (x : Source) (smallDerivativeEquiv m hm x w) := by
  rw [← sigmaDerivative m hm x w, ← collarDerivative_commute m hm x w]
  have h := mfderiv_comp_apply (targetCollarLift m hm x) mdifferentiableAt_fst
    ((contMDiff_subtype_val (n := ∞) :
      ContMDiff sourceModel sourceModel ∞
        (fun y : collarSourceOpen (innerRadius (targetRepresentative m)) => (y : Source))).mdifferentiableAt (by simp))
    (mfderiv sourceModel sourceModel (targetCollarLift m hm) x w)
  rw [mfderiv_fst] at h
  change mfderiv sourceModel (𝓡 1) (collarClock (innerRadius (targetRepresentative m)))
      (targetCollarLift m hm x) (mfderiv sourceModel sourceModel (targetCollarLift m hm) x w) =
    (mfderiv sourceModel sourceModel
      (fun y : collarSourceOpen (innerRadius (targetRepresentative m)) => (y : Source))
      (targetCollarLift m hm x) (mfderiv sourceModel sourceModel (targetCollarLift m hm) x w)).1 at h
  exact h

run_cmd do
  IO.FS.writeFile "temp/SourceNFScalarReadback.LAST.txt" "NF:03:ALL_TANGENT_COMMUTE"
  Lean.logInfo "SOURCE_NF_SCALAR:NF:03:ALL_TANGENT_COMMUTE"

theorem reference_target_scalar :
∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (x : smallSourceOpen m hm) (w : TangentSpace sourceModel x),
  manifoldPullback sourceModel (𝓡 3) (targetReferenceForm m hm omega) (targetMap m hm) x w =
    transitionScalar m hm omega (targetReferenceBeta m hm omega) x w • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  intro m hm omega x w
  have hfun : targetMap m hm = collarTubeMap (targetRepresentative m) ∘ targetCollarLift m hm :=
    funext (collarTubeMap_commute m hm)
  have hcomp : manifoldPullback sourceModel (𝓡 3) (targetReferenceForm m hm omega) (targetMap m hm) x w =
      manifoldPullback sourceModel (𝓡 3) (targetReferenceForm m hm omega)
        (collarTubeMap (targetRepresentative m)) (targetCollarLift m hm x)
        (mfderiv sourceModel sourceModel (targetCollarLift m hm) x w) := by
    rw [hfun, manifoldPullback_apply, manifoldPullback_apply]
    rw [mfderiv_comp_apply x ((collarTubeMap_contMDiff _).mdifferentiableAt (by simp))
      ((targetCollarLift_smooth m hm).mdifferentiableAt (by simp)) w]
    rfl
  have hc := targetReferenceForm_smaller_collar m hm omega (targetCollarLift m hm x)
    (lt_of_lt_of_le (small_good m hm x).2 (min_le_right _ _))
    (mfderiv sourceModel sourceModel (targetCollarLift m hm) x w)
  simp only [manifoldPullback_apply] at hc
  rw [sourceReferenceForm_near (targetRepresentative m) omega ((targetCollarLift m hm x) : Source)
    (le_of_lt (target_normal_lt_inner m hm x))] at hc
  simp only [ContinuousLinearMap.smulRight_apply] at hc
  rw [collarDerivative_commute m hm x w, collarClockDerivative m hm x w] at hc
  rw [hcomp]
  simpa only [manifoldPullback_apply, transitionScalar, targetCollarLift, collarClock, clockSigma,
    smul_smul, add_smul, mul_comm] using hc

theorem full_target_scalar :
∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm)
    (x : smallSourceOpen m hm) (w : TangentSpace sourceModel x),
  manifoldPullback sourceModel (𝓡 3) (targetFullNativeForm m hm t) (targetMap m hm) x w =
    transitionScalar m hm (birthPhaseAngle m t.val / (2*Real.pi)) (targetFullNativeBeta m hm t) x w • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  intro m hm t x w
  have hfun : targetMap m hm = nativeTubeParam (targetRepresentative m) ∘ targetNativeLift m hm :=
    funext (nativeTubeParam_commute m hm)
  have hcomp : manifoldPullback sourceModel (𝓡 3) (targetFullNativeForm m hm t) (targetMap m hm) x w =
      nativeTubeMatrixPullback (targetRepresentative m) (targetFullNativeForm m hm t)
        (targetNativeLift m hm x) (mfderiv sourceModel sourceModel (targetNativeLift m hm) x w) := by
    rw [hfun, nativeTubeMatrixPullback_eq_manifoldPullback, manifoldPullback_apply, manifoldPullback_apply]
    rw [mfderiv_comp_apply x ((nativeTubeParam_contMDiff _).mdifferentiableAt (by simp))
      ((targetNativeLift_smooth m hm).mdifferentiableAt (by simp)) w]
    rfl
  have hc := targetFullNativeForm_collar m hm t (targetNativeLift m hm x)
    (lt_of_lt_of_le (small_good m hm x).2 (min_le_left _ _))
    (mfderiv sourceModel sourceModel (targetNativeLift m hm) x w)
  rw [nativeDerivative_commute m hm x w] at hc
  rw [hcomp]
  dsimp only [transitionScalar]
  rw [← sigmaDerivative m hm x w]
  simpa only [targetNativeLift, clockSigma, add_smul] using hc

theorem sourceReferenceAF_eq_fixedReference :
∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m),
  sourceReferenceAF m hm lambda.val = fixedReference m hm lambda := by
  intro m hm lambda
  rfl

theorem sourceResidueAF_eq_fullNativeAF :
∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m),
  sourceResidueAF m hm lambda = sourceFullNativeAF m hm (targetFullResidueParameter m hm lambda) := by
  intro m hm lambda
  rfl

private theorem conjugateScalar (a : ℝ) :
    (SourceExistingFamilyTransport.sourceWeyl : Matrix2) * (a • KnotHolonomy.Analysis.SU2AngularConnection.H) * ((SourceExistingFamilyTransport.sourceWeyl⁻¹ : SU2) : Matrix2) = (-a) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  rw [Matrix.mul_smul, Matrix.smul_mul, SourceExistingFamilyTransport.sourceWeyl_conjugate_H]
  simp only [smul_neg, neg_smul]

private theorem framedSmall (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRepresentative m))
    (x : smallSourceOpen m hm) (w : TangentSpace sourceModel x) :
    nativeTubeMatrixPullback (sourceRepresentative m)
      (SourceNativePullbackNaturality.framedPullback (fixedComplementDiffeomorph m hm) SourceExistingFamilyTransport.sourceWeyl A).form
      (sourceInclusion m hm x) (mfderiv sourceModel sourceModel (sourceInclusion m hm) x w) =
    (SourceExistingFamilyTransport.sourceWeyl : Matrix2) *
      manifoldPullback sourceModel (𝓡 3) A.form (targetMap m hm) x w * ((SourceExistingFamilyTransport.sourceWeyl⁻¹ : SU2) : Matrix2) := by
  rw [nativeTubeMatrixPullback_eq_manifoldPullback, manifoldPullback_apply,
    SourceNativePullbackNaturality.framedPullback_apply, manifoldPullback_apply]
  have h1 := mfderiv_comp_apply x
    ((fixedComplementDiffeomorph m hm).contMDiff.mdifferentiableAt (by simp))
    (((nativeTubeParam_contMDiff (sourceRepresentative m)).comp (sourceInclusion_smooth m hm)).mdifferentiableAt (by simp)) w
  have h2 := mfderiv_comp_apply x
    ((nativeTubeParam_contMDiff (sourceRepresentative m)).mdifferentiableAt (by simp))
    ((sourceInclusion_smooth m hm).mdifferentiableAt (by simp)) w
  rw [h2] at h1
  exact congrArg (fun z => (SourceExistingFamilyTransport.sourceWeyl : Matrix2) * A.form (targetMap m hm x) z *
    ((SourceExistingFamilyTransport.sourceWeyl⁻¹ : SU2) : Matrix2)) h1.symm

private theorem nativeClockMember (m : ℕ) (hm : 2 ≤ m)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm) :
    (x : Source) ∈ (clockSourceOpen m hm : Set Source) :=
  lt_of_lt_of_le hx (sourceNFRadius_spec m hm).2.2.2.1

private theorem native_real_sub (m : ℕ) (f g : nativeTubeSourceOpen (sourceRepresentative m) → ℝ)
    (x : nativeTubeSourceOpen (sourceRepresentative m))
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ) g x) (u : TangentSpace sourceModel x) :
    mvfderiv sourceModel (f-g) x u = mvfderiv sourceModel f x u - mvfderiv sourceModel g x u := by
  simp only [mvfderiv, ContinuousLinearMap.comp_apply]
  rw [mfderiv_sub hf hg]
  rfl

private theorem correctionDerivative (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 1) Circle => beta q.proj q.2))
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm)
    (u : TangentSpace sourceModel x) :
    mvfderiv sourceModel (correctionNative m hm omega beta) x u =
      omega * mvfderiv sourceModel (normalAngle m hm) (x : Source)
        (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u) -
      mvfderiv sourceModel (betaClockPrimitive m hm beta) (x : Source)
        (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u) := by
  have ha := (normalAngle_contMDiffOn m hm).contMDiffAt
    ((angleSourceOpen m hm).isOpen.mem_nhds (small_angle m hm (smallPoint m hm x hx)))
  have hp := (betaClockPrimitive_spatial_spec m hm beta hbeta).2.1.contMDiffAt
    ((clockSourceOpen m hm).isOpen.mem_nhds (nativeClockMember m hm x hx))
  have hi : ContMDiff sourceModel sourceModel ∞
      (fun y : nativeTubeSourceOpen (sourceRepresentative m) => (y : Source)) := contMDiff_subtype_val
  have han := ha.comp x hi.contMDiffAt
  have hpn := hp.comp x hi.contMDiffAt
  have hs : HasDerivAt (fun z : ℝ => omega*z) omega (nativeNormalAngle m hm x) :=
    hasDerivAt_const_mul omega
  have hmuld := mvfderiv_comp_apply x hs.differentiableAt.mdifferentiableAt
    (han.mdifferentiableAt (by simp)) u
  rw [mvfderiv_eq_fderiv, hs.hasFDerivAt.fderiv] at hmuld
  have hangular := mvfderiv_comp_apply x (ha.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp)) u
  have hprimitive := mvfderiv_comp_apply x (hp.mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp)) u
  have hf : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ)
      (fun y : nativeTubeSourceOpen (sourceRepresentative m) => omega*nativeNormalAngle m hm y) x :=
    (contMDiffAt_const.mul han).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ)
      (fun y : nativeTubeSourceOpen (sourceRepresentative m) => betaClockPrimitive m hm beta (y : Source)) x :=
    hpn.mdifferentiableAt (by simp)
  unfold correctionNative
  change mvfderiv sourceModel
    ((fun y : nativeTubeSourceOpen (sourceRepresentative m) => omega*nativeNormalAngle m hm y) -
      (fun y : nativeTubeSourceOpen (sourceRepresentative m) => betaClockPrimitive m hm beta (y : Source))) x u = _
  rw [native_real_sub m _ _ x hf hg u]
  have hmuleq : mvfderiv sourceModel (fun y : nativeTubeSourceOpen (sourceRepresentative m) =>
      omega*nativeNormalAngle m hm y) x u = omega * mvfderiv sourceModel (nativeNormalAngle m hm) x u := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, mvfderiv, smul_eq_mul, mul_comm] using hmuld
  rw [hmuleq]
  have hpair := congrArg₂ (fun a b : ℝ => omega*a-b) hangular hprimitive
  change omega * mvfderiv sourceModel (nativeNormalAngle m hm) x u -
      mvfderiv sourceModel (fun y : nativeTubeSourceOpen (sourceRepresentative m) =>
        betaClockPrimitive m hm beta (y : Source)) x u =
    omega * mvfderiv sourceModel (normalAngle m hm) (x : Source)
        (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u) -
      mvfderiv sourceModel (betaClockPrimitive m hm beta) (x : Source)
        (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u) at hpair
  exact hpair

run_cmd do
  IO.FS.writeFile "temp/SourceNFScalarReadback.LAST.txt" "NF:04:ACTUAL_NF_AND_SCALAR"
  Lean.logInfo "SOURCE_NF_SCALAR:NF:04:ACTUAL_NF_AND_SCALAR"

/- The receiver below is PRIVATE. Public endpoints supply its original target
   coefficient and beta hypotheses from the actual reference/full/retained parents. -/
private theorem scalarOnNative (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRepresentative m)) (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 1) Circle => beta q.proj q.2))
    (hcoefficient : ∀ (y : smallSourceOpen m hm) (v : TangentSpace sourceModel y),
      manifoldPullback sourceModel (𝓡 3) A.form (targetMap m hm) y v =
        transitionScalar m hm omega beta y v • KnotHolonomy.Analysis.SU2AngularConnection.H)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm)
    (u : TangentSpace sourceModel x) :
    nativeTubeMatrixPullback (sourceRepresentative m)
      (SourceNativePullbackNaturality.framedPullback (fixedComplementDiffeomorph m hm) SourceExistingFamilyTransport.sourceWeyl A).form x u =
      residualScalar m hm omega beta x u • KnotHolonomy.Analysis.SU2AngularConnection.H +
        mvfderiv sourceModel (correctionNative m hm omega beta) x u • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  let y := smallPoint m hm x hx
  let w := smallTangent m hm x hx u
  have hf := framedSmall m hm A y w
  rw [all_native_tangent_lift m hm x hx u] at hf
  rw [hcoefficient, conjugateScalar] at hf
  have hreal : -transitionScalar m hm omega beta y w =
      residualScalar m hm omega beta x u +
        mvfderiv sourceModel (correctionNative m hm omega beta) x u := by
    rw [correctionDerivative m hm omega beta hbeta x hx u]
    unfold transitionScalar residualScalar
    simp only [y, w, smallPoint, smallTangent, ContinuousLinearEquiv.apply_symm_apply]
    rw [sourceAngular_pullback m hm (x : Source) (small_angle m hm y)
      (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u)]
    rw [betaClockPrimitive_mvfderiv m hm beta hbeta (x : Source) (nativeClockMember m hm x hx)
      (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u)]
    ring
  rw [hreal, add_smul] at hf
  exact hf

theorem reference_scalar_readback :
∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm)
    (u : TangentSpace sourceModel x),
  nativeTubeMatrixPullback (sourceRepresentative m) (sourceReferenceAF m hm omega).form x u =
    residualScalar m hm omega (targetReferenceBeta m hm omega) x u • KnotHolonomy.Analysis.SU2AngularConnection.H +
      mvfderiv sourceModel (correctionNative m hm omega (targetReferenceBeta m hm omega)) x u • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  intro m hm omega x hx u
  exact scalarOnNative m hm (targetReferenceSmooth m hm omega) omega (targetReferenceBeta m hm omega)
    ((targetReferenceBeta_joint_contMDiff m hm).comp (contMDiff_id.prodMk contMDiff_const))
    (reference_target_scalar m hm omega) x hx u

theorem full_native_scalar_readback :
∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm)
    (u : TangentSpace sourceModel x),
  nativeTubeMatrixPullback (sourceRepresentative m) (sourceFullNativeAF m hm t).form x u =
    residualScalar m hm (birthPhaseAngle m t.val / (2*Real.pi)) (targetFullNativeBeta m hm t) x u • KnotHolonomy.Analysis.SU2AngularConnection.H +
      mvfderiv sourceModel (correctionNative m hm (birthPhaseAngle m t.val / (2*Real.pi)) (targetFullNativeBeta m hm t)) x u • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  intro m hm t x hx u
  exact scalarOnNative m hm (targetFullNativeSmooth m hm t)
    (birthPhaseAngle m t.val / (2*Real.pi)) (targetFullNativeBeta m hm t)
    ((targetFullNativeBeta_joint_contMDiff m hm).comp (contMDiff_id.prodMk contMDiff_const))
    (full_target_scalar m hm t) x hx u

theorem residue_scalar_readback :
∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm)
    (u : TangentSpace sourceModel x),
  nativeTubeMatrixPullback (sourceRepresentative m) (sourceResidueAF m hm lambda).form x u =
    residualScalar m hm lambda.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda)) x u • KnotHolonomy.Analysis.SU2AngularConnection.H +
      mvfderiv sourceModel (correctionNative m hm lambda.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda))) x u • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  intro m hm lambda x hx u
  have h := full_native_scalar_readback m hm (targetFullResidueParameter m hm lambda) x hx u
  rw [targetFullResidueParameter_frequency m hm lambda] at h
  rw [← sourceResidueAF_eq_fullNativeAF m hm lambda] at h
  exact h

theorem fixed_reference_scalar_readback :
∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm)
    (u : TangentSpace sourceModel x),
  nativeTubeMatrixPullback (sourceRepresentative m) (fixedReference m hm lambda).form x u =
    residualScalar m hm lambda.val (targetReferenceBeta m hm lambda.val) x u • KnotHolonomy.Analysis.SU2AngularConnection.H +
      mvfderiv sourceModel (correctionNative m hm lambda.val (targetReferenceBeta m hm lambda.val)) x u • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  intro m hm lambda x hx u
  rw [← sourceReferenceAF_eq_fixedReference m hm lambda]
  exact reference_scalar_readback m hm lambda.val x hx u

private theorem familyBeta_smooth (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ) (tau : ℝ) :
    ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 1) Circle => familyBeta m hm lambda chi tau q.proj q.2) := by
  have hr := (targetReferenceBeta_joint_contMDiff m hm).comp
    (contMDiff_id.prodMk (contMDiff_const : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun _ : TangentBundle (𝓡 1) Circle => lambda.val)))
  have ha := targetFullResidueBeta_contMDiff m hm lambda
  have hc : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun _ : TangentBundle (𝓡 1) Circle => (1-chi tau : ℝ)) := contMDiff_const
  have h := hr.add (hc.mul (ha.sub hr))
  convert h using 1 <;> funext q <;>
    simp only [familyBeta, Function.comp_def, id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]

private theorem family_target_scalar (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ) (tau : ℝ) (x : smallSourceOpen m hm) (w : TangentSpace sourceModel x) :
    manifoldPullback sourceModel (𝓡 3) (HonestLift.retainedFamily m hm lambda chi tau).form
      (targetMap m hm) x w = transitionScalar m hm lambda.val (familyBeta m hm lambda chi tau) x w • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  have hr := reference_target_scalar m hm lambda.val x w
  have ha := full_target_scalar m hm (targetFullResidueParameter m hm lambda) x w
  rw [targetFullResidueParameter_frequency m hm lambda] at ha
  rw [manifoldPullback_apply] at hr ha
  change (targetReferenceForm m hm lambda.val (targetMap m hm x)
      (mfderiv sourceModel (𝓡 3) (targetMap m hm) x w) +
    (1-chi tau) • (targetFullNativeForm m hm (targetFullResidueParameter m hm lambda) (targetMap m hm x)
      (mfderiv sourceModel (𝓡 3) (targetMap m hm) x w) -
      targetReferenceForm m hm lambda.val (targetMap m hm x)
      (mfderiv sourceModel (𝓡 3) (targetMap m hm) x w))) = _
  rw [hr, ha]
  rw [← sub_smul, smul_smul, ← add_smul]
  congr 1
  unfold transitionScalar familyBeta
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem fixed_family_scalar_readback :
∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ)
    (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm)
    (u : TangentSpace sourceModel x),
  nativeTubeMatrixPullback (sourceRepresentative m) (fixedFamily m hm lambda chi tau).form x u =
    residualScalar m hm lambda.val (familyBeta m hm lambda chi tau) x u • KnotHolonomy.Analysis.SU2AngularConnection.H +
      mvfderiv sourceModel (correctionNative m hm lambda.val (familyBeta m hm lambda chi tau)) x u • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  intro m hm lambda chi tau x hx u
  exact scalarOnNative m hm (HonestLift.retainedFamily m hm lambda chi tau) lambda.val
    (familyBeta m hm lambda chi tau) (familyBeta_smooth m hm lambda chi tau)
    (family_target_scalar m hm lambda chi tau) x hx u

theorem targetRadius_readback :
(@targetRadius : ∀ (m : ℕ) (hm : 2 ≤ m), ℝ) =
  (fun (m : ℕ) (hm : 2 ≤ m) =>
  min (targetFullNativeRadius m hm) (collarExtensionInnerRadius (targetRepresentative m)) : ∀ (m : ℕ) (hm : 2 ≤ m), ℝ) := rfl

theorem sourceNFRadius_readback :
(@sourceNFRadius : ∀ (m : ℕ) (hm : 2 ≤ m), ℝ) =
  (fun (m : ℕ) (hm : 2 ≤ m) =>
  (exists_sourceNFRadius m hm).choose : ∀ (m : ℕ) (hm : 2 ≤ m), ℝ) := rfl

theorem smallSourceOpen_readback :
(@smallSourceOpen : ∀ (m : ℕ) (hm : 2 ≤ m), TopologicalSpace.Opens Source) =
  (fun (m : ℕ) (hm : 2 ≤ m) =>
  nativeTubeSourceOpen (sourceRepresentative m) ⊓
    ⟨radialDomain (sourceNFRadius m hm), radialDomain_isOpen _⟩ : ∀ (m : ℕ) (hm : 2 ≤ m), TopologicalSpace.Opens Source) := rfl

theorem sourceInclusion_readback :
(@sourceInclusion : ∀ (m : ℕ) (hm : 2 ≤ m), smallSourceOpen m hm → nativeTubeSourceOpen (sourceRepresentative m)) =
  (fun (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) =>
  ⟨x.val,x.property.1⟩ : ∀ (m : ℕ) (hm : 2 ≤ m), smallSourceOpen m hm → nativeTubeSourceOpen (sourceRepresentative m)) := rfl

theorem targetNativeLift_readback :
(@targetNativeLift : ∀ (m : ℕ) (hm : 2 ≤ m), smallSourceOpen m hm → nativeTubeSourceOpen (targetRepresentative m)) =
  (fun (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) =>
  ⟨transition m hm x.val, ⟨
    (target_normal_lt_inner m hm x).trans ((innerRadius_lt_outerRadius _).trans (outerRadius_lt_tubeRadius _)),
    target_normal_ne m hm x⟩⟩ : ∀ (m : ℕ) (hm : 2 ≤ m), smallSourceOpen m hm → nativeTubeSourceOpen (targetRepresentative m)) := rfl

theorem targetCollarLift_readback :
(@targetCollarLift : ∀ (m : ℕ) (hm : 2 ≤ m), smallSourceOpen m hm → collarSourceOpen (innerRadius (targetRepresentative m))) =
  (fun (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) =>
  ⟨transition m hm x.val, ⟨target_normal_ne m hm x, target_normal_lt_inner m hm x⟩⟩ : ∀ (m : ℕ) (hm : 2 ≤ m), smallSourceOpen m hm → collarSourceOpen (innerRadius (targetRepresentative m))) := rfl

theorem smallDerivativeEquiv_readback :
(@smallDerivativeEquiv : ∀ (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm), TangentSpace sourceModel x ≃L[ℝ] TangentSpace sourceModel (x : Source)) =
  (fun (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) =>
  (LinearMap.linearEquivOfInjective
    (mfderiv sourceModel sourceModel (fun y : smallSourceOpen m hm => (y : Source)) x).toLinearMap
    ((TauCeti.SmoothEmbedding.ofOpens (I := sourceModel) (n := ∞) (smallSourceOpen m hm)).isImmersion.mfderiv_injective
      (by simp) x) rfl).toContinuousLinearEquiv : ∀ (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm), TangentSpace sourceModel x ≃L[ℝ] TangentSpace sourceModel (x : Source)) := rfl

theorem smallPoint_readback :
(@smallPoint : ∀ (m : ℕ) (hm : 2 ≤ m) (x : nativeTubeSourceOpen (sourceRepresentative m)), ‖x.val.2‖ < sourceNFRadius m hm → smallSourceOpen m hm) =
  (fun (m : ℕ) (hm : 2 ≤ m) (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm) =>
  ⟨x.val,⟨x.property,hx⟩⟩ : ∀ (m : ℕ) (hm : 2 ≤ m) (x : nativeTubeSourceOpen (sourceRepresentative m)), ‖x.val.2‖ < sourceNFRadius m hm → smallSourceOpen m hm) := rfl

theorem smallTangent_readback :
(@smallTangent : ∀ (m : ℕ) (hm : 2 ≤ m) (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm), TangentSpace sourceModel x → TangentSpace sourceModel (smallPoint m hm x hx)) =
  (fun (m : ℕ) (hm : 2 ≤ m) (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm) (u : TangentSpace sourceModel x) =>
  (smallDerivativeEquiv m hm (smallPoint m hm x hx)).symm
    (nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u) : ∀ (m : ℕ) (hm : 2 ≤ m) (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm), TangentSpace sourceModel x → TangentSpace sourceModel (smallPoint m hm x hx)) := rfl

theorem targetMap_readback :
(@targetMap : ∀ (m : ℕ) (hm : 2 ≤ m), smallSourceOpen m hm → Complement (targetRepresentative m)) =
  (fun (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm) =>
  fixedComplementDiffeomorph m hm (nativeTubeParam (sourceRepresentative m) (sourceInclusion m hm x)) : ∀ (m : ℕ) (hm : 2 ≤ m), smallSourceOpen m hm → Complement (targetRepresentative m)) := rfl

theorem targetReferenceSmooth_readback :
(@targetReferenceSmooth : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ), ChernSimonsFunctional.SmoothForm (targetRepresentative m)) =
  (fun (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) =>
  { form := targetReferenceForm m hm omega
    mem_su2 := targetReferenceForm_mem_su2 m hm omega
    smooth := targetReferenceForm_contMDiff m hm omega } : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ), ChernSimonsFunctional.SmoothForm (targetRepresentative m)) := rfl

theorem targetFullNativeSmooth_readback :
(@targetFullNativeSmooth : ∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm), ChernSimonsFunctional.SmoothForm (targetRepresentative m)) =
  (fun (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) =>
  { form := targetFullNativeForm m hm t
    mem_su2 := targetFullNativeForm_mem_su2 m hm t
    smooth := targetFullNativeForm_contMDiff m hm t } : ∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm), ChernSimonsFunctional.SmoothForm (targetRepresentative m)) := rfl

theorem sourceReferenceAF_readback :
(@sourceReferenceAF : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ), ChernSimonsFunctional.SmoothForm (sourceRepresentative m)) =
  (fun (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) =>
  SourceNativePullbackNaturality.framedPullback (fixedComplementDiffeomorph m hm) SourceExistingFamilyTransport.sourceWeyl (targetReferenceSmooth m hm omega) : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ), ChernSimonsFunctional.SmoothForm (sourceRepresentative m)) := rfl

theorem sourceFullNativeAF_readback :
(@sourceFullNativeAF : ∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm), ChernSimonsFunctional.SmoothForm (sourceRepresentative m)) =
  (fun (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) =>
  SourceNativePullbackNaturality.framedPullback (fixedComplementDiffeomorph m hm) SourceExistingFamilyTransport.sourceWeyl (targetFullNativeSmooth m hm t) : ∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm), ChernSimonsFunctional.SmoothForm (sourceRepresentative m)) := rfl

theorem sourceResidueAF_readback :
(@sourceResidueAF : ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m), ChernSimonsFunctional.SmoothForm (sourceRepresentative m)) =
  (fun (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) =>
  fixedFull m hm lambda : ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m), ChernSimonsFunctional.SmoothForm (sourceRepresentative m)) := rfl

theorem correctionNative_readback :
(@correctionNative : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ), nativeTubeSourceOpen (sourceRepresentative m) → ℝ) =
  (fun (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (x : nativeTubeSourceOpen (sourceRepresentative m)) =>
  omega * nativeNormalAngle m hm x - betaClockPrimitive m hm beta (x : Source) : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ), nativeTubeSourceOpen (sourceRepresentative m) → ℝ) := rfl

theorem residualScalar_readback :
(@residualScalar : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (x : nativeTubeSourceOpen (sourceRepresentative m)), TangentSpace sourceModel x → ℝ) =
  (fun (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (x : nativeTubeSourceOpen (sourceRepresentative m)) (u : TangentSpace sourceModel x) =>
  let xi := nativeTubeSourceDerivativeEquiv (sourceRepresentative m) x u;
  -omega * sourceAngularForm (x : Source) xi + omega * phaseMaurer m hm x.val.1 xi.1 -
    beta (TwoBoxSourceClock.sourceDiffeomorph m x.val.1)
      (mfderiv sourceModel (𝓡 1) (fun p : Source => TwoBoxSourceClock.sourceDiffeomorph m p.1) (x : Source) xi) : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (x : nativeTubeSourceOpen (sourceRepresentative m)), TangentSpace sourceModel x → ℝ) := rfl

theorem transitionScalar_readback :
(@transitionScalar : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (x : smallSourceOpen m hm), TangentSpace sourceModel x → ℝ) =
  (fun (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (x : smallSourceOpen m hm) (w : TangentSpace sourceModel x) =>
  let xi := smallDerivativeEquiv m hm x w;
  -omega * sourceAngularForm (transition m hm (x : Source))
      (mfderiv sourceModel sourceModel (transition m hm) (x : Source) xi) +
    beta (clockSigma m hm (x : Source)) (mfderiv sourceModel (𝓡 1) (clockSigma m hm) (x : Source) xi) : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (x : smallSourceOpen m hm), TangentSpace sourceModel x → ℝ) := rfl

theorem familyBeta_readback :
(@familyBeta : ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ), (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) =
  (fun (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ) =>
  targetReferenceBeta m hm lambda.val + (1-chi tau) •
    (targetFullNativeBeta m hm (targetFullResidueParameter m hm lambda) - targetReferenceBeta m hm lambda.val) : ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ), (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) := rfl

/- Data checks stay inside the same namespace, with the same instances. -/
#check (@targetRadius : ∀ (m : ℕ) (hm : 2 ≤ m), ℝ)
#check (@sourceNFRadius : ∀ (m : ℕ) (hm : 2 ≤ m), ℝ)
#check (@smallSourceOpen : ∀ (m : ℕ) (hm : 2 ≤ m), TopologicalSpace.Opens Source)
#check (@sourceInclusion : ∀ (m : ℕ) (hm : 2 ≤ m), smallSourceOpen m hm → nativeTubeSourceOpen (sourceRepresentative m))
#check (@targetNativeLift : ∀ (m : ℕ) (hm : 2 ≤ m), smallSourceOpen m hm → nativeTubeSourceOpen (targetRepresentative m))
#check (@targetCollarLift : ∀ (m : ℕ) (hm : 2 ≤ m), smallSourceOpen m hm → collarSourceOpen (innerRadius (targetRepresentative m)))
#check (@smallDerivativeEquiv : ∀ (m : ℕ) (hm : 2 ≤ m) (x : smallSourceOpen m hm), TangentSpace sourceModel x ≃L[ℝ] TangentSpace sourceModel (x : Source))
#check (@smallPoint : ∀ (m : ℕ) (hm : 2 ≤ m) (x : nativeTubeSourceOpen (sourceRepresentative m)), ‖x.val.2‖ < sourceNFRadius m hm → smallSourceOpen m hm)
#check (@smallTangent : ∀ (m : ℕ) (hm : 2 ≤ m) (x : nativeTubeSourceOpen (sourceRepresentative m)) (hx : ‖x.val.2‖ < sourceNFRadius m hm), TangentSpace sourceModel x → TangentSpace sourceModel (smallPoint m hm x hx))
#check (@targetMap : ∀ (m : ℕ) (hm : 2 ≤ m), smallSourceOpen m hm → Complement (targetRepresentative m))
#check (@targetReferenceSmooth : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ), ChernSimonsFunctional.SmoothForm (targetRepresentative m))
#check (@targetFullNativeSmooth : ∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm), ChernSimonsFunctional.SmoothForm (targetRepresentative m))
#check (@sourceReferenceAF : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ), ChernSimonsFunctional.SmoothForm (sourceRepresentative m))
#check (@sourceFullNativeAF : ∀ (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm), ChernSimonsFunctional.SmoothForm (sourceRepresentative m))
#check (@sourceResidueAF : ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m), ChernSimonsFunctional.SmoothForm (sourceRepresentative m))
#check (@correctionNative : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ), nativeTubeSourceOpen (sourceRepresentative m) → ℝ)
#check (@residualScalar : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (x : nativeTubeSourceOpen (sourceRepresentative m)), TangentSpace sourceModel x → ℝ)
#check (@transitionScalar : ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (x : smallSourceOpen m hm), TangentSpace sourceModel x → ℝ)
#check (@familyBeta : ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (tau : ℝ), (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)

end
end KnotHolonomy.ProofExecution20261021.SourceNFScalarReadbackV2

run_cmd do
  IO.FS.writeFile "temp/SourceNFScalarReadback.LAST.txt" "NF:05:SOURCE_EOF_NOT_PASS"
  Lean.logInfo "SOURCE_NF_SCALAR:NF:05:SOURCE_EOF_NOT_PASS"
