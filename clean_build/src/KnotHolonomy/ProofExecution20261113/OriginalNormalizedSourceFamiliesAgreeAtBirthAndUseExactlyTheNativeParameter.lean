import KnotHolonomy.ProofExecution20261113.OriginalNativeFrequencyIsAnalyticOnTheClosedPositiveBranch
import KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
import KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
import KnotHolonomy.FullContracts20261013.FloerConstruction
import KnotHolonomy.Dots.Development.HolonomyPerturbation.CurveHolonomy
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMeridianConvention

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison

open KnotHolonomy.FullContracts20261013
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000


open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SmoothTorusDescent
open MeasureTheory
open KnotHolonomy.ProofExecution20261021.SourceNativeNormalAngle
set_option maxHeartbeats 23500000
open KnotHolonomy.ProofExecution20261113
open OriginalNativeFrequencyIsAnalyticOnTheClosedPositiveBranch
open KnotHolonomy.ProofExecution20261021.SourceNFScalarReadbackV2

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedSourceFamiliesAgreeAtBirthAndUseExactlyTheNativeParameter

private theorem smooth_eq_of_form_eq {K : Representative} {A B : ChernSimonsFunctional.SmoothForm K}
    (h : A.form = B.form) : A = B := by
  cases A
  cases B
  cases h
  rfl

private theorem normalize_eq_of_inputs {m : ℕ} {hm : 2 ≤ m} {w v : ℝ}
    {β γ : SourceOriginalCollarGaugeNormalization.CircleForm}
    {hβ : SourceOriginalCollarGaugeNormalization.BetaSmooth β}
    {hγ : SourceOriginalCollarGaugeNormalization.BetaSmooth γ}
    {A B : ChernSimonsFunctional.SmoothForm (SourceMarkedFamilyAlignment.sourceRepresentative m)}
    (hw : w = v) (hb : β = γ) (ha : A = B) :
    SourceOriginalCollarGaugeNormalization.normalize m hm w β hβ A =
      SourceOriginalCollarGaugeNormalization.normalize m hm v γ hγ B := by
  subst v
  subst γ
  subst B
  rfl

theorem the_original_normalized_forms_use_the_actual_native_parameter_and_the_full_and_reference_values_are_equal_at_birth :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    let U := birthTargetTerminalParameter m hm
    let Ω : ℝ → ℝ := fun u => birthPhaseAngle m u / (2 * Real.pi)
    (∀ x : ParameterInterval m,
      let lam := oldResidue m x
      let t := targetFullResidueParameter m hm lam
      t.val ∈ Icc 0 U ∧ Ω t.val = x.val ∧
      residueB m hm lam = fullNativeB m hm t ∧
      (x.val = birthTargetLowerResidue m → residueB m hm lam = referenceB m hm x.val)) ∧
    (∀ u ∈ Icc 0 U, ∃ x : ParameterInterval m, x.val = Ω u ∧
      (targetFullResidueParameter m hm (oldResidue m x)).val = u ∧
      residueB m hm (oldResidue m x) =
        fullNativeB m hm (targetFullResidueParameter m hm (oldResidue m x))) := by
  intro m hm U Ω
  obtain ⟨_,_,hparam,hinv⟩ :=
    the_actual_native_frequency_is_analytic_and_inverts_the_original_parameter_including_both_endpoints
      m hm
  have hfull (x : ParameterInterval m) :
      residueB m hm (oldResidue m x) =
        fullNativeB m hm (targetFullResidueParameter m hm (oldResidue m x)) := by
    unfold residueB fullNativeB
    exact normalize_eq_of_inputs (hparam x).2.symm rfl
      (sourceResidueAF_eq_fullNativeAF m hm (oldResidue m x))
  constructor
  · intro x lam t
    refine ⟨(hparam x).1,(hparam x).2,hfull x,?_⟩
    intro hx
    have ht : t = ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ := by
      apply Subtype.ext
      change birthTargetParameter m hm x.val = 0
      rw [hx,birthTargetParameter_lower m hm]
    have href : x.val = birthReferenceFrequency m :=
      hx.trans (targetBirthFrequency_eq_lower m hm).symm
    have hβ : targetFullNativeBeta m hm t = targetReferenceBeta m hm x.val := by
      rw [ht,targetFullNativeBeta_birth m hm,href,targetReferenceBeta_birth m hm]
    have htarget : targetFullNativeSmooth m hm t = targetReferenceSmooth m hm x.val := by
      apply smooth_eq_of_form_eq
      change targetFullNativeForm m hm t = targetReferenceForm m hm x.val
      rw [ht,targetFullNativeForm_birth m hm,href,targetReferenceForm_birth m hm]
    have hsource : sourceResidueAF m hm lam = sourceReferenceAF m hm x.val := by
      rw [sourceResidueAF_eq_fullNativeAF m hm lam]
      change sourceFullNativeAF m hm t = sourceReferenceAF m hm x.val
      unfold sourceFullNativeAF sourceReferenceAF
      rw [htarget]
    unfold residueB referenceB
    exact normalize_eq_of_inputs rfl hβ hsource
  · intro u hu
    obtain ⟨_,hmem,hleft,_⟩ := hinv u hu
    let x : ParameterInterval m := ⟨Ω u,hmem⟩
    exact ⟨x,rfl,hleft,hfull x⟩

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedSourceFamiliesAgreeAtBirthAndUseExactlyTheNativeParameter
