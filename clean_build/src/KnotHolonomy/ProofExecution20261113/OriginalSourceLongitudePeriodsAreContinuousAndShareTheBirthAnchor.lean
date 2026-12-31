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

namespace KnotHolonomy.ProofExecution20261113.OriginalSourceLongitudePeriodsAreContinuousAndShareTheBirthAnchor

theorem the_actual_two_native_source_longitude_coefficients_and_their_periods_are_continuous_and_agree_exactly_at_birth :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    let z : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
    let P := fun (a : CircleForm) => ∫ t in (0 : ℝ)..1,
      a (z t) (realCurveTangent (𝓡 1) z t)
    let βR := fun x : ParameterInterval m =>
      sourceBeta m hm x.val (targetReferenceBeta m hm x.val)
    let βF := fun x : ParameterInterval m =>
      sourceBeta m hm x.val (targetFullNativeBeta m hm (targetFullResidueParameter m hm (oldResidue m x)))
    (Continuous (fun w : ParameterInterval m × ℝ =>
      βR w.1 (z w.2) (realCurveTangent (𝓡 1) z w.2))) ∧
    (Continuous (fun w : ParameterInterval m × ℝ =>
      βF w.1 (z w.2) (realCurveTangent (𝓡 1) z w.2))) ∧
    Continuous (fun x => P (βR x)) ∧ Continuous (fun x => P (βF x)) ∧
    ∀ x : ParameterInterval m, x.val = birthTargetLowerResidue m →
      βF x = βR x ∧ P (βF x) = P (βR x) := by
  intro m hm z P βR βF
  have hz : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ z :=
    contMDiff_circleExp.comp ((contMDiff_const (c := 2 * Real.pi)).mul contMDiff_id)
  have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : ℝ => (⟨t, (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1⟩ :
        TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have ht := (hz.contMDiff_tangentMap (m := ∞) (by simp)).comp hu
  have hd := (TwoBoxSourceClock.sourceDiffeomorph m).contMDiff.contMDiff_tangentMap
    (m := ∞) (by simp)
  have hv : Continuous (fun w : ParameterInterval m × ℝ => w.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hp : Continuous (fun w : ParameterInterval m × ℝ =>
      targetFullResidueParameter m hm (oldResidue m w.1)) :=
    ((birthTargetParameter_continuous m hm).comp hv).subtype_mk _
  have hphase := hv.mul (((phaseMaurer_contMDiff m hm).comp ht).continuous.comp
    (continuous_snd : Continuous (fun w : ParameterInterval m × ℝ => w.2)))
  have hclock := (hd.comp ht).continuous.comp
    (continuous_snd : Continuous (fun w : ParameterInterval m × ℝ => w.2))
  have hR : Continuous (fun w : ParameterInterval m × ℝ =>
      βR w.1 (z w.2) (realCurveTangent (𝓡 1) z w.2)) := by
    have h := (targetReferenceBeta_joint_contMDiff m hm).continuous.comp (hclock.prodMk hv)
    apply (hphase.sub h).congr
    intro w
    rfl
  have hF : Continuous (fun w : ParameterInterval m × ℝ =>
      βF w.1 (z w.2) (realCurveTangent (𝓡 1) z w.2)) := by
    have h := (targetFullNativeBeta_joint_contMDiff m hm).continuous.comp (hclock.prodMk hp)
    apply (hphase.sub h).congr
    intro w
    rfl
  have period (β : ParameterInterval m → CircleForm)
      (h : Continuous (fun w : ParameterInterval m × ℝ =>
        β w.1 (z w.2) (realCurveTangent (𝓡 1) z w.2))) :
      Continuous (fun x => P (β x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun x t => β x (z t) (realCurveTangent (𝓡 1) z t)) h 0 1
  refine ⟨hR, hF, period βR hR, period βF hF, ?_⟩
  intro x hx
  have hparam : targetFullResidueParameter m hm (oldResidue m x) =
      ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ := by
    apply Subtype.ext
    change birthTargetParameter m hm x.val = 0
    rw [hx, birthTargetParameter_lower m hm]
  have href : x.val = birthReferenceFrequency m :=
    hx.trans (targetBirthFrequency_eq_lower m hm).symm
  have hbeta : targetFullNativeBeta m hm (targetFullResidueParameter m hm (oldResidue m x)) =
      targetReferenceBeta m hm x.val := by
    rw [hparam, targetFullNativeBeta_birth m hm, href, targetReferenceBeta_birth m hm]
  have he : βF x = βR x := congrArg (sourceBeta m hm x.val) hbeta
  exact ⟨he, congrArg P he⟩

end KnotHolonomy.ProofExecution20261113.OriginalSourceLongitudePeriodsAreContinuousAndShareTheBirthAnchor
