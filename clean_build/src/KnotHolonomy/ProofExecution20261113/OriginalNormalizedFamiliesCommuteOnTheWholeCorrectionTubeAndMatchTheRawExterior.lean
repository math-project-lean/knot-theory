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

open KnotHolonomy.ProofExecution20261021.SourceNFScalarReadbackV2
open Filter
set_option maxHeartbeats 26500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalizedFamiliesCommuteOnTheWholeCorrectionTubeAndMatchTheRawExterior

open private extensionRegion_closed extensionRegion_subset globalCorrection_zero
  meridian_H_conjugate reference_beta_smooth full_beta_smooth from
  KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open SourceMarkedFamilyAlignment
local notation "H₀" => KnotHolonomy.Analysis.SU2AngularConnection.H

private theorem tube_surjective (K : Representative) (x : nativeTubeSourceOpen K) :
    Surjective (mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x) := by
  intro v
  have hp := nativeTubeParam_mem_puncturedTube K x
  have he : tubeInverse K ∘ nativeTubeParam K = (fun y : nativeTubeSourceOpen K => (y : Source)) :=
    funext (tubeInverse_nativeTubeParam K)
  have hc := mfderiv_comp x
    ((tubeInverse_contMDiffAt K hp).mdifferentiableAt (by simp))
    ((nativeTubeParam_contMDiff K x).mdifferentiableAt (by simp))
  rw [he] at hc
  obtain ⟨u, hu⟩ := (nativeTubeSourceDerivativeEquiv K x).surjective
    (mfderiv (𝓡 3) sourceModel (tubeInverse K) (nativeTubeParam K x) v)
  refine ⟨u, tubeInverse_mfderiv_injective K hp ?_⟩
  have ha := congrArg (fun L : TangentSpace sourceModel x →L[ℝ] TangentSpace sourceModel (x : Source) =>
    L u) hc
  change nativeTubeSourceDerivativeEquiv K x u =
    mfderiv (𝓡 3) sourceModel (tubeInverse K) (nativeTubeParam K x)
      (mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x u) at ha
  exact ha.symm.trans hu

private theorem normalized_diagonal (m : ℕ) (hm : 2 ≤ m) (freq : ℝ)
    (β : SourceOriginalCollarGaugeNormalization.CircleForm) (hb : BetaSmooth β)
    (A : ChernSimonsFunctional.SmoothForm (sourceRepresentative m))
    (p : Complement (sourceRepresentative m)) (v : TangentSpace (𝓡 3) p)
    (h : ∃ c : ℝ, A.form p v = c • H₀) :
    ∃ z : ℝ, (SourceOriginalCollarGaugeNormalization.normalize m hm freq β hb A).form p v =
      z • H₀ := by
  obtain ⟨c,hc⟩ := h
  let f := globalCorrection m hm freq β
  have hd := meridianMatrix_mvfderiv (𝓡 3)
    ((globalCorrection_contMDiff m hm freq β hb).mdifferentiable (by simp) p) v
  have hi : (SU2Characters.meridian (f p) : Matrix2) *
      ((SU2Characters.meridian (f p))⁻¹ : SU2) = 1 := by
    change ((SU2Characters.meridian (f p) * (SU2Characters.meridian (f p))⁻¹ : SU2) : Matrix2) = 1
    simp
  refine ⟨c - mvfderiv (𝓡 3) f p v,?_⟩
  change manifoldGaugeTransform (𝓡 3) A.form (fun q => SU2Characters.meridian (f q)) p v = _
  rw [manifoldGaugeTransform_apply,hc,meridian_H_conjugate]
  unfold f at hi ⊢
  rw [hd,smul_mul_assoc,mul_assoc,hi,mul_one,sub_smul]

private theorem normalized_exterior (m : ℕ) (hm : 2 ≤ m) (freq : ℝ)
    (β : SourceOriginalCollarGaugeNormalization.CircleForm) (hb : BetaSmooth β)
    (A : ChernSimonsFunctional.SmoothForm (sourceRepresentative m))
    (p : Complement (sourceRepresentative m))
    (hp : p ∉ complementTubeBall (sourceRepresentative m)
      (SourceOriginalCollarGaugeNormalization.sourceRadius m hm)) :
    (SourceOriginalCollarGaugeNormalization.normalize m hm freq β hb A).form p = A.form p := by
  have hrad := SourceOriginalCollarGaugeNormalization.radius_spec m hm
  have he : p ∈ (extensionRegion m hm)ᶜ := by
    intro h
    have hd := extensionRegion_subset m hm h
    exact hp ((mem_complementTubeBall_iff _ hrad.2.2.2.2 p).mpr
      ⟨hd.1,lt_trans hd.2 hrad.2.2.2.1⟩)
  let g := gaugeFunction m hm freq β
  have hnear : g =ᶠ[𝓝 p] fun _ => (1 : SU2) := by
    filter_upwards [(extensionRegion_closed m hm).isOpen_compl.mem_nhds he] with q hq
    exact (congrArg SU2Characters.meridian (globalCorrection_zero m hm freq β q hq)).trans
      meridian_zero
  have hg : g p = 1 := hnear.self_of_nhds
  have hmat : (fun q => (g q : Matrix2)) =ᶠ[𝓝 p] fun _ => (1 : Matrix2) := by
    filter_upwards [hnear] with q hq
    change g q = 1 at hq
    simp [hq]
  apply ContinuousLinearMap.ext
  intro v
  change manifoldGaugeTransform (𝓡 3) A.form g p v = A.form p v
  rw [manifoldGaugeTransform_apply,mvfderiv_eq_of_eventuallyEq (𝓡 3) hmat,mvfderiv_const,hg]
  simp

theorem the_two_actual_normalized_families_are_diagonal_on_the_entire_correction_tube_and_equal_the_raw_forms_off_it :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let V := complementTubeBall K (SourceOriginalCollarGaugeNormalization.sourceRadius m hm)
    (0 < SourceOriginalCollarGaugeNormalization.sourceRadius m hm) ∧
    (SourceOriginalCollarGaugeNormalization.sourceRadius m hm ≤ tubeRadius K) ∧ IsCompact Vᶜ ∧
    (∀ (p : Complement K), p ∈ V →
      (∀ (freq : ℝ) (v : TangentSpace (𝓡 3) p),
        ∃ z : ℝ, (referenceB m hm freq).form p v = z • KnotHolonomy.Analysis.SU2AngularConnection.H) ∧
      (∀ (t : fullBirthParameterOpen m hm) (v : TangentSpace (𝓡 3) p),
        ∃ z : ℝ, (fullNativeB m hm t).form p v = z • KnotHolonomy.Analysis.SU2AngularConnection.H)) ∧
    (∀ (p : Complement K), p ∉ V →
      (∀ (freq : ℝ), (referenceB m hm freq).form p = (sourceReferenceAF m hm freq).form p) ∧
      (∀ (t : fullBirthParameterOpen m hm), (fullNativeB m hm t).form p = (sourceFullNativeAF m hm t).form p)) := by
  intro m hm K V
  have hrad := SourceOriginalCollarGaugeNormalization.radius_spec m hm
  have hpos := (sourceNFRadius_spec m hm).1
  have hle := hrad.2.2.2.2
  refine ⟨hpos,hle,complementTubeBall_compl_isCompact K hpos hle,?_,?_⟩
  · intro p hp
    obtain ⟨ht,hn⟩ := (mem_complementTubeBall_iff K hle p).mp hp
    let x := nativeTubeSourceOfPoint K p ht
    have hx : ‖x.val.2‖ < sourceNFRadius m hm := hn
    have heq : nativeTubeParam K x = p := nativeTubeParam_sourceOfPoint K p ht
    have lift (A : ChernSimonsFunctional.SmoothForm K)
        (hA : ∀ u : TangentSpace sourceModel x, ∃ c : ℝ,
          nativeTubeMatrixPullback K A.form x u = c • H₀) :
        ∀ v : TangentSpace (𝓡 3) p, ∃ c : ℝ, A.form p v = c • H₀ := by
      rw [← heq]
      intro v
      obtain ⟨u,hu⟩ := tube_surjective K x v
      rw [← hu]
      exact hA u
    constructor
    · intro freq v
      refine normalized_diagonal m hm freq _ (reference_beta_smooth m hm freq)
        (sourceReferenceAF m hm freq) p v ?_
      refine lift (sourceReferenceAF m hm freq) (fun u => ?_) v
      have h := reference_scalar_readback m hm freq x hx u
      rw [← add_smul] at h
      exact ⟨_,h⟩
    · intro t v
      refine normalized_diagonal m hm (birthPhaseAngle m t.val / (2 * Real.pi)) _ (full_beta_smooth m hm t)
        (sourceFullNativeAF m hm t) p v ?_
      refine lift (sourceFullNativeAF m hm t) (fun u => ?_) v
      have h := full_native_scalar_readback m hm t x hx u
      rw [← add_smul] at h
      exact ⟨_,h⟩
  · intro p hp
    constructor
    · intro freq
      exact normalized_exterior m hm freq _ (reference_beta_smooth m hm freq)
        (sourceReferenceAF m hm freq) p hp
    · intro t
      exact normalized_exterior m hm (birthPhaseAngle m t.val / (2 * Real.pi)) _
        (full_beta_smooth m hm t) (sourceFullNativeAF m hm t) p hp

end KnotHolonomy.ProofExecution20261113.OriginalNormalizedFamiliesCommuteOnTheWholeCorrectionTubeAndMatchTheRawExterior
