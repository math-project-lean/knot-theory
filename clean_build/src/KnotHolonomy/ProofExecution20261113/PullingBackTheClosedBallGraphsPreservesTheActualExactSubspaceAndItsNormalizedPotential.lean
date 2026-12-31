import KnotHolonomy.ProofExecution20261113.OrthogonalChangesOfVariablesTransportActualBallJetsGradientsAndMeanZeroPrimitives
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel
import KnotHolonomy.ProofExecution20261113.TheActualGradientJetControlsItsUniqueMeanZeroPrimitiveOnTheClosedBall
import KnotHolonomy.ProofExecution20261113.TheTrueThreeDimensionalClosedBallCarriesTheHalfExponentOscillationEstimate
import KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
import KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
import KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
import KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
import KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
import KnotHolonomy.ProofExecution20261113.TheDerivedFirstJetEnergyControlsTheHalfHolderModulusIncludingBothBoundaryPoints
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
import KnotHolonomy.ProofExecution20261113.TheMeanZeroScalarPotentialIsUniformlyLipschitzInTheActualGradientJet
import KnotHolonomy.ProofExecution20261113.EverySmoothScalarHasItsTrueFixedGradientAndTheSameNormalizedPrimitiveOnTheCompletion

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry
open KnotHolonomy.ProofExecution20261113.OrthogonalChangesOfVariablesTransportActualBallJetsGradientsAndMeanZeroPrimitives
open KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel
open KnotHolonomy.ProofExecution20261113.TheActualGradientJetControlsItsUniqueMeanZeroPrimitiveOnTheClosedBall
open KnotHolonomy.ProofExecution20261113.TheTrueThreeDimensionalClosedBallCarriesTheHalfExponentOscillationEstimate
open KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
open KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
open KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
open KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
open KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
open KnotHolonomy.ProofExecution20261113.TheDerivedFirstJetEnergyControlsTheHalfHolderModulusIncludingBothBoundaryPoints
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
open KnotHolonomy.ProofExecution20261113.TheMeanZeroScalarPotentialIsUniformlyLipschitzInTheActualGradientJet
open KnotHolonomy.ProofExecution20261113.EverySmoothScalarHasItsTrueFixedGradientAndTheSameNormalizedPrimitiveOnTheCompletion

namespace KnotHolonomy.ProofExecution20261113.PullingBackTheClosedBallGraphsPreservesTheActualExactSubspaceAndItsNormalizedPotential

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Jet := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev ballMeasure : Measure Space := volume.restrict (Metric.ball 0 1)
private abbrev JetLp := Lp Jet 2 ballMeasure
private abbrev closedBall : Set Space := Metric.closedBall 0 1
private abbrev BallValues := C(↥closedBall, ℝ)

private theorem maps_closure {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {s : Set α} {t : Set β} (hf : Continuous f) (h : MapsTo f s t) :
    MapsTo f (closure s) (closure t) := by
  intro x hx
  have himage : f x ∈ closure (f '' s) :=
    image_closure_subset_closure_image hf ⟨x, hx, rfl⟩
  exact closure_mono (Set.image_subset_iff.mpr h) himage

private theorem closedBall_image (O : Space ≃ₗᵢ[ℝ] Space) (p : ↥closedBall) :
    O p.val ∈ closedBall := by
  have hp : dist p.val (0 : Space) ≤ 1 := Metric.mem_closedBall.mp p.property
  change O p.val ∈ Metric.closedBall (0 : Space) 1
  rw [Metric.mem_closedBall, dist_zero_right, O.norm_map]
  simpa only [dist_zero_right] using hp

theorem the_free_gauge_and_vector_graphs_and_normalized_potential_commute_with_every_orthogonal_pullback :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let Y := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let sk := fun (v : V) => (WithLp.toLp 2
      (fun ij : Fin 3 × Fin 3 => v ij.1.succ ij.2 - v ij.2.succ ij.1) : Y)
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let A := {z : H | ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (⇑z =ᵐ[μ] jet (grad u))}
    let K := Metric.closedBall (0 : E) 1
    let P := fun (u : E → ℝ) (x : E) =>
      u x - (μ.real Set.univ)⁻¹ * ∫ y, u y ∂μ
    let X := C(↥K, ℝ)
    let S := {q : X × H | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
      (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
    ∀ (W G : Submodule ℝ H) (R : H →L[ℝ] H) (C : H →L[ℝ] Lp Y 2 μ),
      closure (W : Set H) = closure Z → G ≤ W → (G : Set H) ⊆ A →
      Set.range R = closure (G : Set H) → (∀ x, R (R x) = R x) →
      (∀ z, ⇑(C z) =ᵐ[μ] fun p => sk (z p)) →
      (∀ z ∈ closure (W : Set H), ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) →
      ∀ L : H →L[ℝ] C(↥K, ℝ),
      (∀ z ∈ G, ∀ u : E → ℝ, ContDiff ℝ 2 u → (⇑z =ᵐ[μ] jet (grad u)) →
        ∀ x : ↥K, L z x = P u x.val) →
    ∀ O : E ≃ₗᵢ[ℝ] E,
      ∃ (U : H →L[ℝ] H) (B₀ : X →L[ℝ] X), MeasurePreserving O μ μ ∧
        (∀ (f : X) (p q : ↥K), q.val = O p.val → B₀ f p = f q) ∧
        (∀ z, ∀ᵐ p ∂μ, U z p 0 = O.symm (z (O p) 0) ∧
          ∀ j : Fin 3, U z p j.succ =
            O.symm (∑ i : Fin 3, O (e j) i • z (O p) i.succ)) ∧
        (∀ z ∈ closure Z, U z ∈ closure Z) ∧
        (∀ q ∈ closure S, (B₀ q.1, U q.2) ∈ closure S) ∧
        (∀ z, R z = z → R (U z) = U z ∧ L (U z) = B₀ (L z)) := by
  dsimp only
  intro W G R C hW hGW hGA hRange hIdem hC hEstimate L hRead O
  obtain ⟨U, B₀, hMeasure, hValues, hSlots, hVector, hScalar⟩ :=
    orthogonal_pullback_on_the_free_ball_has_the_full_covariant_first_jet_and_scalar_readback O
  obtain ⟨_, _, _, _, hFull⟩ :=
    the_same_neumann_projection_and_compact_primitive_recover_every_true_smooth_gradient_and_normalized_value
      W G R C hW hGW hGA hRange hIdem hC hEstimate L hRead
  refine ⟨U, B₀, hMeasure, hValues, hSlots, ?_, ?_, ?_⟩
  · apply maps_closure U.continuous
    intro z hz
    obtain ⟨b, hb, hzb⟩ := hz
    obtain ⟨hOb, hUzb⟩ := hVector b hb z hzb
    exact ⟨fun p => O.symm (b (O p)), hOb, hUzb⟩
  · let F : BallValues × JetLp → BallValues × JetLp := fun q => (B₀ q.1, U q.2)
    have hF : Continuous F :=
      (B₀.continuous.comp continuous_fst).prodMk (U.continuous.comp continuous_snd)
    apply maps_closure hF
    intro q hq
    obtain ⟨f, hf, hqValues, hqJet⟩ := hq
    obtain ⟨hOf, _, _, hOJet⟩ := hScalar f hf
    refine ⟨f ∘ O, hOf, ?_, hOJet q.2 hqJet⟩
    intro p
    let pO : ↥closedBall := ⟨O p.val, closedBall_image O p⟩
    calc
      B₀ q.1 p = q.1 pO := hValues q.1 p pO rfl
      _ = f pO.val := hqValues pO
      _ = (f ∘ O) p.val := rfl
  · let D : Set JetLp := {z | R (U z) = U z ∧ L (U z) = B₀ (L z)}
    have hD : IsClosed D :=
      (isClosed_eq (R.continuous.comp U.continuous) U.continuous).inter
        (isClosed_eq (L.continuous.comp U.continuous) (B₀.continuous.comp L.continuous))
    have hGD : (G : Set JetLp) ⊆ D := by
      intro z hz
      obtain ⟨f, hf, hzJet⟩ := hGA hz
      obtain ⟨hOf, _, hNormalize, hOJet⟩ := hScalar f hf
      obtain ⟨_, hRU, hReadU⟩ := (hFull (f ∘ O) hOf).2 (U z) (hOJet z hzJet)
      refine ⟨hRU, ?_⟩
      ext p
      let pO : ↥closedBall := ⟨O p.val, closedBall_image O p⟩
      rw [hValues (L z) p pO rfl, hReadU p, hRead z hz f hf hzJet pO]
      exact hNormalize p.val
    intro z hz
    have hzClosure : z ∈ closure (G : Set JetLp) := by
      rw [← hRange]
      exact ⟨z, hz⟩
    exact closure_minimal hGD hD hzClosure

end KnotHolonomy.ProofExecution20261113.PullingBackTheClosedBallGraphsPreservesTheActualExactSubspaceAndItsNormalizedPotential
