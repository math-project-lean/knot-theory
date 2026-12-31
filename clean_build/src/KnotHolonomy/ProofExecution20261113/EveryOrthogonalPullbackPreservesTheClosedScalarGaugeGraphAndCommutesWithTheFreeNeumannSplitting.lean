import KnotHolonomy.ProofExecution20261113.WholeBallWeakTestingCommutesWithTheActualOrthogonalChangeOfVariablesAndAllFirstSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.OrthogonalChangesOfVariablesTransportActualBallJetsGradientsAndMeanZeroPrimitives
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
import KnotHolonomy.ProofExecution20261113.PullingBackTheClosedBallGraphsPreservesTheActualExactSubspaceAndItsNormalizedPotential
import KnotHolonomy.ProofExecution20261113.SmoothBallTestsDetectTheWholeExactComponentOfTheFreeWeakNeumannProjection
import KnotHolonomy.ProofExecution20261113.ReplacingOneCompactSmoothingKernelControlsTheValueAndAllFirstDerivatives
import KnotHolonomy.ProofExecution20261113.AUniformPolynomialKernelHasPolynomialConvolutionsWithAllCompactDensities
import KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
import KnotHolonomy.ProofExecution20261113.TheActualFiniteFiltrationContainsEverySmoothedPolynomialTestOnTheThreeBall
import KnotHolonomy.ProofExecution20261113.TheOriginalFiniteFiltrationIsDenseOnTheClosedThreeBallInTheTrueFirstJetNorm
import KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot
import KnotHolonomy.ProofExecution20261113.EveryFreeNeumannProjectionIsUniquelyRecoveredByTheOriginalWholeBallTests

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
open KnotHolonomy.ProofExecution20261113.WholeBallWeakTestingCommutesWithTheActualOrthogonalChangeOfVariablesAndAllFirstSlots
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
open KnotHolonomy.ProofExecution20261113.PullingBackTheClosedBallGraphsPreservesTheActualExactSubspaceAndItsNormalizedPotential
open KnotHolonomy.ProofExecution20261113.SmoothBallTestsDetectTheWholeExactComponentOfTheFreeWeakNeumannProjection
open KnotHolonomy.ProofExecution20261113.ReplacingOneCompactSmoothingKernelControlsTheValueAndAllFirstDerivatives
open KnotHolonomy.ProofExecution20261113.AUniformPolynomialKernelHasPolynomialConvolutionsWithAllCompactDensities
open KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
open KnotHolonomy.ProofExecution20261113.TheActualFiniteFiltrationContainsEverySmoothedPolynomialTestOnTheThreeBall
open KnotHolonomy.ProofExecution20261113.TheOriginalFiniteFiltrationIsDenseOnTheClosedThreeBallInTheTrueFirstJetNorm
open KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot
open KnotHolonomy.ProofExecution20261113.EveryFreeNeumannProjectionIsUniquelyRecoveredByTheOriginalWholeBallTests

namespace KnotHolonomy.ProofExecution20261113.EveryOrthogonalPullbackPreservesTheClosedScalarGaugeGraphAndCommutesWithTheFreeNeumannSplitting

universe u

theorem the_geometric_pullback_commutes_on_both_closed_graphs_with_the_actual_normalized_primitive_and_projection :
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
      (∀ z ∈ closure (W : Set H), ∀ u : E → ℝ, ContDiff ℝ ∞ u →
        (∫ p, fderiv ℝ u p (z p 0 - (R z) p 0) ∂μ) = 0) →
    let Z₀ := closure Z
    ∀ O : E ≃ₗᵢ[ℝ] E,
      let dir := fun (z : H) (p v : E) => ∑ i : Fin 3, v i * z p 0 i
      let der := fun (z : H) (p v : E) => ∑ i : Fin 3, v i • z p i.succ

      ∃ (U : H →L[ℝ] H) (B₀ : X →L[ℝ] X), MeasurePreserving O μ μ ∧
        (∀ (f : X) (p q : ↥K), q.val = O p.val → B₀ f p = f q) ∧
        (∀ z, ∀ᵐ p ∂μ, U z p 0 = O.symm (z (O p) 0) ∧
          ∀ j : Fin 3, U z p j.succ =
            O.symm (∑ i : Fin 3, O (e j) i • z (O p) i.succ)) ∧
        (∀ z ∈ closure Z, U z ∈ closure Z) ∧
        (∀ q ∈ closure S, (B₀ q.1, U q.2) ∈ closure S) ∧
        (∀ z, R z = z → R (U z) = U z ∧ L (U z) = B₀ (L z)) ∧
      (∀ z, ∀ᵐ p ∂μ, ∀ v : E,
        dir (U z) p v = dir z (O p) (O v) ∧
        der (U z) p v = O.symm (der z (O p) (O v))) ∧
      (∀ z, ∀ f : E → ℝ, ContDiff ℝ 1 f →
        (∫ p, fderiv ℝ f p (U z p 0) ∂μ) =
          ∫ p, fderiv ℝ (f ∘ O.symm) p (z p 0) ∂μ) ∧
      (∀ z ∈ Z₀, R (U z) = U (R z) ∧
        U (z - R z) = U z - R (U z) ∧ L (R (U z)) = B₀ (L (R z))) ∧
      (∀ z ∈ Z₀, R z = 0 → R (U z) = 0) := by
  dsimp only
  intro W G R C hW hGW hGA hRange hIdem hC hEstimate L hRead hWeak O
  obtain ⟨U, B₀, hMeasure, hScalar, hSlots, hVector, hGraph, hFixed⟩ :=
    the_free_gauge_and_vector_graphs_and_normalized_potential_commute_with_every_orthogonal_pullback
      W G R C hW hGW hGA hRange hIdem hC hEstimate L hRead O
  have hWeakUnique :=
    (the_original_polynomial_approximation_and_closed_jet_faithfulness_give_all_neumann_equivalences
      W G R hW hGW hGA hRange hWeak).1
  have hStable : ∀ z ∈ W.topologicalClosure, U z ∈ W.topologicalClosure := by
    intro z hz
    have hz' : z ∈ closure (W : Set _) := hz
    change U z ∈ closure (W : Set _)
    rw [hW] at hz' ⊢
    exact hVector z hz'
  obtain ⟨hDirections, hPairing, hProjection, hKernel⟩ :=
    whole_ball_testing_and_actual_directional_readings_determine_the_equivariant_neumann_splitting
      W.topologicalClosure R L O U B₀ hMeasure hSlots hStable hIdem hFixed
      (fun z hz w hw => by
        have hw' : w ∈ Set.range R := ⟨w, hw⟩
        rw [hRange] at hw'
        exact hWeakUnique z hz w hw')
  refine ⟨U, B₀, hMeasure, hScalar, hSlots, hVector, hGraph, hFixed,
    hDirections, hPairing, ?_, ?_⟩
  · intro z hz
    apply hProjection
    change z ∈ closure (W : Set _)
    rwa [hW]
  · intro z hz hZero
    apply hKernel z _ hZero
    change z ∈ closure (W : Set _)
    rwa [hW]
end KnotHolonomy.ProofExecution20261113.EveryOrthogonalPullbackPreservesTheClosedScalarGaugeGraphAndCommutesWithTheFreeNeumannSplitting
