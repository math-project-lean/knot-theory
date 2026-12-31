import KnotHolonomy.ProofExecution20261113.UnitQuaternionConjugationAndOrthogonalPullbackActTogetherOnTheThreeRealJetComponents
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.WholeBallWeakTestingCommutesWithTheActualOrthogonalChangeOfVariablesAndAllFirstSlots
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
import KnotHolonomy.ProofExecution20261113.EveryOrthogonalPullbackPreservesTheClosedScalarGaugeGraphAndCommutesWithTheFreeNeumannSplitting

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
open KnotHolonomy.ProofExecution20261113.UnitQuaternionConjugationAndOrthogonalPullbackActTogetherOnTheThreeRealJetComponents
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
open KnotHolonomy.ProofExecution20261113.EveryOrthogonalPullbackPreservesTheClosedScalarGaugeGraphAndCommutesWithTheFreeNeumannSplitting

namespace KnotHolonomy.ProofExecution20261113.TheActualFiniteIsotropyActionPreservesNeumannGaugeAndAllConnectionAndPotentialReadings

universe u

theorem the_same_free_neumann_problem_carries_every_adjoint_orthogonal_action_on_all_three_jet_components :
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
      let Q₀ := Quaternion ℝ
      let q₃ := fun (r : ℝ) (x : Fin 3 → ℝ) => (⟨r, x 0, x 1, x 2⟩ : Q₀)
      let V₃ := Fin 3 → H
      let field := fun (a : V₃) (p v : E) => q₃ 0 (fun i => dir (a i) p v)
      let π₀ := fun (a : V₃) (i : Fin 3) => R (a i)
      let pot := fun (a : V₃) (p : ↥K) => q₃ 0 (fun i => L (a i) p)
      let reg := fun (a : V₃) => ∀ i, a i ∈ Z₀
      ∃ (U : H →L[ℝ] H) (B₀ : X →L[ℝ] X), MeasurePreserving O μ μ ∧
        (∀ (f : X) (p q : ↥K), q.val = O p.val → B₀ f p = f q) ∧
        (∀ z, ∀ᵐ p ∂μ, ∀ v : E, dir (U z) p v = dir z (O p) (O v)) ∧
        (∀ q ∈ closure S, (B₀ q.1, U q.2) ∈ closure S) ∧
      ∀ τ : Q₀, Quaternion.normSq τ = 1 →
      let Ad := fun (q : Q₀) => star τ * q * τ
      ∃ (c : Fin 3 → Fin 3 → ℝ) (T₃ : V₃ →L[ℝ] V₃),
        (∀ r x, q₃ r (fun i => ∑ j, c i j * x j) = Ad (q₃ r x)) ∧
        (∀ a i, T₃ a i = ∑ j, c i j • U (a j)) ∧
        (∀ a, reg a → reg (T₃ a) ∧ π₀ (T₃ a) = T₃ (π₀ a)) ∧
        (∀ a, π₀ a = a → π₀ (T₃ a) = T₃ a ∧
          ∀ p q : ↥K, q.val = O p.val → pot (T₃ a) p = Ad (pot a q)) ∧
        (∀ a, ∀ᵐ p ∂μ, ∀ v, field (T₃ a) p v = Ad (field a (O p) (O v))) := by
  dsimp only
  intro W G R C hW hGW hGA hRange hIdem hC hEstimate L hRead hWeak O
  obtain ⟨U, B₀, hMeasure, hScalar, _hSlots, hClosed, hGraph, hFixed,
    hDirections, _hPairing, hProjection, _hKernel⟩ :=
    the_geometric_pullback_commutes_on_both_closed_graphs_with_the_actual_normalized_primitive_and_projection
      W G R C hW hGW hGA hRange hIdem hC hEstimate L hRead hWeak O
  have hDir := fun z => (hDirections z).mono (fun _ hp v => (hp v).1)
  refine ⟨U, B₀, hMeasure, hScalar, hDir, hGraph, ?_⟩
  have hStable : ∀ z ∈ W.topologicalClosure, U z ∈ W.topologicalClosure := by
    intro z hz
    change z ∈ closure (W : Set _) at hz
    change U z ∈ closure (W : Set _)
    rw [hW] at hz ⊢
    exact hClosed z hz
  have hComm : ∀ z ∈ W.topologicalClosure, R (U z) = U (R z) := by
    intro z hz
    change z ∈ closure (W : Set _) at hz
    rw [hW] at hz
    exact (hProjection z hz).1
  have hAction :=
    the_combined_isotropy_operator_intertwines_the_actual_projection_primitives_and_directional_values
      W.topologicalClosure R L O U hStable hComm
      (fun z hz => ⟨(hFixed z hz).1, fun p q hpq => by
        rw [(hFixed z hz).2, hScalar (L z) p q hpq]⟩)
      hDir
  intro τ hτ
  obtain ⟨c, T, hAd, hRows, hRegular, hPots, hFields⟩ := hAction τ hτ
  refine ⟨c, T, hAd, hRows, ?_, hPots, hFields⟩
  intro a ha
  have haW : ∀ i, a i ∈ W.topologicalClosure := by
    intro i
    change a i ∈ closure (W : Set _)
    rw [hW]
    exact ha i
  obtain ⟨hImage, hCommutes⟩ := hRegular a haW
  refine ⟨?_, hCommutes⟩
  intro i
  have hi : T a i ∈ closure (W : Set _) := hImage i
  rwa [hW] at hi

end KnotHolonomy.ProofExecution20261113.TheActualFiniteIsotropyActionPreservesNeumannGaugeAndAllConnectionAndPotentialReadings
