import KnotHolonomy.ProofExecution20261113.TheActualPulledScalarGraphTransportsTheFullFirstOrderQuaternionGaugeEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.UnitQuaternionConjugationAndOrthogonalPullbackActTogetherOnTheThreeRealJetComponents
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
import KnotHolonomy.ProofExecution20261113.TheActualFiniteIsotropyActionPreservesNeumannGaugeAndAllConnectionAndPotentialReadings
import KnotHolonomy.ProofExecution20261113.TheClosedScalarGaugeGraphIsFaithfullyDeterminedByItsContinuousBallValue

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
open KnotHolonomy.ProofExecution20261113.TheActualPulledScalarGraphTransportsTheFullFirstOrderQuaternionGaugeEquation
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
open KnotHolonomy.ProofExecution20261113.TheActualFiniteIsotropyActionPreservesNeumannGaugeAndAllConnectionAndPotentialReadings
open KnotHolonomy.ProofExecution20261113.TheClosedScalarGaugeGraphIsFaithfullyDeterminedByItsContinuousBallValue

namespace KnotHolonomy.ProofExecution20261113.TheSameOrthogonalAndFibreIsotropyPreserveEveryWeakIntertwinerAndItsPrimitive

universe u

theorem the_actual_isotropy_operator_commutes_with_the_projection_and_intertwines_all_gauge_equations :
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
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
      let Y₀ := X × H
      let G₀ := Fin 4 → Y₀
      let val := fun (x : G₀) (p : E) =>
        q₃ (ext (x 0).1 p) (fun i => ext (x i.succ).1 p)
      let dx := fun (x : G₀) (p : E) (j : Fin 3) =>
        q₃ ((x 0).2 p 0 j) (fun i => (x i.succ).2 p 0 j)
      let A := fun (a : V₃) (p : E) (j : Fin 3) => q₃ 0 (fun i => a i p 0 j)
      let fit := fun (x : G₀) (a b : V₃) =>
        ∀ᵐ p ∂μ, ∀ j : Fin 3, dx x p j = val x p * A a p j - A b p j * val x p
      ∀ (S₀ : Submodule ℝ Y₀), (S₀ : Set Y₀) = closure S →
      ∀ τ : Q₀, Quaternion.normSq τ = 1 →
      let Ad := fun (q : Q₀) => star τ * q * τ
      ∃ T₃ : V₃ →L[ℝ] V₃,
        (∀ a, reg a → reg (T₃ a) ∧ π₀ (T₃ a) = T₃ (π₀ a)) ∧
        (∀ a, π₀ a = a → π₀ (T₃ a) = T₃ a ∧
          ∀ p q : ↥K, q.val = O p.val → pot (T₃ a) p = Ad (pot a q)) ∧
        (∀ a, ∀ᵐ p ∂μ, ∀ v, field (T₃ a) p v = Ad (field a (O p) (O v))) ∧
      ∀ (x y : G₀), (∀ k, x k ∈ S₀) → (∀ k, y k ∈ S₀) →
        (∀ p q : ↥K, q.val = O p.val → val y p.val = Ad (val x q.val)) →
        ∀ a b, fit x a b → fit y (T₃ a) (T₃ b) := by
  dsimp only
  intro W G R C hW hGW hGA hRange hIdem hC hEstimate L hRead hWeak O S₀ hS τ hτ
  obtain ⟨U, B₀, hMeasure, hReadPull, hDir, hClosed, hIsotropy⟩ :=
    the_same_free_neumann_problem_carries_every_adjoint_orthogonal_action_on_all_three_jet_components
      W G R C hW hGW hGA hRange hIdem hC hEstimate L hRead hWeak O
  obtain ⟨c, T₃, hConj, hRows, hProjection, hPrimitive, hField⟩ := hIsotropy τ hτ
  have hFaith : ∀ q ∈ S₀, ∀ r ∈ S₀, q.1 = r.1 → q = r := by
    intro q hq r hr hSame
    change q ∈ (S₀ : Set _) at hq
    change r ∈ (S₀ : Set _) at hr
    rw [hS] at hq hr
    exact (the_actual_closed_scalar_pair_has_the_same_weak_gradient_and_equal_continuous_values_force_equal_jets
      q hq r hr).2.2.mpr hSame
  have hGraph : ∀ q ∈ S₀, (B₀ q.1, U q.2) ∈ S₀ := by
    intro q hq
    change q ∈ (S₀ : Set _) at hq
    change (B₀ q.1, U q.2) ∈ (S₀ : Set _)
    rw [hS] at hq ⊢
    exact hClosed q hq
  exact ⟨T₃, hProjection, hPrimitive, hField,
    closed_graph_faithfulness_transports_the_weak_gauge_equation_in_every_direction
      S₀ O U B₀ hFaith hMeasure hReadPull hDir hGraph τ hτ c T₃ hConj hRows hField⟩

end KnotHolonomy.ProofExecution20261113.TheSameOrthogonalAndFibreIsotropyPreserveEveryWeakIntertwinerAndItsPrimitive
