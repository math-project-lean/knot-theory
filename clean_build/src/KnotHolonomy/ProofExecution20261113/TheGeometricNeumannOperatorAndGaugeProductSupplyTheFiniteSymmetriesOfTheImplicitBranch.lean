import KnotHolonomy.ProofExecution20261113.TheExactFiniteSymmetryClassesAreClosedAndStableUnderTheActualCayleyGaugeCorrection
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.TheActualPulledScalarGraphTransportsTheFullFirstOrderQuaternionGaugeEquation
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
import KnotHolonomy.ProofExecution20261113.TheSameOrthogonalAndFibreIsotropyPreserveEveryWeakIntertwinerAndItsPrimitive
import KnotHolonomy.ProofExecution20261113.MultiplyingFourClosedScalarJetsComposesUnitGaugesAndTheirWeakIntertwiningEquations
import KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
import KnotHolonomy.ProofExecution20261113.TheTwoActualQuaternionProductsReadAllFourFirstJetSlotsWithTheirOrderedDerivatives
import KnotHolonomy.ProofExecution20261113.TheHamiltonProductOnTheClosedGaugeGraphCarriesTheSameIntertwinerFromSourceToTarget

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
open KnotHolonomy.ProofExecution20261113.TheExactFiniteSymmetryClassesAreClosedAndStableUnderTheActualCayleyGaugeCorrection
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
open KnotHolonomy.ProofExecution20261113.TheSameOrthogonalAndFibreIsotropyPreserveEveryWeakIntertwinerAndItsPrimitive
open KnotHolonomy.ProofExecution20261113.MultiplyingFourClosedScalarJetsComposesUnitGaugesAndTheirWeakIntertwiningEquations
open KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
open KnotHolonomy.ProofExecution20261113.TheTwoActualQuaternionProductsReadAllFourFirstJetSlotsWithTheirOrderedDerivatives
open KnotHolonomy.ProofExecution20261113.TheHamiltonProductOnTheClosedGaugeGraphCarriesTheSameIntertwinerFromSourceToTarget

namespace KnotHolonomy.ProofExecution20261113.TheGeometricNeumannOperatorAndGaugeProductSupplyTheFiniteSymmetriesOfTheImplicitBranch

universe u

theorem the_closed_weak_transformation_law_and_genuine_gauge_product_give_the_same_fixed_branch_without_averaging :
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
    letI : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
    let cross := fun (g b : E) => (WithLp.toLp 2
      (Fin.cases (motive := fun _ : Fin 4 => E) 0 (fun i => g i • b)) : V)
      ∀ (S₀ : Submodule ℝ Y₀) (J : H →L[ℝ] Lp E 6 μ)
        (M : Y₀ →L[ℝ] H →L[ℝ] H) (P₀ : Y₀ →L[ℝ] Y₀ →L[ℝ] Y₀),
        (S₀ : Set Y₀) = closure S →
        (∀ q ∈ S₀, ⇑(J q.2) =ᵐ[μ] fun p => q.2 p 0) →
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) →
        (∀ q r, P₀ q r = (q.1 * r.1, M q r.2 + M r q.2)) →
        (∀ q ∈ S₀, ∀ r ∈ S₀, P₀ q r ∈ S₀) →
      let unit := fun (x : G₀) => (∀ k, x k ∈ S₀) ∧
        (∀ p : ↥K, Quaternion.normSq (val x p.val) = 1)
      ∀ (act : G₀ → V₃ → V₃) (g : V₃ → G₀) (cay : Q₀ → Q₀),
        IsClosed {x | unit x} →
        (∀ x a, unit x → reg a →
          reg (act x a) ∧ fit x a (act x a) ∧ ∀ b, reg b → (fit x a b ↔ b = act x a)) →
        (∀ τ : Q₀, Quaternion.normSq τ = 1 → ∀ z, cay (star τ * z * τ) = star τ * cay z * τ) →
        (∀ᶠ v in 𝓝 (0 : V₃), unit (g v) ∧
          ∀ p : ↥K, val (g v) p.val = cay (pot (π₀ v) p)) →
        ∀ (Γ : Type) [Fintype Γ] (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → Q₀),
          (∀ γ, Quaternion.normSq (τ γ) = 1) →
          let Ad := fun (γ : Γ) (q : Q₀) => star (τ γ) * q * τ γ
          let D₀ := {a : V₃ | reg a ∧ ∀ γ, ∀ᵐ p ∂μ, ∀ v,
            field a p v = Ad γ (field a (O γ p) (O γ v))}
          let G₁ := {x : G₀ | unit x ∧ ∀ γ, ∀ p q : ↥K,
            q.val = O γ p.val → val x p.val = Ad γ (val x q.val)}
          ∃ U : Γ → V₃ →L[ℝ] V₃,
          IsClosed D₀ ∧ IsClosed G₁ ∧ g 0 ∈ G₁ ∧
          (∀ x ∈ G₁, ∀ a ∈ D₀, act x a ∈ D₀) ∧
          (∀ x ∈ G₁, ∀ y ∈ G₁, ∃ z ∈ G₁, ∀ a ∈ D₀, act z a = act x (act y a)) ∧
          (∀ᶠ v in 𝓝 (0 : V₃), π₀ v = v → (∀ γ, U γ v = v) → g v ∈ G₁) ∧
          (∀ᶠ v in 𝓝 (0 : V₃), ∀ a ∈ D₀, ∀ γ,
            π₀ (act (g v) a) = 0 → π₀ v = v →
              π₀ (act (g (U γ v)) a) = 0 ∧ π₀ (U γ v) = U γ v) := by
  intro E e V jet B μ H d grad Y sk Z A K P X S W G R C hW hGW hGA hRange hIdem hC hEstimate
    L hRead hWeak Z₀ dir Q₀ q₃ V₃ field π₀ pot reg ext Y₀ G₀ val dx A₀ fit cross
    S₀ J M P₀ hS hJ hM hP₀ hPClosed unit act g cay hUnit hAct hCay hNear
    Γ instΓ O τ hτ Ad D₀ G₁
  have hFaith : ∀ z ∈ Z₀, ∀ w ∈ Z₀, (∀ᵐ p ∂μ, z p 0 = w p 0) → z = w := by
    intro z hz w hw hzw
    exact (the_true_compactly_supported_weak_derivative_recovers_every_free_first_jet_from_its_value
      z hz w hw).2.mpr hzw
  have hEach (γ : Γ) :=
    the_actual_isotropy_operator_commutes_with_the_projection_and_intertwines_all_gauge_equations
      W G R C hW hGW hGA hRange hIdem hC hEstimate L hRead hWeak (O γ) S₀ hS (τ γ) (hτ γ)
  choose U hU using hEach
  obtain ⟨product, _, hVal, _, hUnitProduct, hFitProduct⟩ :=
    the_scalar_graph_product_defines_the_actual_continuous_composition_with_weak_leibniz_and_intertwining
      S₀ M P₀ hP₀ hPClosed J hJ hM
  have hProduct : ∀ x y, unit x → unit y → ∃ z, unit z ∧
      (∀ p, val z p = val x p * val y p) ∧
      ∀ a, reg a → act z a = act x (act y a) := by
    intro x y hx hy
    have hUnitZ : unit (product x y) := hUnitProduct x y hx hy
    refine ⟨product x y, hUnitZ, hVal x y, fun a ha => ?_⟩
    obtain ⟨hyReg, hyFit, _⟩ := hAct y a hy ha
    obtain ⟨hxReg, hxFit, _⟩ := hAct x (act y a) hx hyReg
    have hFitZ : fit (product x y) a (act x (act y a)) :=
      hFitProduct x y a (act y a) (act x (act y a)) hx hy hxFit hyFit
    have hUnique := (hAct (product x y) a hUnitZ ha).2.2 (act x (act y a)) hxReg
    exact (hUnique.mp hFitZ).symm
  refine ⟨U, ?_⟩
  exact the_actual_finite_isotropy_action_closes_the_two_solution_spaces_and_preserves_each_nearby_root
    Z₀ R L isClosed_closure hFaith S₀ act g cay hUnit hAct hCay hNear hProduct Γ O τ hτ U hU

end KnotHolonomy.ProofExecution20261113.TheGeometricNeumannOperatorAndGaugeProductSupplyTheFiniteSymmetriesOfTheImplicitBranch

