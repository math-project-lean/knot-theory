import KnotHolonomy.ProofExecution20261113.TheBoundedClosedGaugeRelationIsProperByUniformAndThenStrongRecovery
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.FourBoundedGaugeRowsHaveOneUniformSubsequenceAndAStrongLimitWheneverTheCoefficientsConverge
import KnotHolonomy.ProofExecution20261113.TheActualBallMeanAndGradientDetermineTheWholeClosedSecondJetGraph
import KnotHolonomy.ProofExecution20261113.FourGaugeRowsControlTheirActualSixthNormBeforeTheirFullDerivativeNorm
import KnotHolonomy.ProofExecution20261113.TheClosedSecondJetProductActsAssociativelyOnEveryActualFreeFirstJet
import KnotHolonomy.ProofExecution20261113.ActualContinuousValuesAndSixthPowerGradientSlotsGiveAFirstJetMultiplier
import KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
import KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
import KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
import KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
import KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
import KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
import KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference
import KnotHolonomy.ProofExecution20261113.OnTheUnitBallEverySmoothJetSubspaceHasItsTrueSixthPowerLimitReading
import KnotHolonomy.ProofExecution20261113.TheScalarGaugeActionMultipliesTheOriginalFirstJetWithItsTrueLeibnizRule
import KnotHolonomy.ProofExecution20261113.TheActualLeibnizActionGivesAUnitalProductAndAModuleOnTheTwoClosedBallSpaces
import KnotHolonomy.ProofExecution20261113.TheActualBallGaugeEquationForcesUniformSecondJetBoundsAndStrongDifferenceControl
import KnotHolonomy.ProofExecution20261113.TheTrueMeanAndCompactPrimitiveUpgradeUniformGaugeConvergenceToTheFullSecondJetGraph
import KnotHolonomy.ProofExecution20261113.OneBoundedFourByFourCoefficientOperatorEncodesTheTrueQuaternionGaugeEquation
import KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
import KnotHolonomy.ProofExecution20261113.TheTwoActualQuaternionProductsReadAllFourFirstJetSlotsWithTheirOrderedDerivatives
import KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot
import KnotHolonomy.ProofExecution20261113.TheActualFirstJetGaugeIntertwiningEquationIsEquivalentToTheFourClosedDerivativeRows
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
open KnotHolonomy.ProofExecution20261113.TheBoundedClosedGaugeRelationIsProperByUniformAndThenStrongRecovery
open KnotHolonomy.ProofExecution20261113.FourBoundedGaugeRowsHaveOneUniformSubsequenceAndAStrongLimitWheneverTheCoefficientsConverge
open KnotHolonomy.ProofExecution20261113.TheActualBallMeanAndGradientDetermineTheWholeClosedSecondJetGraph
open KnotHolonomy.ProofExecution20261113.FourGaugeRowsControlTheirActualSixthNormBeforeTheirFullDerivativeNorm
open KnotHolonomy.ProofExecution20261113.TheClosedSecondJetProductActsAssociativelyOnEveryActualFreeFirstJet
open KnotHolonomy.ProofExecution20261113.ActualContinuousValuesAndSixthPowerGradientSlotsGiveAFirstJetMultiplier
open KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
open KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
open KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
open KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
open KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
open KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
open KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference
open KnotHolonomy.ProofExecution20261113.OnTheUnitBallEverySmoothJetSubspaceHasItsTrueSixthPowerLimitReading
open KnotHolonomy.ProofExecution20261113.TheScalarGaugeActionMultipliesTheOriginalFirstJetWithItsTrueLeibnizRule
open KnotHolonomy.ProofExecution20261113.TheActualLeibnizActionGivesAUnitalProductAndAModuleOnTheTwoClosedBallSpaces
open KnotHolonomy.ProofExecution20261113.TheActualBallGaugeEquationForcesUniformSecondJetBoundsAndStrongDifferenceControl
open KnotHolonomy.ProofExecution20261113.TheTrueMeanAndCompactPrimitiveUpgradeUniformGaugeConvergenceToTheFullSecondJetGraph
open KnotHolonomy.ProofExecution20261113.OneBoundedFourByFourCoefficientOperatorEncodesTheTrueQuaternionGaugeEquation
open KnotHolonomy.ProofExecution20261113.BothQuaternionActionsLiftThroughTheSameContinuousBilinearMapAndEveryAlmostLinearReading
open KnotHolonomy.ProofExecution20261113.TheTwoActualQuaternionProductsReadAllFourFirstJetSlotsWithTheirOrderedDerivatives
open KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot
open KnotHolonomy.ProofExecution20261113.TheActualFirstJetGaugeIntertwiningEquationIsEquivalentToTheFourClosedDerivativeRows
open KnotHolonomy.ProofExecution20261113.TheClosedScalarGaugeGraphIsFaithfullyDeterminedByItsContinuousBallValue

namespace KnotHolonomy.ProofExecution20261113.TheActualIntertwiningAndCurvatureEquationsCloseTheProjectionOfEveryClosedBoundedGaugeFamily

universe u

theorem the_actual_weak_gauge_derivative_rows_close_the_projection_and_compact_fibres_over_the_ball :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let P := fun (u : E → ℝ) (x : E) =>
      u x - (μ.real Set.univ)⁻¹ * ∫ y, u y ∂μ
    let X := C(↥K, ℝ)
    let S := {q : X × H | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
      (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
    ∀ W : Submodule ℝ H, (W : Set H) ⊆ Z → closure (W : Set H) = closure Z →
      ∀ L : H →L[ℝ] X, IsCompact (closure (L '' Metric.closedBall (0 : H) 1)) →
      (∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ z : H, (⇑z =ᵐ[μ] jet (grad u)) →
        ∀ x : ↥K, L z x = P u x.val) →
      let S₀ := closure S
      let Z₀ := closure Z
      let V₀ := Fin 3 → Lp (EuclideanSpace ℝ (Fin 3 × Fin 3)) 2 μ
      let U := Fin 3 → H
      let Y₀ := X × H
      let G₀ := Fin 4 → Y₀
    let Q₀ := Quaternion ℝ
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let val := fun (x : Fin 4 → Y₀) (p : E) => quat (fun i => ext (x i).1 p)
    let slot := fun (w : Fin 4 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      quat (fun k => w k p i j)
    let dx := fun (x : Fin 4 → Y₀) (p : E) (i : Fin 3) =>
      slot (fun k => (x k).2) p 0 i
    let A := fun (a : Fin 3 → H) (p : E) (i : Fin 4) (j : Fin 3) =>
      (⟨0, a 0 p i j, a 1 p i j, a 2 p i j⟩ : Q₀)
      ∀ (F : U → V₀) (Rot : (Fin 4 → X) × V₀ → V₀) (A₀ : Set U) (δ : ℝ),
        Continuous F → Continuous Rot → (∀ b ∈ A₀, ‖b‖ ≤ δ) →
        (∀ (b : ℕ → U) (y : V₀), (∀ n, b n ∈ A₀) → Tendsto (fun n => F (b n)) atTop (𝓝 y) →
          ∃ z ∈ A₀, Tendsto b atTop (𝓝 z) ∧ F z = y) →
        ∀ ℛ : Set (U × U × G₀), IsClosed ℛ →
        (∀ a b x, (a,b,x) ∈ ℛ → b ∈ A₀ ∧
          F b = Rot ((fun i => (x i).1), F a) ∧
          (∀ i, x i ∈ S₀ ∧ ‖(x i).1‖ ≤ 1) ∧
          (∀ i, a i ∈ Z₀ ∧ b i ∈ Z₀) ∧
          (∀ᵐ p ∂μ, ∀ j : Fin 3, dx x p j = val x p * A a p 0 j - A b p 0 j * val x p)) →
        (∀ (a b : ℕ → U) (x : ℕ → G₀) (l : U), (∀ n, (a n,b n,x n) ∈ ℛ) →
          Tendsto a atTop (𝓝 l) →
          ∃ (φ : ℕ → ℕ) (z : U) (w : G₀), StrictMono φ ∧
            Tendsto (b ∘ φ) atTop (𝓝 z) ∧ Tendsto (x ∘ φ) atTop (𝓝 w) ∧ (l,z,w) ∈ ℛ) ∧
        IsClosed (Prod.fst '' ℛ) ∧
        ∀ K₀ : Set U, IsCompact K₀ → IsCompact (ℛ ∩ Prod.fst ⁻¹' K₀) := by
  intro E e d grad V jet B μ H K P X S Z ext W hW hWclosure L hL hMean
    S₀ Z₀ V₀ U Y₀ G₀ Q₀ quat val slot dx A F Rot A₀ δ hF hRot hδ hRecover
    ℛ hClosed hRelation
  let _ : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨J, _, M, _, hJ, hM, _, _, hMStable, hRows⟩ :=
    the_true_mean_and_compact_primitive_lift_the_actual_gauge_equations_to_strong_closed_second_jet_limits
      W hW hWclosure L hL hMean
  have hClosure : (W.topologicalClosure : Set H) = Z₀ := hWclosure
  have hClosureSub : (W.topologicalClosure : Set H) ⊆ Z₀ := hClosure.le
  have hGaugeDerivative (q : Y₀) (hq : q ∈ S₀) : q.2 ∈ W.topologicalClosure := by
    change q.2 ∈ (W.topologicalClosure : Set H)
    rw [hClosure]
    exact (the_actual_closed_scalar_pair_has_the_same_weak_gradient_and_equal_continuous_values_force_equal_jets
      q hq q hq).1
  have hMulDerivative (q : Y₀) (hq : q ∈ S₀) (w : H) (hw : w ∈ W.topologicalClosure) :
      M q w ∈ W.topologicalClosure := by
    change M q w ∈ (W.topologicalClosure : Set H)
    rw [hClosure]
    exact (hMStable q hq w (hClosureSub hw)).1
  obtain ⟨D, _, _, hDerivativeRows⟩ :=
    the_free_closed_first_jet_gauge_equation_has_the_same_continuous_linear_coefficient_rows
      S₀ W.topologicalClosure M hGaugeDerivative hMulDerivative hClosureSub J
      (fun w hw => hJ w (hClosureSub hw)) hM
  refine common_uniform_gauge_compactness_and_strong_curvature_recovery_make_the_bounded_relation_proper
    X H V₀ S₀ Z₀ M hRows D F Rot A₀ δ hF hRot hδ hRecover ℛ hClosed ?_
  intro a b x hx
  obtain ⟨hb, hRotEq, hGauge, hInput, hWeak⟩ := hRelation a b x hx
  have ha' (j : Fin 3) : a j ∈ W.topologicalClosure := by
    change a j ∈ (W.topologicalClosure : Set H)
    rw [hClosure]
    exact (hInput j).1
  have hb' (j : Fin 3) : b j ∈ W.topologicalClosure := by
    change b j ∈ (W.topologicalClosure : Set H)
    rw [hClosure]
    exact (hInput j).2
  obtain ⟨hCoefficients, hEquiv⟩ := hDerivativeRows a b ha' hb'
  have hRowEq := (hEquiv x (fun i => (hGauge i).1)).mp hWeak
  exact ⟨hb, hRotEq, hGauge, fun i j => hClosureSub (hCoefficients i j), hRowEq⟩

end KnotHolonomy.ProofExecution20261113.TheActualIntertwiningAndCurvatureEquationsCloseTheProjectionOfEveryClosedBoundedGaugeFamily
