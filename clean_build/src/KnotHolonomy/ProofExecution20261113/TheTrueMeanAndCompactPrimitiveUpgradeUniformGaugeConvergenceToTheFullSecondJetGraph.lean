import KnotHolonomy.ProofExecution20261113.FourBoundedGaugeRowsHaveOneUniformSubsequenceAndAStrongLimitWheneverTheCoefficientsConverge
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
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

namespace KnotHolonomy.ProofExecution20261113.TheTrueMeanAndCompactPrimitiveUpgradeUniformGaugeConvergenceToTheFullSecondJetGraph

universe u

theorem the_true_mean_and_compact_primitive_lift_the_actual_gauge_equations_to_strong_closed_second_jet_limits :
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
    let A := {z : H | ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (⇑z =ᵐ[μ] jet (grad u))}
    let X := C(↥K, ℝ)
    let S := {q : X × H | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
      (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    letI : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
    let cross := fun (g b : E) => (WithLp.toLp 2
      (Fin.cases (motive := fun _ : Fin 4 => E) 0 (fun i => g i • b)) : V)
    ∀ W : Submodule ℝ H, (W : Set H) ⊆ Z → closure (W : Set H) = closure Z →
      ∀ L : H →L[ℝ] X, IsCompact (closure (L '' Metric.closedBall (0 : H) 1)) →
      (∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ z : H, (⇑z =ᵐ[μ] jet (grad u)) →
        ∀ x : ↥K, L z x = P u x.val) →
      let S₀ := closure S
      let Z₀ := closure Z
      ∃ (J : H →L[ℝ] Lp E 6 μ) (c : ℝ) (M : X × H →L[ℝ] H →L[ℝ] H), 0 < c ∧
      (∀ z ∈ Z₀, ⇑(J z) =ᵐ[μ] fun p => z p 0) ∧
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) ∧
      (∀ (u : X) (z w : H), ‖M (u,z) w‖ ≤
        (‖u‖ + c * ‖J z‖ * ‖J‖) * ‖w‖) ∧
      (∀ (a : ℝ) (w : H), M (ContinuousMap.const ↥K a, 0) w = a • w) ∧
      (∀ q ∈ S₀, ∀ w ∈ Z₀, M q w ∈ Z₀ ∧
        (⇑(J (M q w)) =ᵐ[μ] fun p => ext q.1 p • J w p)) ∧
      let row := fun (B₀ : ℝ) (u : Fin 4 → X × H) (a : Fin 4 → Fin 4 → H) =>
        (∀ i, u i ∈ S₀ ∧ ‖(u i).1‖ ≤ 1) ∧ (∀ i j, a i j ∈ Z₀ ∧ ‖a i j‖ ≤ B₀) ∧
        ∀ i, (u i).2 = ∑ j, M (u j) (a i j)
      ∀ B₀ : ℝ, 0 ≤ B₀ →
      ∀ (u : ℕ → Fin 4 → X × H) (a : ℕ → Fin 4 → Fin 4 → H),
        (∀ n, row B₀ (u n) (a n)) →
        ∃ (φ : ℕ → ℕ) (v : Fin 4 → X), StrictMono φ ∧
          Tendsto (fun n i => (u (φ n) i).1) atTop (𝓝 v) ∧
          ∀ (ψ : ℕ → ℕ) (b : Fin 4 → Fin 4 → H), StrictMono ψ →
            Tendsto (fun n => a (φ (ψ n))) atTop (𝓝 b) →
            ∃ w : Fin 4 → X × H, Tendsto (fun n => u (φ (ψ n))) atTop (𝓝 w) ∧
              (∀ i, (w i).1 = v i) ∧ row B₀ w b := by
  intro E e d grad V jet B μ H K P A X S Z ext cross W hW hZ L hCompact hL S₀ Z₀
  let _ : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨m, _, _, _, _, hMean, _⟩ :=
    the_normalized_continuous_primitive_and_the_true_ball_mean_determine_the_entire_completed_second_jet L hL
  have hDecompose : ∀ q ∈ S₀, q.1 = L q.2 + ContinuousMap.const ↥K (m q.1) := by
    intro q hq
    have hGraph : q.2 ∈ closure A ∧ q.1 = L q.2 + ContinuousMap.const ↥K (m q.1) :=
      (hMean q).mp hq
    exact hGraph.2
  obtain ⟨J, c, M, hc, hRead, hApply, hBound, hConst, hMul, _, hEst⟩ :=
    the_actual_free_ball_leibniz_operator_controls_gauge_rows_and_their_differences_without_a_smallness_hypothesis
      W hW hZ
  refine ⟨J, c, M, hc, hRead, hApply, hBound, hConst, hMul, ?_⟩
  exact the_compact_value_projection_and_row_modulus_give_one_subsequence_and_each_strong_closed_graph_limit
    X H (Lp E 6 μ) S₀ Z₀ J c M hc isClosed_closure isClosed_closure
    L m (ContinuousMap.const ↥K) ContinuousMap.continuous_const' hCompact hDecompose hEst

end KnotHolonomy.ProofExecution20261113.TheTrueMeanAndCompactPrimitiveUpgradeUniformGaugeConvergenceToTheFullSecondJetGraph
