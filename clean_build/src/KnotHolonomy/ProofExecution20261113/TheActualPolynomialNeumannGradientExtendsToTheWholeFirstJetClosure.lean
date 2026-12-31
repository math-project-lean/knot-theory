import KnotHolonomy.ProofExecution20261113.AQuantitativeLinearGraphWithReproductionGivesAProjectionOnItsHilbertCompletion
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheTrueNormalResidualMakesTheNeumannGradientLinearAndFixesEveryGradient
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
import KnotHolonomy.ProofExecution20261113.TheExactGradientSplittingGivesFullThreeBallNeumannFirstJetBounds
import KnotHolonomy.ProofExecution20261113.FiniteSmoothTrialGradientsHaveTheirExactThreeBallNeumannProjection
import KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
import KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannResidualHasBothFluxTestsInTheSameTrialSpace
import KnotHolonomy.ProofExecution20261113.APositiveBoundaryFluxPointSupportsAnActualPositiveInteriorDivergenceMinorant
import KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux
import KnotHolonomy.ProofExecution20261113.TwoTruePolynomialGalerkinTestsForceBothDivergenceAndTheNormalComponentToVanish
import KnotHolonomy.ProofExecution20261113.PolynomialThreeBallNeumannProjectionRecoversTheOriginalDivergenceAndNormalTrace
import KnotHolonomy.ProofExecution20261113.TheActualThreeBallWeitzenbockFieldHasItsSignedDivergenceAndBoundarySquare
import KnotHolonomy.ProofExecution20261113.ThreeBallBoundarySquaresHaveTheirActualVolumeIdentityAndCoerciveBound
import KnotHolonomy.ProofExecution20261113.NormalZeroThreeBallFieldsHaveTheTrueCoerciveDivCurlEstimateWithoutAnAssumedGap
import KnotHolonomy.ProofExecution20261113.OnePolynomialNeumannChoiceHasUniformDifferenceEstimatesAcrossAllDegrees
import KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannMapAndItsComplementAreUniformlyLipschitzInTheOriginalJetSpace
import KnotHolonomy.ProofExecution20261113.ThePolynomialJetPairsGiveAnActualLinearProjectionGraphStableAtEveryDegree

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
open KnotHolonomy.ProofExecution20261113.AQuantitativeLinearGraphWithReproductionGivesAProjectionOnItsHilbertCompletion
open KnotHolonomy.ProofExecution20261113.TheTrueNormalResidualMakesTheNeumannGradientLinearAndFixesEveryGradient
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
open KnotHolonomy.ProofExecution20261113.TheExactGradientSplittingGivesFullThreeBallNeumannFirstJetBounds
open KnotHolonomy.ProofExecution20261113.FiniteSmoothTrialGradientsHaveTheirExactThreeBallNeumannProjection
open KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
open KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannResidualHasBothFluxTestsInTheSameTrialSpace
open KnotHolonomy.ProofExecution20261113.APositiveBoundaryFluxPointSupportsAnActualPositiveInteriorDivergenceMinorant
open KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux
open KnotHolonomy.ProofExecution20261113.TwoTruePolynomialGalerkinTestsForceBothDivergenceAndTheNormalComponentToVanish
open KnotHolonomy.ProofExecution20261113.PolynomialThreeBallNeumannProjectionRecoversTheOriginalDivergenceAndNormalTrace
open KnotHolonomy.ProofExecution20261113.TheActualThreeBallWeitzenbockFieldHasItsSignedDivergenceAndBoundarySquare
open KnotHolonomy.ProofExecution20261113.ThreeBallBoundarySquaresHaveTheirActualVolumeIdentityAndCoerciveBound
open KnotHolonomy.ProofExecution20261113.NormalZeroThreeBallFieldsHaveTheTrueCoerciveDivCurlEstimateWithoutAnAssumedGap
open KnotHolonomy.ProofExecution20261113.OnePolynomialNeumannChoiceHasUniformDifferenceEstimatesAcrossAllDegrees
open KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannMapAndItsComplementAreUniformlyLipschitzInTheOriginalJetSpace
open KnotHolonomy.ProofExecution20261113.ThePolynomialJetPairsGiveAnActualLinearProjectionGraphStableAtEveryDegree

namespace KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannGradientExtendsToTheWholeFirstJetClosure

universe u

theorem the_actual_polynomial_neumann_projection_extends_with_both_bounds_and_the_same_jet_representatives :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let B := Metric.ball (0 : E) 1
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let P : ℕ → Submodule ℝ (E → ℝ) :=
      Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
        (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
    let S := {b : E → E | ∃ n : ℕ, ∀ i, (fun p => b p i) ∈ P (n+1)}
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    ∃ (T : ↥S → (E → ℝ)) (U L : ↥S → H) (R : H →L[ℝ] H),
      (∀ b : ↥S, let f := T b
        let a := fun p => b.val p - grad f p
        ContDiff ℝ ∞ b.val ∧ ContDiff ℝ ∞ f ∧ (∃ n, f ∈ P n) ∧
        ContDiff ℝ ∞ (grad f) ∧ ContDiff ℝ ∞ a ∧
        (∀ p ∈ Metric.closedBall (0 : E) 1, div a p = 0) ∧
        (∀ p : E, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0) ∧
        (⇑(U b) =ᵐ[μ] jet b.val) ∧ (⇑(L b) =ᵐ[μ] jet (grad f))) ∧
      (∀ b c : ↥S, ‖L b - L c‖ ≤ Real.sqrt 6 * ‖U b - U c‖ ∧
        ‖(U b - L b) - (U c - L c)‖ ≤ Real.sqrt 2 * ‖U b - U c‖) ∧
      (∀ b c : ↥S, ∀ t : ℝ, ∃ d : ↥S, d.val = (fun p => b.val p + t • c.val p) ∧
        U d = U b + t • U c ∧ L d = L b + t • L c) ∧
      (∀ b : ↥S, ∃ c : ↥S, c.val = grad (T b) ∧ U c = L b ∧ L c = L b) ∧
      (∀ b : ↥S, ∀ u : E → ℝ, ContDiff ℝ ∞ u →
        (∫ p in B, fderiv ℝ u p (b.val p - grad (T b) p)) = 0) ∧
      ‖R‖ ≤ Real.sqrt 6 ∧
      (∀ b, R (U b) = L b) ∧
      (∀ x, R (R x) = R x) ∧
      Set.range R = closure (Set.range L) ∧
      (∀ x ∈ closure (Set.range U), ‖x - R x‖ ≤ Real.sqrt 2 * ‖x‖ ∧
        x - R x ∈ closure (Set.range U)) := by
  dsimp only
  obtain ⟨T, U, L, hRep, hBound, hCombine, hReproduce, hOrthogonal⟩ :=
    the_actual_polynomial_jet_assignment_is_closed_under_linear_combinations_and_reproduces_its_image
  obtain ⟨R, hNorm, hGraph, hIdem, hRange, hResidual⟩ :=
    a_quantitative_linear_graph_reproducing_its_values_extends_to_a_bounded_idempotent_with_exact_range
      _ _
      (by
        refine ⟨⟨fun _ => 0, ⟨0, ?_⟩⟩⟩
        intro i
        have zeroCoordinate :
            (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : EuclideanSpace ℝ (Fin 3)) i) = 0 := by
          funext p
          rw [PiLp.zero_apply, Pi.zero_apply]
        change (fun _ => (0 : EuclideanSpace ℝ (Fin 3)) i) ∈ _
        rw [zeroCoordinate]
        exact Submodule.zero_mem _)
      U L
      (fun b c t => by
        obtain ⟨d, _, hU, hL⟩ := hCombine b c t
        exact ⟨d, hU, hL⟩)
      (fun b => by
        obtain ⟨c, _, hU, hL⟩ := hReproduce b
        exact ⟨c, hU, hL⟩)
      hBound
  exact ⟨T, U, L, R, hRep, hBound, hCombine, hReproduce, hOrthogonal,
    hNorm, hGraph, hIdem, hRange, hResidual⟩

end KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannGradientExtendsToTheWholeFirstJetClosure
