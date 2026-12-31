import KnotHolonomy.ProofExecution20261113.FiniteSmoothTrialGradientsHaveTheirExactThreeBallNeumannProjection
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
import KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannResidualHasBothFluxTestsInTheSameTrialSpace
import KnotHolonomy.ProofExecution20261113.APositiveBoundaryFluxPointSupportsAnActualPositiveInteriorDivergenceMinorant
import KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux
import KnotHolonomy.ProofExecution20261113.TwoTruePolynomialGalerkinTestsForceBothDivergenceAndTheNormalComponentToVanish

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
open KnotHolonomy.ProofExecution20261113.FiniteSmoothTrialGradientsHaveTheirExactThreeBallNeumannProjection
open KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
open KnotHolonomy.ProofExecution20261113.TheActualPolynomialNeumannResidualHasBothFluxTestsInTheSameTrialSpace
open KnotHolonomy.ProofExecution20261113.APositiveBoundaryFluxPointSupportsAnActualPositiveInteriorDivergenceMinorant
open KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux
open KnotHolonomy.ProofExecution20261113.TwoTruePolynomialGalerkinTestsForceBothDivergenceAndTheNormalComponentToVanish

namespace KnotHolonomy.ProofExecution20261113.PolynomialThreeBallNeumannProjectionRecoversTheOriginalDivergenceAndNormalTrace

universe u

theorem the_true_three_ball_polynomial_projection_solves_both_neumann_conditions_at_every_degree :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let B := Metric.ball (0 : E) 1
    let P : ℕ → Submodule ℝ (E → ℝ) :=
      Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
        (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    ∀ (n : ℕ) (b : E → E), (∀ i, (fun p => b p i) ∈ P (n+1)) →
    let W := P (n+2)
    ∃ f ∈ W, let a := fun p => b p - grad f p
    (∀ i, (fun p => a p i) ∈ P (n+1)) ∧ ContDiff ℝ ∞ a ∧
    (∀ p ∈ Metric.closedBall (0 : E) 1, div a p = 0) ∧
    (∀ p, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0) ∧
    (∀ v ∈ W, (∫ p in B, fderiv ℝ v p (a p)) = 0) ∧
    ((∫ p in B, ‖b p‖^2) =
      (∫ p in B, ‖a p‖^2) + (∫ p in B, ‖grad f p‖^2)) ∧
    (∀ v ∈ W, (∫ p in B, ‖b p - grad v p‖^2) =
      (∫ p in B, ‖a p‖^2) + (∫ p in B, ‖grad f p - grad v p‖^2)) ∧
    (∀ v ∈ W, (∀ w ∈ W, (∫ p in B, fderiv ℝ w p (b p - grad v p)) = 0) →
      ∀ p ∈ Metric.closedBall (0 : E) 1, grad v p = grad f p) := by
  intro E e div B P d grad n b hb W
  obtain ⟨hFinite, hSmooth, hTests⟩ :=
    the_true_residual_keeps_both_neumann_tests_in_the_same_finite_degree_trial_space n
  obtain ⟨_, _, _, hSmoothAll, _⟩ :=
    the_three_space_polynomial_filtration_contains_every_polynomial_and_lowers_degree_under_derivatives
      (n + 1)
  have hb_cont : Continuous b :=
    ((contDiff_piLp 2).2 (fun i => hSmoothAll (n + 1) _ (hb i))).continuous
  obtain ⟨f, hf, hOrth, hEnergy, hTrialEnergy, hUnique⟩ :=
    finite_smooth_gradient_spaces_have_the_actual_orthogonal_projection_and_unique_gradient_values
      W hFinite hSmooth b hb_cont
  obtain ⟨hDegree, haSmooth, _, hInteriorTest, hNormalTest⟩ := hTests b hb f hf
  let a : E → E := fun p => b p - grad f p
  have haTwo : ContDiff ℝ 2 a := haSmooth.of_le (by norm_num)
  obtain ⟨hDiv, hNormal⟩ :=
    the_two_actual_degree_preserving_tests_force_both_the_interior_equation_and_the_neumann_condition
      a haTwo (hOrth _ hInteriorTest) (hOrth _ hNormalTest)
  exact ⟨f, hf, hDegree, haSmooth, hDiv, hNormal, hOrth, hEnergy, hTrialEnergy, hUnique⟩

end KnotHolonomy.ProofExecution20261113.PolynomialThreeBallNeumannProjectionRecoversTheOriginalDivergenceAndNormalTrace
