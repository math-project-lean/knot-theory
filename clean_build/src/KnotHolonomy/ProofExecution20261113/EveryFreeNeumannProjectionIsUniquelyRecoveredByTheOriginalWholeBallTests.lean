import KnotHolonomy.ProofExecution20261113.SmoothBallTestsDetectTheWholeExactComponentOfTheFreeWeakNeumannProjection
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.ReplacingOneCompactSmoothingKernelControlsTheValueAndAllFirstDerivatives
import KnotHolonomy.ProofExecution20261113.AUniformPolynomialKernelHasPolynomialConvolutionsWithAllCompactDensities
import KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
import KnotHolonomy.ProofExecution20261113.TheActualFiniteFiltrationContainsEverySmoothedPolynomialTestOnTheThreeBall
import KnotHolonomy.ProofExecution20261113.TheOriginalFiniteFiltrationIsDenseOnTheClosedThreeBallInTheTrueFirstJetNorm
import KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot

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
open KnotHolonomy.ProofExecution20261113.SmoothBallTestsDetectTheWholeExactComponentOfTheFreeWeakNeumannProjection
open KnotHolonomy.ProofExecution20261113.ReplacingOneCompactSmoothingKernelControlsTheValueAndAllFirstDerivatives
open KnotHolonomy.ProofExecution20261113.AUniformPolynomialKernelHasPolynomialConvolutionsWithAllCompactDensities
open KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
open KnotHolonomy.ProofExecution20261113.TheActualFiniteFiltrationContainsEverySmoothedPolynomialTestOnTheThreeBall
open KnotHolonomy.ProofExecution20261113.TheOriginalFiniteFiltrationIsDenseOnTheClosedThreeBallInTheTrueFirstJetNorm
open KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot

namespace KnotHolonomy.ProofExecution20261113.EveryFreeNeumannProjectionIsUniquelyRecoveredByTheOriginalWholeBallTests

universe u

theorem the_original_polynomial_approximation_and_closed_jet_faithfulness_give_all_neumann_equivalences :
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
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let A := {z : H | ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (⇑z =ᵐ[μ] jet (grad u))}
    ∀ (W G : Submodule ℝ H) (R : H →L[ℝ] H),
      closure (W : Set H) = closure Z → G ≤ W → (G : Set H) ⊆ A →
      Set.range R = closure (G : Set H) →
      (∀ z ∈ closure (W : Set H), ∀ u : E → ℝ, ContDiff ℝ ∞ u →
        (∫ p, fderiv ℝ u p (z p 0 - (R z) p 0) ∂μ) = 0) →
      (∀ z ∈ closure (W : Set H), ∀ w ∈ closure (G : Set H),
        R z = w ↔ ∀ f : E → ℝ, ContDiff ℝ ∞ f →
          (∫ p, fderiv ℝ f p (z p 0 - w p 0) ∂μ) = 0) ∧
      (∀ z ∈ closure (W : Set H), R z = 0 ↔
        ∀ f : E → ℝ, ContDiff ℝ ∞ f → (∫ p, fderiv ℝ f p (z p 0) ∂μ) = 0) ∧
      ∀ z ∈ closure (W : Set H), ∀ f : E → ℝ, ContDiff ℝ 1 f →
        (∫ p, fderiv ℝ f p (z p 0 - (R z) p 0) ∂μ) = 0 := by
  refine the_weak_neumann_equation_identifies_the_entire_gradient_jet_on_the_free_closed_space
    ?_ ?_
  · intro f hf ε hε
    obtain ⟨n, g, hg, _, hClose⟩ :=
      the_exact_three_ball_polynomial_filtration_approximates_each_scalar_value_and_frechet_derivative_uniformly
        f hf ε hε
    have hSmooth :=
      (the_three_space_polynomial_filtration_contains_every_polynomial_and_lowers_degree_under_derivatives
        0).2.2.2.1 n g hg
    exact ⟨g, hSmooth, fun p hp => (hClose p hp).2⟩
  · intro z hz hSlot
    refine (the_true_compactly_supported_weak_derivative_recovers_every_free_first_jet_from_its_value
      z hz 0 ?_).2.mpr ?_
    · apply subset_closure
      refine ⟨fun _ => 0, contDiff_const, ?_⟩
      filter_upwards [Lp.coeFn_zero (PiLp 2 (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3))) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (Metric.ball 0 1))] with p hp
      change (0 : Lp (PiLp 2 (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3))) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (Metric.ball 0 1))) p = _
      rw [hp]
      apply PiLp.ext
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · rfl
      · change 0 = fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) =>
          (0 : EuclideanSpace ℝ (Fin 3))) p (EuclideanSpace.single i (1 : ℝ))
        simp
    · filter_upwards [hSlot,
        Lp.coeFn_zero (PiLp 2 (fun _ : Fin 4 => EuclideanSpace ℝ (Fin 3))) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (Metric.ball 0 1))]
        with p hp h0
      rw [hp, h0, Pi.zero_apply, PiLp.zero_apply]
end KnotHolonomy.ProofExecution20261113.EveryFreeNeumannProjectionIsUniquelyRecoveredByTheOriginalWholeBallTests
