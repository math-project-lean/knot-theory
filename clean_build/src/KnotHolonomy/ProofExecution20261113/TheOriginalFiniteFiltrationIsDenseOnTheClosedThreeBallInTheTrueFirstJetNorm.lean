import KnotHolonomy.ProofExecution20261113.ReplacingOneCompactSmoothingKernelControlsTheValueAndAllFirstDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.AUniformPolynomialKernelHasPolynomialConvolutionsWithAllCompactDensities
import KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
import KnotHolonomy.ProofExecution20261113.TheActualFiniteFiltrationContainsEverySmoothedPolynomialTestOnTheThreeBall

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
open KnotHolonomy.ProofExecution20261113.ReplacingOneCompactSmoothingKernelControlsTheValueAndAllFirstDerivatives
open KnotHolonomy.ProofExecution20261113.AUniformPolynomialKernelHasPolynomialConvolutionsWithAllCompactDensities
open KnotHolonomy.ProofExecution20261113.TheActualThreeSpaceCoordinateFiltrationIsFiniteSmoothAndClosedUnderDegreeLowering
open KnotHolonomy.ProofExecution20261113.TheActualFiniteFiltrationContainsEverySmoothedPolynomialTestOnTheThreeBall

namespace KnotHolonomy.ProofExecution20261113.TheOriginalFiniteFiltrationIsDenseOnTheClosedThreeBallInTheTrueFirstJetNorm

universe u


private abbrev Space := EuclideanSpace ℝ (Fin 3)

private def exteriorCutoff : ContDiffBump (0 : Space) where
  rIn := 2
  rOut := 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem cutOff_firstJet {f : Space → ℝ}
    (hf : ContDiff ℝ 1 f) :
    let F := fun x : Space => exteriorCutoff x * f x
    ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
      ∀ x ∈ Metric.closedBall (0 : Space) 1,
        F x = f x ∧ fderiv ℝ F x = fderiv ℝ f x := by
  dsimp only
  refine ⟨exteriorCutoff.contDiff.mul hf, exteriorCutoff.hasCompactSupport.mul_right, ?_⟩
  intro x hx
  have hx' : x ∈ Metric.ball (0 : Space) exteriorCutoff.rIn := by
    apply Metric.mem_ball.mpr
    have h := Metric.mem_closedBall.mp hx
    change dist x (0 : Space) < (2 : ℝ)
    linarith
  have hcut := exteriorCutoff.eventuallyEq_one_of_mem_ball hx'
  have hev : (fun y : Space => exteriorCutoff y * f y) =ᶠ[𝓝 x] f := by
    filter_upwards [hcut] with y hy
    change exteriorCutoff y = (1 : ℝ) at hy
    rw [hy, one_mul]
  exact ⟨hev.eq_of_nhds, hev.fderiv_eq⟩

theorem the_exact_three_ball_polynomial_filtration_approximates_each_scalar_value_and_frechet_derivative_uniformly :
  let E := EuclideanSpace ℝ (Fin 3)
    let P : ℕ → Submodule ℝ (E → ℝ) :=
      Nat.rec (motive := fun _ => Submodule ℝ (E → ℝ)) (Submodule.span ℝ ({1} : Set (E → ℝ)))
        (fun _ W => W ⊔ ⨆ i : Fin 3, W.map (LinearMap.mul ℝ (E → ℝ) (fun x : E => x i)))
    ∀ f : E → ℝ, ContDiff ℝ 1 f → ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (g : E → ℝ), g ∈ P n ∧ ContDiff ℝ 1 g ∧
    ∀ x ∈ Metric.closedBall (0 : E) 1, ‖g x - f x‖ < ε ∧
        ‖fderiv ℝ g x - fderiv ℝ f x‖ < ε := by
  dsimp only
  intro f hf ε hε
  let F : Space → ℝ := fun x => exteriorCutoff x * f x
  obtain ⟨hF, hFc, hjet⟩ := cutOff_firstJet hf
  obtain ⟨K, k, δ, hK, hk, hδ, happ⟩ :=
    one_uniform_neighborhood_of_a_smoothing_kernel_approximates_a_compact_density_and_its_true_derivative
      F hF hFc ε hε
  obtain ⟨q, _, hq, hqk, hqFiltration⟩ :=
    one_uniform_polynomial_kernel_sends_every_compact_density_to_the_actual_degree_filtration
      K hK k hk δ hδ
  obtain ⟨n, hn⟩ := hqFiltration F hF.continuous hFc
  obtain ⟨hg, happrox⟩ := happ q hq hqk
  refine ⟨n, (fun x : Space => ∫ y : Space, q y * F (x - y)), hn, hg, ?_⟩
  intro x hx
  obtain ⟨hvalue, hderiv⟩ := hjet x hx
  change F x = f x at hvalue
  change fderiv ℝ F x = fderiv ℝ f x at hderiv
  simpa only [hvalue, hderiv] using happrox x hx

end KnotHolonomy.ProofExecution20261113.TheOriginalFiniteFiltrationIsDenseOnTheClosedThreeBallInTheTrueFirstJetNorm
