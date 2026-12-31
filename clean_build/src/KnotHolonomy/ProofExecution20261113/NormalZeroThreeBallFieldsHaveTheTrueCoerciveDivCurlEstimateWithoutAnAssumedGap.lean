import KnotHolonomy.ProofExecution20261113.TheActualThreeBallWeitzenbockFieldHasItsSignedDivergenceAndBoundarySquare
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux
import KnotHolonomy.ProofExecution20261113.ThreeBallBoundarySquaresHaveTheirActualVolumeIdentityAndCoerciveBound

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
open KnotHolonomy.ProofExecution20261113.TheActualThreeBallWeitzenbockFieldHasItsSignedDivergenceAndBoundarySquare
open KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux
open KnotHolonomy.ProofExecution20261113.ThreeBallBoundarySquaresHaveTheirActualVolumeIdentityAndCoerciveBound

namespace KnotHolonomy.ProofExecution20261113.NormalZeroThreeBallFieldsHaveTheTrueCoerciveDivCurlEstimateWithoutAnAssumedGap

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i (1 : ℝ)
private abbrev ball := Metric.ball (0 : Space) 1

private def divergence (a : Space → Space) (p : Space) : ℝ :=
  ∑ i : Fin 3, ⟪axis i, fderiv ℝ a p (axis i)⟫_ℝ

private def gradientSquare (a : Space → Space) (p : Space) : ℝ :=
  ∑ i : Fin 3, ‖fderiv ℝ a p (axis i)‖ ^ 2

private def divCurlEnergy (a : Space → Space) (p : Space) : ℝ :=
  (divergence a p)^2 + (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
    (⟪axis j, fderiv ℝ a p (axis i)⟫_ℝ -
      ⟪axis i, fderiv ℝ a p (axis j)⟫_ℝ)^2

private def flux (a : Space → Space) (p : Space) : Space :=
  divergence a p • a p - fderiv ℝ a p (a p)

private theorem integrable_ball {f : Space → ℝ} (hf : Continuous f) :
    IntegrableOn f ball :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
    Metric.ball_subset_closedBall

theorem the_absolute_boundary_on_the_true_three_ball_controls_the_full_first_jet_by_div_and_curl :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let B := Metric.ball (0 : E) 1
    let grad := fun (a : E → E) (p : E) =>
      ∑ i, ‖fderiv ℝ a p (e i)‖ ^ 2
    let d := fun (a : E → E) (p : E) (i j : Fin 3) =>
      ⟪e j, fderiv ℝ a p (e i)⟫_ℝ - ⟪e i, fderiv ℝ a p (e j)⟫_ℝ
    let energy := fun (a : E → E) (p : E) =>
      (div a p)^2 + (1 / 2 : ℝ) * ∑ i, ∑ j, (d a p i j)^2
    ∀ a : E → E, ContDiff ℝ 2 a → (∀ p, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0) →
    let G := fun p => div a p • a p - fderiv ℝ a p (a p)
    (∫ p in B, energy a p) = (∫ p in B, grad a p) + (∫ p in B, div G p) ∧
      (0 ≤ ∫ p in B, div G p) ∧
      (∫ p in B, grad a p) ≤ (∫ p in B, energy a p) ∧
      2 * (∫ p in B, ‖a p‖ ^ 2) ≤ (∫ p in B, energy a p) ∧
      (∫ p in B, ‖a p‖ ^ 2 + grad a p) ≤ (3 / 2 : ℝ) * (∫ p in B, energy a p) := by
  change ∀ a : Space → Space, ContDiff ℝ 2 a →
    (∀ p : Space, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0) →
    (∫ p in ball, divCurlEnergy a p) =
      (∫ p in ball, gradientSquare a p) + (∫ p in ball, divergence (flux a) p) ∧
    (0 ≤ ∫ p in ball, divergence (flux a) p) ∧
    (∫ p in ball, gradientSquare a p) ≤ (∫ p in ball, divCurlEnergy a p) ∧
    2 * (∫ p in ball, ‖a p‖ ^ 2) ≤ (∫ p in ball, divCurlEnergy a p) ∧
    (∫ p in ball, ‖a p‖ ^ 2 + gradientSquare a p) ≤
      (3 / 2 : ℝ) * (∫ p in ball, divCurlEnergy a p)
  intro a ha htan
  have hM : ContDiff ℝ 1 (flux a) ∧
      (∀ p, divergence (flux a) p = divCurlEnergy a p - gradientSquare a p) ∧
      (∀ p, ‖p‖ = 1 → ⟪p, flux a p⟫_ℝ = ‖a p‖ ^ 2) ∧
      (∀ p ∈ ball, ‖fderiv ℝ a p p‖ ^ 2 ≤ gradientSquare a p) :=
    the_actual_three_ball_weitzenboeck_flux_has_the_exact_signed_square_and_radial_bound
      a ha htan
  obtain ⟨hG, hpoint, hboundary, hradial⟩ := hM
  have ha₁ : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hN : 0 ≤ (∫ p in ball, divergence (flux a) p) ∧
      (∫ p in ball, divergence (flux a) p) =
        ∫ p in ball, (3 * ‖a p‖ ^ 2 + 2 * ⟪a p, fderiv ℝ a p p⟫_ℝ) ∧
      2 * (∫ p in ball, ‖a p‖ ^ 2) ≤
        (∫ p in ball, divergence (flux a) p) + (∫ p in ball, ‖fderiv ℝ a p p‖ ^ 2) :=
    the_true_boundary_square_flux_has_its_volume_identity_and_controls_the_interior_l2_norm
      a (flux a) ha₁ hG hboundary
  have hgrad : IntegrableOn (gradientSquare a) ball := by
    apply integrable_ball
    unfold gradientSquare
    exact continuous_finsetSum _ (fun i _ =>
      (((ha₁.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2))
  have hflux : IntegrableOn (divergence (flux a)) ball := by
    apply integrable_ball
    unfold divergence
    exact continuous_finsetSum _ (fun i _ => continuous_const.inner
      ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hmass : IntegrableOn (fun p => ‖a p‖ ^ 2) ball :=
    integrable_ball (ha.continuous.norm.pow 2)
  have hrad : IntegrableOn (fun p => ‖fderiv ℝ a p p‖ ^ 2) ball :=
    integrable_ball (((ha₁.continuous_fderiv one_ne_zero).clm_apply continuous_id).norm.pow 2)
  have henergy : divCurlEnergy a = fun p => gradientSquare a p + divergence (flux a) p := by
    funext p
    linarith [hpoint p]
  have hidentity : (∫ p in ball, divCurlEnergy a p) =
      (∫ p in ball, gradientSquare a p) + (∫ p in ball, divergence (flux a) p) := by
    rw [henergy, integral_add hgrad hflux]
  have hradle : (∫ p in ball, ‖fderiv ℝ a p p‖ ^ 2) ≤ (∫ p in ball, gradientSquare a p) := by
    exact integral_mono_ae hrad hgrad
      ((ae_restrict_mem measurableSet_ball).mono hradial)
  have hgradle : (∫ p in ball, gradientSquare a p) ≤ (∫ p in ball, divCurlEnergy a p) := by
    linarith [hidentity, hN.1]
  have hmassle : 2 * (∫ p in ball, ‖a p‖ ^ 2) ≤ (∫ p in ball, divCurlEnergy a p) := by
    linarith [hidentity, hN.2.2, hradle]
  refine ⟨hidentity, hN.1, hgradle, hmassle, ?_⟩
  rw [integral_add hmass hgrad]
  linarith

end KnotHolonomy.ProofExecution20261113.NormalZeroThreeBallFieldsHaveTheTrueCoerciveDivCurlEstimateWithoutAnAssumedGap
