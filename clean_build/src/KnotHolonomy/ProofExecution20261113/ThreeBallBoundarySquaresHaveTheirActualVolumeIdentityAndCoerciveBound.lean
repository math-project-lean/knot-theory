import KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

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
open KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux

namespace KnotHolonomy.ProofExecution20261113.ThreeBallBoundarySquaresHaveTheirActualVolumeIdentityAndCoerciveBound

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i 1
private abbrev ball : Set Space := Metric.ball 0 1
private def divergence (G : Space → Space) (p : Space) : ℝ :=
  ∑ i : Fin 3, ⟪axis i, fderiv ℝ G p (axis i)⟫_ℝ
private def radialSquare (a : Space → Space) (p : Space) : Space := ‖a p‖ ^ 2 • p

private theorem integrable_ball {f : Space → ℝ} (hf : Continuous f) :
    IntegrableOn f ball :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
    Metric.ball_subset_closedBall

private theorem radial_divergence (a : Space → Space) (ha : ContDiff ℝ 1 a) (p : Space) :
    divergence (radialSquare a) p = 3 * ‖a p‖ ^ 2 + 2 * ⟪a p, fderiv ℝ a p p⟫_ℝ := by
  let L : Space →L[ℝ] ℝ := 2 • (innerSL ℝ (a p)).comp (fderiv ℝ a p)
  have hq : HasFDerivAt (fun x => ‖a x‖ ^ 2) L p :=
    ((ha.differentiable one_ne_zero p).hasFDerivAt).norm_sq
  have hder (v : Space) : fderiv ℝ (radialSquare a) p v = ‖a p‖ ^ 2 • v + L v • p := by
    have ht := hq.smul (hasFDerivAt_id p)
    change HasFDerivAt (radialSquare a) _ p at ht
    rw [ht.fderiv]
    simp
  have hone (i : Fin 3) : ⟪axis i, axis i⟫_ℝ = 1 := by
    simpa only [axis, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_one i)
  have hrepr : (∑ i : Fin 3, ⟪axis i, p⟫_ℝ • axis i) = p := by
    simpa [axis, EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr p
  have hsum : (∑ i : Fin 3, L (axis i) * ⟪axis i, p⟫_ℝ) = L p := by
    simpa [map_sum, map_smul, smul_eq_mul, mul_comm] using congrArg L hrepr
  simp only [divergence, hder, inner_add_right, real_inner_smul_right, hone, mul_one,
    Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp [L]

theorem the_true_boundary_square_flux_has_its_volume_identity_and_controls_the_interior_l2_norm :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let B := Metric.ball (0 : E) 1
    ∀ a G : E → E, ContDiff ℝ 1 a → ContDiff ℝ 1 G →
    (∀ p : E, ‖p‖ = 1 → ⟪p, G p⟫_ℝ = ‖a p‖ ^ 2) →
      0 ≤ (∫ p in B, div G p) ∧
      (∫ p in B, div G p) =
        ∫ p in B, (3 * ‖a p‖ ^ 2 + 2 * ⟪a p, fderiv ℝ a p p⟫_ℝ) ∧
      2 * (∫ p in B, ‖a p‖ ^ 2) ≤
        (∫ p in B, div G p) + (∫ p in B, ‖fderiv ℝ a p p‖ ^ 2) := by
  change ∀ a G : Space → Space, ContDiff ℝ 1 a → ContDiff ℝ 1 G →
    (∀ p : Space, ‖p‖ = 1 → ⟪p, G p⟫_ℝ = ‖a p‖ ^ 2) →
    0 ≤ (∫ p in ball, divergence G p) ∧
    (∫ p in ball, divergence G p) =
      ∫ p in ball, (3 * ‖a p‖ ^ 2 + 2 * ⟪a p, fderiv ℝ a p p⟫_ℝ) ∧
    2 * (∫ p in ball, ‖a p‖ ^ 2) ≤
      (∫ p in ball, divergence G p) + (∫ p in ball, ‖fderiv ℝ a p p‖ ^ 2)
  intro a G ha hG hflux
  have hGflux :=
    the_actual_three_ball_divergence_integral_respects_nonnegative_and_zero_normal_flux G hG
  let H := radialSquare a
  let F := fun p => G p - H p
  have hH : ContDiff ℝ 1 H := (ha.norm_sq ℝ).smul contDiff_id
  have hF : ContDiff ℝ 1 F := hG.sub hH
  have hFflux :=
    the_actual_three_ball_divergence_integral_respects_nonnegative_and_zero_normal_flux F hF
  refine ⟨hGflux.1 (fun p hp => by rw [hflux p hp]; positivity), ?_⟩
  have hFzero (p : Space) (hp : ‖p‖ = 1) : ⟪p, F p⟫_ℝ = 0 := by
    have hpp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
    change ⟪p, G p - ‖a p‖ ^ 2 • p⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, hpp, mul_one, hflux p hp, sub_self]
  have hz : (∫ p in ball, divergence F p) = 0 := hFflux.2 hFzero
  have hdivF (p : Space) : divergence F p = divergence G p - divergence H p := by
    have hd := ((hG.differentiable one_ne_zero p).hasFDerivAt).sub
      ((hH.differentiable one_ne_zero p).hasFDerivAt)
    change HasFDerivAt F _ p at hd
    simp only [divergence, hd.fderiv, sub_apply, inner_sub_right,
      Finset.sum_sub_distrib]
  have hdCont (K : Space → Space) (hK : ContDiff ℝ 1 K) : Continuous (divergence K) :=
    continuous_finsetSum _ (fun i _ => continuous_const.inner
      ((hK.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  rw [show (fun p => divergence F p) = fun p => divergence G p - divergence H p from
      funext hdivF,
    integral_sub (integrable_ball (hdCont G hG)) (integrable_ball (hdCont H hH))] at hz
  have hvolume : (∫ p in ball, divergence G p) =
      ∫ p in ball, (3 * ‖a p‖ ^ 2 + 2 * ⟪a p, fderiv ℝ a p p⟫_ℝ) := by
    calc
      _ = ∫ p in ball, divergence H p := sub_eq_zero.mp hz
      _ = _ := integral_congr_ae (Eventually.of_forall fun p => radial_divergence a ha p)
  refine ⟨hvolume, ?_⟩
  have hA : IntegrableOn (fun p => ‖a p‖ ^ 2) ball :=
    integrable_ball (ha.continuous.norm.pow 2)
  have hB : IntegrableOn (fun p => ‖fderiv ℝ a p p‖ ^ 2) ball :=
    integrable_ball (((ha.continuous_fderiv one_ne_zero).clm_apply continuous_id).norm.pow 2)
  have hpoint (p : Space) :
      2 * ‖a p‖ ^ 2 ≤ divergence H p + ‖fderiv ℝ a p p‖ ^ 2 := by
    have hnonneg : 0 ≤ ‖a p + fderiv ℝ a p p‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at hnonneg
    change 2 * ‖a p‖ ^ 2 ≤ divergence (radialSquare a) p + ‖fderiv ℝ a p p‖ ^ 2
    rw [radial_divergence a ha p]
    linarith
  have hi : (∫ p in ball, 2 * ‖a p‖ ^ 2) ≤
      ∫ p in ball, divergence H p + ‖fderiv ℝ a p p‖ ^ 2 :=
    integral_mono_ae (hA.const_mul 2) ((integrable_ball (hdCont H hH)).add hB)
      (Eventually.of_forall hpoint)
  rw [integral_const_mul, integral_add (integrable_ball (hdCont H hH)) hB,
    ← sub_eq_zero.mp hz] at hi
  exact hi

end KnotHolonomy.ProofExecution20261113.ThreeBallBoundarySquaresHaveTheirActualVolumeIdentityAndCoerciveBound

