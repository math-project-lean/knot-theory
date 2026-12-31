import KnotHolonomy.ProofExecution20261113.APositiveBoundaryFluxPointSupportsAnActualPositiveInteriorDivergenceMinorant
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux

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
open KnotHolonomy.ProofExecution20261113.APositiveBoundaryFluxPointSupportsAnActualPositiveInteriorDivergenceMinorant
open KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux

namespace KnotHolonomy.ProofExecution20261113.TwoTruePolynomialGalerkinTestsForceBothDivergenceAndTheNormalComponentToVanish

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i 1
private abbrev ball : Set Space := Metric.ball 0 1

private def divergence (G : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, ⟪axis i, fderiv ℝ G x (axis i)⟫_ℝ

private theorem continuous_divergence {G : Space → Space} (hG : ContDiff ℝ 1 G) :
    Continuous (divergence G) := by
  unfold divergence
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.inner ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private theorem integrable_ball {f : Space → ℝ} (hf : Continuous f) :
    IntegrableOn f ball :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
    Metric.ball_subset_closedBall

private theorem weighted_divergence {w : Space → ℝ} {a : Space → Space}
    (hw : ContDiff ℝ 1 w) (ha : ContDiff ℝ 1 a) (x : Space) :
    divergence (fun p => w p • a p) x =
      w x * divergence a x + fderiv ℝ w x (a x) := by
  let L := fderiv ℝ w x
  have hder (v : Space) :
      fderiv ℝ (fun p => w p • a p) x v = w x • fderiv ℝ a x v + L v • a x := by
    have h := ((hw.differentiable one_ne_zero x).hasFDerivAt).smul
      ((ha.differentiable one_ne_zero x).hasFDerivAt)
    change HasFDerivAt (fun p => w p • a p) _ x at h
    rw [h.fderiv]
    simp [L]
  have hrepr : (∑ i : Fin 3, ⟪axis i, a x⟫_ℝ • axis i) = a x := by
    simpa [axis, EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (a x)
  have hsum : (∑ i : Fin 3, L (axis i) * ⟪axis i, a x⟫_ℝ) = L (a x) := by
    simpa [map_sum, map_smul, smul_eq_mul, mul_comm] using congrArg L hrepr
  simp only [divergence, hder, inner_add_right, real_inner_smul_right,
    Finset.sum_add_distrib, hsum, Finset.mul_sum]
  rfl

private theorem integral_weighted_divergence {w : Space → ℝ} {a : Space → Space}
    (hw : ContDiff ℝ 1 w) (ha : ContDiff ℝ 1 a)
    (horth : (∫ p in ball, fderiv ℝ w p (a p)) = 0) :
    (∫ p in ball, divergence (fun p => w p • a p) p) =
      ∫ p in ball, w p * divergence a p := by
  have hcont : Continuous (fun p => fderiv ℝ w p (a p)) :=
    (hw.continuous_fderiv one_ne_zero).clm_apply ha.continuous
  simp_rw [weighted_divergence hw ha]
  rw [integral_add (f := fun p => w p * divergence a p)
    (g := fun p => fderiv ℝ w p (a p))
    (integrable_ball (hw.continuous.mul (continuous_divergence ha)))
    (integrable_ball hcont), horth, add_zero]

private theorem vanishing_on_closed_ball {f : Space → ℝ} (hf : Continuous f)
    (hzero : (∫ p in ball, (1 - ‖p‖ ^ 2) * f p ^ 2) = 0) :
    ∀ p ∈ Metric.closedBall (0 : Space) 1, f p = 0 := by
  let F : Space → ℝ := fun p => (1 - ‖p‖ ^ 2) * f p ^ 2
  have hFc : Continuous F :=
    (continuous_const.sub (continuous_norm.pow 2)).mul (hf.pow 2)
  have hweight (p : Space) (hp : p ∈ ball) : 0 < 1 - ‖p‖ ^ 2 := by
    have hn : ‖p‖ < 1 := by simpa [ball, Metric.mem_ball, dist_zero_right] using hp
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < 1 + ‖p‖ by positivity)]
  have hball : ball ⊆ {p | f p = 0} := by
    intro p hp
    suffices f p = 0 from this
    by_contra h
    have hF : 0 < F p := mul_pos (hweight p hp) (sq_pos_of_ne_zero h)
    have hnonneg : 0 ≤ᵐ[volume.restrict ball] F := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with q hq
      exact mul_nonneg (hweight q hq).le (sq_nonneg (f q))
    have hpositive : 0 < ∫ p in ball, F p := by
      apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg (integrable_ball hFc)).2
      have hopen : IsOpen (Function.support F ∩ ball) :=
        (isOpen_ne.preimage hFc).inter Metric.isOpen_ball
      exact hopen.measure_pos volume ⟨p, hF.ne', hp⟩
    exact hpositive.ne' hzero
  have hclosed : IsClosed {p | f p = 0} := isClosed_eq hf continuous_const
  have hclosure := closure_minimal hball hclosed
  rw [show closure ball = Metric.closedBall (0 : Space) 1 from
    closure_ball (0 : Space) (by norm_num)] at hclosure
  exact fun p hp => hclosure hp

private theorem divergence_sub {G Y : Space → Space} (hG : ContDiff ℝ 1 G)
    (hY : ContDiff ℝ 1 Y) (p : Space) :
    divergence (fun x => G x - Y x) p = divergence G p - divergence Y p := by
  have hd := ((hG.differentiable one_ne_zero p).hasFDerivAt).sub
    ((hY.differentiable one_ne_zero p).hasFDerivAt)
  change HasFDerivAt (fun x => G x - Y x) _ p at hd
  simp only [divergence, hd.fderiv, sub_apply, inner_sub_right,
    Finset.sum_sub_distrib]


theorem the_two_actual_degree_preserving_tests_force_both_the_interior_equation_and_the_neumann_condition :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let B := Metric.ball (0 : E) 1
    ∀ a : E → E, ContDiff ℝ 2 a →
    let u := fun p : E => (1 - ‖p‖ ^ 2) * div a p
    let v := fun p : E => ⟪p, a p⟫_ℝ
    (∫ p in B, fderiv ℝ u p (a p)) = 0 →
    (∫ p in B, fderiv ℝ v p (a p)) = 0 →
    (∀ p ∈ Metric.closedBall (0 : E) 1, div a p = 0) ∧
      (∀ p : E, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0) := by
  change ∀ a : Space → Space, ContDiff ℝ 2 a →
    let u := fun p : Space => (1 - ‖p‖ ^ 2) * divergence a p
    let v := fun p : Space => ⟪p, a p⟫_ℝ
    (∫ p in ball, fderiv ℝ u p (a p)) = 0 →
    (∫ p in ball, fderiv ℝ v p (a p)) = 0 →
    (∀ p ∈ Metric.closedBall (0 : Space) 1, divergence a p = 0) ∧
      (∀ p : Space, ‖p‖ = 1 → ⟪p, a p⟫_ℝ = 0)
  intro a ha u v hu hv
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hda : ContDiff ℝ 1 (divergence a) := by
    have hD : ContDiff ℝ 1 (fderiv ℝ a) := ha.fderiv_right (by norm_num)
    unfold divergence
    have hterm (i : Fin 3) : ContDiff ℝ 1 (fun p => ⟪axis i, fderiv ℝ a p (axis i)⟫_ℝ) :=
      contDiff_const.inner ℝ (hD.clm_apply contDiff_const)
    exact ContDiff.sum fun i _ => hterm i
  have hu1 : ContDiff ℝ 1 u :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).mul hda
  have hv1 : ContDiff ℝ 1 v := contDiff_id.inner ℝ ha1
  let G₁ : Space → Space := fun p => u p • a p
  have hG₁ : ContDiff ℝ 1 G₁ := hu1.smul ha1
  have hG₁flux (p : Space) (hp : ‖p‖ = 1) : ⟪p, G₁ p⟫_ℝ = 0 := by
    simp [G₁, u, hp]
  have hG₁int : (∫ p in ball, divergence G₁ p) = 0 :=
    (the_actual_three_ball_divergence_integral_respects_nonnegative_and_zero_normal_flux
      G₁ hG₁).2 hG₁flux
  have hweighted : (∫ p in ball, (1 - ‖p‖ ^ 2) * divergence a p ^ 2) = 0 := by
    rw [integral_weighted_divergence hu1 ha1 hu] at hG₁int
    simpa only [u, pow_two, mul_assoc] using hG₁int
  have hzero := vanishing_on_closed_ball hda.continuous hweighted
  refine ⟨hzero, ?_⟩
  let G₂ : Space → Space := fun p => v p • a p
  have hG₂ : ContDiff ℝ 1 G₂ := hv1.smul ha1
  have hflux₂ (p : Space) : ⟪p, G₂ p⟫_ℝ = ⟪p, a p⟫_ℝ ^ 2 := by
    simp [G₂, v, real_inner_smul_right, pow_two]
  have hG₂int : (∫ p in ball, divergence G₂ p) = 0 := by
    rw [integral_weighted_divergence hv1 ha1 hv]
    calc
      _ = ∫ _ in ball, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with q hq
        rw [hzero q (Metric.ball_subset_closedBall hq), mul_zero]
      _ = 0 := by simp
  intro p hp
  by_contra hnonzero
  obtain ⟨Y, hY, hminor, _, hYint⟩ :=
    a_positive_flux_point_has_a_smooth_radial_minorant_with_strictly_positive_divergence_integral
      G₂ hG₂.continuous (fun q _ => by rw [hflux₂]; positivity)
      ⟨p, hp, by rw [hflux₂]; exact sq_pos_of_ne_zero hnonzero⟩
  have hsub : ContDiff ℝ 1 (fun x => G₂ x - Y x) := hG₂.sub hY
  have htest : 0 ≤ ∫ q in ball, divergence (fun x => G₂ x - Y x) q :=
    (the_actual_three_ball_divergence_integral_respects_nonnegative_and_zero_normal_flux
      (fun x => G₂ x - Y x) hsub).1 hminor
  simp_rw [divergence_sub hG₂ hY] at htest
  rw [integral_sub (integrable_ball (continuous_divergence hG₂))
    (integrable_ball (continuous_divergence hY)), hG₂int] at htest
  change (0 < ∫ q in ball, divergence Y q) at hYint
  exact (not_le_of_gt hYint) (sub_nonneg.mp htest)

end KnotHolonomy.ProofExecution20261113.TwoTruePolynomialGalerkinTestsForceBothDivergenceAndTheNormalComponentToVanish
