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

namespace KnotHolonomy.ProofExecution20261113.APositiveBoundaryFluxPointSupportsAnActualPositiveInteriorDivergenceMinorant

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i 1
private abbrev ball : Set Space := Metric.ball 0 1

private def divergence (G : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, ⟪axis i, fderiv ℝ G x (axis i)⟫_ℝ

private def capArgument (p : Space) (c : ℝ) (x : Space) : ℝ :=
  ⟪p, x⟫_ℝ - c

private def radialCap (p : Space) (c δ : ℝ) (x : Space) : Space :=
  (δ * Real.smoothTransition (capArgument p c x)) • x

private theorem choose_cap (G : Space → Space) (hG : Continuous G)
    (p : Space) (hp : ‖p‖ = 1) (hflux : 0 < ⟪p, G p⟫_ℝ) :
    ∃ c δ : ℝ, 0 < c ∧ c < 1 ∧ 0 < δ ∧
      ∀ x : Space, ‖x‖ = 1 → 0 < capArgument p c x → δ ≤ ⟪x, G x⟫_ℝ := by
  let δ := ⟪p, G p⟫_ℝ / 2
  have hδ : 0 < δ := half_pos hflux
  let U : Set Space := {x | δ < ⟪x, G x⟫_ℝ}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_id.inner hG)
  have hpU : p ∈ U := half_lt_self hflux
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hpU
  let c := max (1 / 2 : ℝ) (1 - ε ^ 2 / 2)
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc1 : c < 1 := max_lt (by norm_num) (by nlinarith [sq_pos_of_pos hε])
  refine ⟨c, δ, hc, hc1, hδ, fun x hx hcap => ?_⟩
  have hdot : 1 - ε ^ 2 / 2 < ⟪p, x⟫_ℝ := by
    exact lt_of_le_of_lt (le_max_right _ _) (sub_pos.mp hcap)
  have hdist : ‖x - p‖ ^ 2 < ε ^ 2 := by
    have hcomm : ⟪x, p⟫_ℝ = ⟪p, x⟫_ℝ := real_inner_comm _ _
    rw [norm_sub_sq_real, hx, hp, hcomm]
    linarith
  have hxball : x ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    by_contra! hnot
    nlinarith [mul_nonneg (sub_nonneg.mpr hnot) (add_nonneg (norm_nonneg (x - p)) hε.le)]
  exact (hball hxball).le

private theorem radial_cap_smooth (p : Space) (c δ : ℝ) :
    ContDiff ℝ 1 (radialCap p c δ) := by
  have harg : ContDiff ℝ 1 (capArgument p c) :=
    (contDiff_const.inner ℝ contDiff_id).sub contDiff_const
  exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp harg)).smul contDiff_id

private theorem radial_cap_divergence (p : Space) (c δ : ℝ) (x : Space) :
    divergence (radialCap p c δ) x =
      3 * (δ * Real.smoothTransition (capArgument p c x)) +
        (δ * deriv Real.smoothTransition (capArgument p c x)) * ⟪p, x⟫_ℝ := by
  let t := capArgument p c x
  let L : Space →L[ℝ] ℝ := (δ * deriv Real.smoothTransition t) • innerSL ℝ p
  have harg : HasFDerivAt (capArgument p c) (innerSL ℝ p) x :=
    (innerSL ℝ p).hasFDerivAt.sub_const c
  have htransition : DifferentiableAt ℝ Real.smoothTransition t :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t
  have hw : HasFDerivAt (fun z => δ * Real.smoothTransition (capArgument p c z)) L x := by
    have h := (htransition.hasDerivAt.comp_hasFDerivAt x harg).const_mul δ
    simpa only [Function.comp_apply, L, smul_smul] using h
  have hder (v : Space) :
      fderiv ℝ (radialCap p c δ) x v = (δ * Real.smoothTransition t) • v + L v • x := by
    have h := hw.smul (hasFDerivAt_id x)
    change HasFDerivAt (radialCap p c δ) _ x at h
    rw [h.fderiv]
    simp [t]
  have hone (i : Fin 3) : ⟪axis i, axis i⟫_ℝ = 1 := by
    simpa only [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).inner_eq_one i
  have hrepr : (∑ i : Fin 3, ⟪axis i, x⟫_ℝ • axis i) = x := by
    simpa [axis, EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hsum : (∑ i : Fin 3, L (axis i) * ⟪axis i, x⟫_ℝ) = L x := by
    simpa [map_sum, map_smul, smul_eq_mul, mul_comm] using congrArg L hrepr
  simp only [divergence, hder, inner_add_right, real_inner_smul_right, hone, mul_one,
    Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

private theorem cap_derivative_term_nonnegative (p : Space) {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (x : Space) :
    (δ * deriv Real.smoothTransition (capArgument p c x)) * ⟪p, x⟫_ℝ ≥ 0 := by
  by_cases hx : 0 ≤ ⟪p, x⟫_ℝ
  · exact mul_nonneg (mul_nonneg hδ.le (Real.smoothTransition.monotone.deriv_nonneg)) hx
  · have ht : capArgument p c x < 0 := sub_neg.mpr (lt_trans (lt_of_not_ge hx) hc)
    have heq : Real.smoothTransition =ᶠ[𝓝 (capArgument p c x)] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [heq.deriv_eq]
    simp

private theorem continuous_divergence {G : Space → Space} (hG : ContDiff ℝ 1 G) :
    Continuous (divergence G) := by
  unfold divergence
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.inner ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const)


theorem a_positive_flux_point_has_a_smooth_radial_minorant_with_strictly_positive_divergence_integral :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let B := Metric.ball (0 : E) 1
    ∀ G : E → E, Continuous G →
    (∀ p : E, ‖p‖ = 1 → 0 ≤ ⟪p, G p⟫_ℝ) →
    (∃ p : E, ‖p‖ = 1 ∧ 0 < ⟪p, G p⟫_ℝ) →
    ∃ Y : E → E, ContDiff ℝ 1 Y ∧
      (∀ p : E, ‖p‖ = 1 → 0 ≤ ⟪p, G p - Y p⟫_ℝ) ∧
      (∀ p ∈ B, 0 ≤ div Y p) ∧ (0 < ∫ p in B, div Y p) := by
  change ∀ G : Space → Space, Continuous G →
    (∀ p : Space, ‖p‖ = 1 → 0 ≤ ⟪p, G p⟫_ℝ) →
    (∃ p : Space, ‖p‖ = 1 ∧ 0 < ⟪p, G p⟫_ℝ) →
    ∃ Y : Space → Space, ContDiff ℝ 1 Y ∧
      (∀ p : Space, ‖p‖ = 1 → 0 ≤ ⟪p, G p - Y p⟫_ℝ) ∧
      (∀ p ∈ ball, 0 ≤ divergence Y p) ∧ (0 < ∫ p in ball, divergence Y p)
  intro G hG hnonneg hpositive
  obtain ⟨p, hp, hflux⟩ := hpositive
  obtain ⟨c, δ, hc, hc1, hδ, hcap⟩ := choose_cap G hG p hp hflux
  let Y := radialCap p c δ
  have hY : ContDiff ℝ 1 Y := radial_cap_smooth p c δ
  have hYflux (x : Space) (hx : ‖x‖ = 1) :
      ⟪x, Y x⟫_ℝ = δ * Real.smoothTransition (capArgument p c x) := by
    have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
    simp only [Y, radialCap, real_inner_smul_right, hxx, mul_one]
  have hdivnonneg (x : Space) : 0 ≤ divergence Y x := by
    rw [radial_cap_divergence]
    exact add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg hδ.le (Real.smoothTransition.nonneg _)))
      (cap_derivative_term_nonnegative p hc hδ x)
  refine ⟨Y, hY, ?_, fun x _ => hdivnonneg x, ?_⟩
  · intro x hx
    rw [inner_sub_right, hYflux x hx]
    apply sub_nonneg.mpr
    by_cases hxcap : 0 < capArgument p c x
    · exact (mul_le_of_le_one_right hδ.le (Real.smoothTransition.le_one _)).trans (hcap x hx hxcap)
    · rw [Real.smoothTransition.zero_of_nonpos (le_of_not_gt hxcap), mul_zero]
      exact hnonneg x hx
  · let r := (c + 1) / 2
    let q := r • p
    have hr0 : 0 < r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hq : q ∈ ball := by
      simpa [ball, q, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr0, hp] using hr1
    have hqcap : 0 < capArgument p c q := by
      have hpp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
      simp only [capArgument, q, real_inner_smul_right, hpp, mul_one]
      dsimp [r]
      linarith
    have hqdiv : 0 < divergence Y q := by
      rw [radial_cap_divergence]
      have htr := Real.smoothTransition.pos_of_pos hqcap
      exact add_pos_of_pos_of_nonneg (by positivity)
        (cap_derivative_term_nonnegative p hc hδ q)
    have hcont := continuous_divergence hY
    have hint : IntegrableOn (divergence Y) ball :=
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
        Metric.ball_subset_closedBall
    have hae : 0 ≤ᵐ[volume.restrict ball] divergence Y := ae_of_all _ hdivnonneg
    apply (setIntegral_pos_iff_support_of_nonneg_ae hae hint).2
    have hopen : IsOpen (Function.support (divergence Y) ∩ ball) :=
      (isOpen_ne.preimage hcont).inter Metric.isOpen_ball
    exact hopen.measure_pos volume ⟨q, hqdiv.ne', hq⟩

end KnotHolonomy.ProofExecution20261113.APositiveBoundaryFluxPointSupportsAnActualPositiveInteriorDivergenceMinorant
