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

namespace KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i 1
private def divergence (G : Space → Space) (p : Space) : ℝ :=
  ∑ i : Fin 3, ⟪axis i, fderiv ℝ G p (axis i)⟫_ℝ
private abbrev ball : Set Space := Metric.ball 0 1
private def argument (n : ℕ) (p : Space) : ℝ := ((n : ℝ) + 1) * (1 - ‖p‖ ^ 2)
private def cutoff (n : ℕ) (p : Space) : ℝ := Real.smoothTransition (argument n p)

private theorem positive_collar (G : Space → Space) (hG : Continuous G)
    (h : ∀ p, ‖p‖ = 1 → 0 < ⟪p, G p⟫_ℝ) :
    ∃ r : ℝ, r < 1 ∧ ∀ p : Space, ‖p‖ ≤ 1 → r < ‖p‖ ^ 2 → 0 < ⟪p, G p⟫_ℝ := by
  let K := Metric.closedBall (0 : Space) 1 ∩ {p | ⟪p, G p⟫_ℝ ≤ 0}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le (continuous_id.inner hG) continuous_const)
  by_cases hn : K.Nonempty
  · obtain ⟨q, hq, hmax⟩ :=
      hK.exists_isMaxOn hn ((continuous_norm : Continuous (fun p : Space => ‖p‖)).pow 2).continuousOn
    have hnorm : ‖q‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1
    have hq' : ‖q‖ < 1 := lt_of_le_of_ne hnorm (fun he => (not_lt_of_ge hq.2) (h q he))
    have hq2 : ‖q‖ ^ 2 < 1 := by nlinarith [norm_nonneg q]
    refine ⟨‖q‖ ^ 2, hq2, fun p hp hr => lt_of_not_ge fun hp' => ?_⟩
    have hmem : p ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hp, hp'⟩
    exact (not_le_of_gt hr) (hmax hmem)
  · refine ⟨0, zero_lt_one, fun p hp _ => lt_of_not_ge fun hp' => hn ⟨p, ?_⟩⟩
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hp, hp'⟩

private theorem scale_grows {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 < ((n : ℝ) + 1) * δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop k] with n hn
  have hcast : (k : ℝ) ≤ n := by exact_mod_cast hn
  exact (div_lt_iff₀ hδ).mp (by linarith)

private theorem weighted_divergence (w : Space → ℝ) (G : Space → Space)
    (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w)
    (hwd : ∀ i : Fin 3, HasCompactSupport (fun p => fderiv ℝ w p (axis i)))
    (hG : ContDiff ℝ 1 G) :
    (∫ p, w p * divergence G p) =
      -∫ p, ∑ i : Fin 3, fderiv ℝ w p (axis i) * ⟪axis i, G p⟫_ℝ := by
  let g (i : Fin 3) (p : Space) := ⟪axis i, G p⟫_ℝ
  have hg (i : Fin 3) : ContDiff ℝ 1 (g i) := contDiff_const.inner ℝ hG
  have hd (i : Fin 3) (p : Space) :
      fderiv ℝ (g i) p (axis i) = ⟪axis i, fderiv ℝ G p (axis i)⟫_ℝ := by
    have h := (innerSL ℝ (axis i)).hasFDerivAt.comp p
      ((hG.differentiable one_ne_zero p).hasFDerivAt)
    change HasFDerivAt (g i) _ p at h
    simpa using congrArg (fun L : Space →L[ℝ] ℝ => L (axis i)) h.fderiv
  have hc (i : Fin 3) : Integrable (fun p => fderiv ℝ w p (axis i) * g i p) := by
    exact (((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hg i).continuous).integrable_of_hasCompactSupport (hwd i).mul_right
  have ha (i : Fin 3) : Integrable (fun p => w p * fderiv ℝ (g i) p (axis i)) := by
    exact (hw.continuous.mul ((hg i).continuous_fderiv one_ne_zero |>.clm_apply
      continuous_const)).integrable_of_hasCompactSupport hwc.mul_right
  have hh (i : Fin 3) : Integrable (fun p => w p * g i p) :=
    (hw.continuous.mul (hg i).continuous).integrable_of_hasCompactSupport hwc.mul_right
  have hibp (i : Fin 3) :
      (∫ p, w p * fderiv ℝ (g i) p (axis i)) = -∫ p, fderiv ℝ w p (axis i) * g i p :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hc i) (ha i) (hh i)
      (fun p _ => hw.differentiable one_ne_zero p) (fun p _ => (hg i).differentiable one_ne_zero p)
  calc
    _ = ∫ p, ∑ i : Fin 3, w p * fderiv ℝ (g i) p (axis i) := by
      congr 1
      funext p
      simp only [divergence, hd, Finset.mul_sum]
    _ = ∑ i : Fin 3, ∫ p, w p * fderiv ℝ (g i) p (axis i) :=
      integral_finsetSum _ (fun i _ => ha i)
    _ = -∑ i : Fin 3, ∫ p, fderiv ℝ w p (axis i) * g i p := by
      simp only [hibp, Finset.sum_neg_distrib]
    _ = _ := by rw [integral_finsetSum _ (fun i _ => hc i)]

private theorem strict_divergence (G : Space → Space) (hG : ContDiff ℝ 1 G)
    (h : ∀ p : Space, ‖p‖ = 1 → 0 < ⟪p, G p⟫_ℝ) :
    0 ≤ ∫ p in ball, divergence G p := by
  obtain ⟨r, hr, hcollar⟩ := positive_collar G hG.continuous h
  have harg (n : ℕ) : ContDiff ℝ 1 (argument n) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  have hcut (n : ℕ) : ContDiff ℝ 1 (cutoff n) :=
    Real.smoothTransition.contDiff.comp (harg n)
  have hzero (n : ℕ) {p : Space} (hp : p ∉ ball) : cutoff n p = 0 := by
    have hp' : 1 ≤ ‖p‖ := by simpa [ball, Metric.mem_ball, dist_zero_right] using hp
    exact Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith))
  have hcomp (n : ℕ) : HasCompactSupport (cutoff n) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Space) 1)
      (fun _ hp => hzero n (fun hb => hp (Metric.ball_subset_closedBall hb)))
  have hcompD (n : ℕ) (i : Fin 3) :
      HasCompactSupport (fun p => fderiv ℝ (cutoff n) p (axis i)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) 1) (fun p hp => ?_)
    have hlocal : cutoff n =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      have ho := (Metric.isClosed_closedBall : IsClosed (Metric.closedBall (0 : Space) 1)).isOpen_compl
      filter_upwards [ho.mem_nhds hp] with q hq
      exact hzero n (fun hb => hq (Metric.ball_subset_closedBall hb))
    rw [hlocal.fderiv_eq]
    simp
  let slope (n : ℕ) (p : Space) := deriv Real.smoothTransition (argument n p)
  have hslope (n : ℕ) (p : Space) : 0 ≤ slope n p := by
    exact Real.smoothTransition.monotone.deriv_nonneg
  have hslope_zero (n : ℕ) (p : Space) (hp : argument n p < 0 ∨ 1 < argument n p) :
      slope n p = 0 := by
    rcases hp with hlt | hgt
    · have hz : Real.smoothTransition =ᶠ[𝓝 (argument n p)] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        exact Real.smoothTransition.zero_of_nonpos hx.le
      change deriv Real.smoothTransition (argument n p) = 0
      rw [hz.deriv_eq, deriv_const]
    · have hz : Real.smoothTransition =ᶠ[𝓝 (argument n p)] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        exact Real.smoothTransition.one_of_one_le hx.le
      change deriv Real.smoothTransition (argument n p) = 0
      rw [hz.deriv_eq, deriv_const]
  have hder (n : ℕ) (p v : Space) :
      fderiv ℝ (cutoff n) p v =
        -(slope n p * (((n : ℝ) + 1) * 2)) * ⟪p, v⟫_ℝ := by
    have hsq := (hasStrictFDerivAt_norm_sq p).hasFDerivAt
    have hA := (hasFDerivAt_const ((n : ℝ) + 1) p).mul
      ((hasFDerivAt_const (1 : ℝ) p).sub hsq)
    have ht := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (argument n p)
    have hd := ht.hasDerivAt.comp_hasFDerivAt p hA
    change HasFDerivAt (cutoff n) _ p at hd
    rw [hd.fderiv]
    simp [slope]
    ring
  have hsum (n : ℕ) (p : Space) :
      (∑ i : Fin 3, fderiv ℝ (cutoff n) p (axis i) * ⟪axis i, G p⟫_ℝ) =
      -(slope n p * (((n : ℝ) + 1) * 2)) * ⟪p, G p⟫_ℝ := by
    simp only [hder, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp [PiLp.inner_apply, axis, mul_comm]
  have hcontinuous : Continuous (divergence G) := by
    exact continuous_finsetSum _ (fun i _ => continuous_const.inner
      ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hnonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ ∫ p in ball, cutoff n p * divergence G p := by
    filter_upwards [scale_grows (sub_pos.mpr hr)] with n hn
    have hset : (∫ p in ball, cutoff n p * divergence G p) =
        ∫ p, cutoff n p * divergence G p := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      congr 1
      funext p
      by_cases hp : p ∈ ball
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp, hzero n hp]
    rw [hset, weighted_divergence (cutoff n) G (hcut n) (hcomp n) (hcompD n) hG, neg_nonneg]
    apply integral_nonpos
    intro p
    change (∑ i : Fin 3, fderiv ℝ (cutoff n) p (axis i) * ⟪axis i, G p⟫_ℝ) ≤ 0
    rw [hsum]
    by_cases hsign : 0 ≤ ⟪p, G p⟫_ℝ
    · exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (hslope n p) (by positivity))) hsign
    · have hz : slope n p = 0 := by
        apply hslope_zero
        by_cases hp : ‖p‖ ≤ 1
        · right
          have hpr : ‖p‖ ^ 2 ≤ r := le_of_not_gt (fun he => hsign (hcollar p hp he).le)
          exact hn.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        · left
          have hpn : 1 < ‖p‖ := lt_of_not_ge hp
          exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith)
      simp [hz]
  let μ : Measure Space := volume.restrict ball
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top (isCompact_closedBall (0 : Space) 1).measure_ne_top
      (measure_mono Metric.ball_subset_closedBall))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space) 1).exists_bound_of_continuousOn
    hcontinuous.continuousOn
  have hlimit : Tendsto (fun n => ∫ p, cutoff n p * divergence G p ∂μ) atTop
      (𝓝 (∫ p, divergence G p ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n => ((hcut n).continuous.mul hcontinuous).aestronglyMeasurable
    · refine Eventually.of_forall fun n => ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
      rw [cutoff, norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
        (hC p (Metric.ball_subset_closedBall hp))
    · exact integrable_const C
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
      have hn : ‖p‖ < 1 := by simpa [ball, Metric.mem_ball, dist_zero_right] using hp
      have hpos : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [scale_grows hpos] with n hn
      rw [cutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ argument n p from hn.le), one_mul]
  exact ge_of_tendsto hlimit hnonneg

theorem the_actual_three_ball_divergence_integral_respects_nonnegative_and_zero_normal_flux :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let div := fun (G : E → E) (p : E) =>
      ∑ i, ⟪e i, fderiv ℝ G p (e i)⟫_ℝ
    let B := Metric.ball (0 : E) 1
    ∀ G : E → E, ContDiff ℝ 1 G →
      ((∀ p : E, ‖p‖ = 1 → 0 ≤ ⟪p, G p⟫_ℝ) →
        0 ≤ ∫ p in B, div G p) ∧
      ((∀ p : E, ‖p‖ = 1 → ⟪p, G p⟫_ℝ = 0) →
        (∫ p in B, div G p) = 0) := by
  change ∀ G : Space → Space, ContDiff ℝ 1 G →
    ((∀ p : Space, ‖p‖ = 1 → 0 ≤ ⟪p, G p⟫_ℝ) → 0 ≤ ∫ p in ball, divergence G p) ∧
    ((∀ p : Space, ‖p‖ = 1 → ⟪p, G p⟫_ℝ = 0) → (∫ p in ball, divergence G p) = 0)
  intro G hG
  have hweak (F : Space → Space) (hF : ContDiff ℝ 1 F)
      (h : ∀ p : Space, ‖p‖ = 1 → 0 ≤ ⟪p, F p⟫_ℝ) :
      0 ≤ ∫ p in ball, divergence F p := by
    let P (t : ℝ) (p : Space) : Space := F p + t • p
    have hP (t : ℝ) : ContDiff ℝ 1 (P t) := hF.add (contDiff_id.const_smul t)
    have hdiv (t : ℝ) (p : Space) : divergence (P t) p = divergence F p + t * 3 := by
      have hf := (hF.differentiable one_ne_zero p).hasFDerivAt
      have hi : HasFDerivAt (fun x : Space => t • x) (t • ContinuousLinearMap.id ℝ Space) p :=
        (hasFDerivAt_id p).const_smul t
      have ht := hf.add hi
      change HasFDerivAt (P t) _ p at ht
      unfold divergence
      simp only [ht.fderiv, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      simp
    let J : ℝ := ∫ _ : Space in ball, (3 : ℝ)
    have hcont : Continuous (divergence F) :=
      continuous_finsetSum _ (fun i _ => continuous_const.inner
        ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const))
    have hInt : IntegrableOn (divergence F) ball :=
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
        Metric.ball_subset_closedBall
    have hIdInt : IntegrableOn (fun _ : Space => (3 : ℝ)) ball :=
      (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) 1)).mono_set
        Metric.ball_subset_closedBall
    have hformula (t : ℝ) :
        (∫ p in ball, divergence (P t) p) = (∫ p in ball, divergence F p) + t * J := by
      simp_rw [hdiv]
      rw [integral_add hInt (hIdInt.const_mul t), integral_const_mul]
    have hlim : Tendsto (fun t : ℝ => (∫ p in ball, divergence F p) + t * J)
        (𝓝[>] 0) (𝓝 (∫ p in ball, divergence F p)) := by
      have hC : Continuous (fun t : ℝ => (∫ p in ball, divergence F p) + t * J) :=
        continuous_const.add (continuous_id.mul continuous_const)
      simpa only [zero_mul, add_zero] using (hC.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← hformula]
    apply strict_divergence (P t) (hP t)
    intro p hp
    have hpp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
    change 0 < ⟪p, F p + t • p⟫_ℝ
    rw [inner_add_right, real_inner_smul_right, hpp, mul_one]
    exact add_pos_of_nonneg_of_pos (h p hp) ht
  refine ⟨hweak G hG, fun hz => ?_⟩
  have hp := hweak G hG (fun p h => (hz p h).ge)
  have hn := hweak (fun p => -G p) hG.neg (fun p h => by simp [hz p h])
  have heq (p : Space) : divergence (fun x => -G x) p = - divergence G p := by
    have hneg := ((hG.differentiable one_ne_zero p).hasFDerivAt).neg
    change HasFDerivAt (fun x => -G x) _ p at hneg
    simp only [divergence, hneg.fderiv, neg_apply, inner_neg_right,
      Finset.sum_neg_distrib]
  simp_rw [heq, integral_neg] at hn
  exact le_antisymm (neg_nonneg.mp hn) hp

end KnotHolonomy.ProofExecution20261113.ActualThreeBallDivergenceReadsTheSignOfTheNormalFlux

