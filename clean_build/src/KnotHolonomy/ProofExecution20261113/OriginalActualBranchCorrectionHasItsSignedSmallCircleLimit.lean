import KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold ComplexConjugate unitInterval
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalHasItsFilledPositiveFrameTransition
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalCircleReadsItsActualSignedPeriods
open KnotHolonomy.ProofExecution20261113.OriginalUniqueGlobalRegularNormalHasItsActualTwoBranchWinding
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame

open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalActualBranchCorrectionHasItsSignedSmallCircleLimit

variable {K : Representative}

private theorem clock_norm (r θ : ℝ) (hr : 0 < r) :
    ‖branchClock r θ‖ = r := by
  rw [branchClock, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]

private theorem clock_smooth (r : ℝ) : ContDiff ℝ ∞ (branchClock r) := by
  have hc : ContDiff ℝ ∞ (fun θ : ℝ => (θ : ℂ) * Complex.I) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  exact (contDiff_const.mul hc.cexp :
    ContDiff ℝ ∞ (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))

private theorem clock_in_target (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (r θ : ℝ) (hr : 0 < r) (hR : r < (disjointDoublePointSites d y).radius) :
    branchClock r θ ∈ (sourceSheetComplexChart d y b).target := by
  change branchClock r θ ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
  rwa [Metric.mem_ball, dist_zero_right, clock_norm r θ hr]

private theorem clock_derivative (r θ : ℝ) :
    HasDerivAt (branchClock r) (branchClock r θ * Complex.I) θ := by
  have h₀ : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) θ := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := θ))
  have h₁ : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
    simpa only [one_mul] using h₀.mul_const Complex.I
  change HasDerivAt (fun t : ℝ => (r : ℂ) * (Circle.exp t : ℂ))
    ((r : ℂ) * (Circle.exp θ : ℂ) * Complex.I) θ
  simpa only [Circle.coe_exp, mul_assoc] using! h₁.cexp.const_mul (r : ℂ)

private theorem small_bound (h : ℂ → ℂ →L[ℝ] ℝ) (hc : ContinuousAt h 0) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      |∫ θ in (0 : ℝ)..(2 * Real.pi), h (branchClock r θ) (deriv (branchClock r) θ)| ≤ C * r := by
  let B := ‖h 0‖ + 1
  have hb : ‖h 0‖ < B := lt_add_one _
  have hn : {z : ℂ | ‖h z‖ < B} ∈ 𝓝 (0 : ℂ) := hc.norm.preimage_mem_nhds (Iio_mem_nhds hb)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨ε, B * (2 * Real.pi), hε, mul_pos ((norm_nonneg _).trans_lt hb) hp, ?_⟩
  intro r hr hrε
  rw [← Real.norm_eq_abs]
  have hbd (θ : ℝ) : ‖h (branchClock r θ) (deriv (branchClock r) θ)‖ ≤ B * r := by
    have hh : ‖h (branchClock r θ)‖ < B := hball (by
      rw [Metric.mem_ball, dist_zero_right, clock_norm r θ hr]
      exact hrε)
    refine ((h (branchClock r θ)).le_opNorm _).trans ?_
    rw [(clock_derivative r θ).deriv, norm_mul, Complex.norm_I, mul_one, clock_norm r θ hr]
    exact mul_le_mul_of_nonneg_right hh.le hr.le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun θ _ => hbd θ)).trans ?_
  rw [sub_zero, abs_of_pos hp, mul_right_comm B r]

private theorem subtract_rate (H : ℝ → ℝ) (w : ℝ → ℂ) (freq : ℝ)
    (hH : Continuous H) (hw : ContDiff ℝ ∞ w) (hn : ∀ θ, w θ ≠ 0)
    (hperiod : (∫ θ in (0 : ℝ)..(2 * Real.pi), angularRate w θ) = -(2 * Real.pi)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), H θ - freq * angularRate w θ) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), H θ) + 2 * Real.pi * freq := by
  have hwc : Continuous (angularRate w) :=
    Complex.continuous_im.comp ((hw.continuous.inv₀ hn).mul (hw.continuous_deriv (by simp)))
  have hfreq : Continuous (fun θ => freq * angularRate w θ) := continuous_const.mul hwc
  rw [intervalIntegral.integral_sub (hH.intervalIntegrable _ _) (hfreq.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hperiod, mul_neg, sub_neg_eq_add, mul_comm freq]

/-- The orientation here is the complex sheet clock. No physical orientation
    comparison or global extension of the corrected form is asserted. -/
theorem the_actual_inverse_normal_correction_has_its_signed_small_circle_limit :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let g := orderedBranchInverse d y b
    ∀ (freq : ℝ) (h : ℂ → ℂ →L[ℝ] ℝ), ContDiffOn ℝ ∞ h c.target →
    let W := fun (r θ : ℝ) => (branchClock r θ)⁻¹ * actualNumerator d y b (branchClock r θ)
    let H := fun (r θ : ℝ) => h (branchClock r θ) (deriv (branchClock r) θ)
    let P := fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), H r θ
    let L := fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), H r θ - freq * angularRate (W r) θ
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ (disjointDoublePointSites d y).radius ∧ 0 < C ∧
    Tendsto P (𝓝[>] 0) (𝓝 0) ∧ Tendsto L (𝓝[>] 0) (𝓝 (2 * Real.pi * freq)) ∧
    ∀ r : ℝ, 0 < r → r < δ →
      |P r| ≤ C * r ∧ L r = P r + 2 * Real.pi * freq ∧
      let u := fun θ : ℝ => (r : ℂ) * (Circle.exp θ : ℂ)
      let p := fun θ : ℝ => c.symm (u θ)
      let f := fun θ : ℝ => actualNumerator d y b (u θ)
      let w := fun θ : ℝ => (u θ)⁻¹ * f θ
      ContDiff ℝ ∞ w ∧ (∀ θ, w θ ≠ 0) ∧
      (∀ θ,
        let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u θ, 0)
        ∃ hp : d.map (p θ : E2) ∉ doubleImages d.map,
          (p θ : E2) ∈ interior (PuncturedSource d) ∧
          (∀ (side : Bool) (a : ℝ), p θ ≠ properSourceBoundaryCurve d side a) ∧
          g (u θ, 0) = globalProperTransform d (p θ) ∧
          (PT (p θ)).mkQ (E (0, w θ)) = actualPositiveNormal d (p θ) hp ∧
          normalBlowdown d (p θ) hp ((PT (p θ)).mkQ (E (0, w θ))) =
            (IT (p θ)).mkQ (F (p θ : E2) (basis2 0))) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((f θ)⁻¹ * deriv f θ).im) = 0 ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((w θ)⁻¹ * deriv w θ).im) = -(2 * Real.pi) ∧
      ∃ loop : Path (1 : Circle) 1,
        (∀ t : I, let v := w (2 * Real.pi * (t : ℝ))
          (loop t : ℂ) = (‖v‖⁻¹ • v) * (‖w 0‖⁻¹ • w 0)⁻¹) ∧
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd (-1 : ℤ) := by
  intro K d y b c F PT IT g freq h hh W H P L
  obtain ⟨ρ, hρ, hρR, hbranch⟩ :=
    the_same_canonical_actual_normal_has_signed_real_angular_period_on_small_circles d y b
  have hzero : (0 : ℂ) ∈ c.target := by
    change (0 : ℂ) ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
    exact Metric.mem_ball_self (disjointDoublePointSites d y).radius_pos
  obtain ⟨ε, C, hε, hC, hbound⟩ :=
    small_bound h (hh.contDiffAt (c.open_target.mem_nhds hzero)).continuousAt
  have hsplit (r : ℝ) (hr : 0 < r) (hrρ : r < ρ) : L r = P r + 2 * Real.pi * freq := by
    obtain ⟨hw, hn, _, _, hp, _⟩ := hbranch r hr hrρ
    refine subtract_rate (H r) (W r) freq ?_ hw hn hp
    have hcomp : Continuous (fun θ => h (branchClock r θ)) := by
      apply continuous_iff_continuousAt.mpr
      intro θ
      have ht : branchClock r θ ∈ c.target := clock_in_target d y b r θ hr (hrρ.trans_le hρR)
      exact (hh.contDiffAt (c.open_target.mem_nhds ht)).continuousAt.comp
        (clock_smooth r).continuous.continuousAt
    exact hcomp.clm_apply ((clock_smooth r).continuous_deriv (by simp))
  have hP : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖P r‖ ≤ C * r := by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds hε)] with r hr hrε
      rw [Real.norm_eq_abs]
      exact hbound r hr hrε
    apply squeeze_zero_norm' hb
    have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [mul_zero] using hi.const_mul C
  have hL : Tendsto L (𝓝[>] 0) (𝓝 (2 * Real.pi * freq)) := by
    have hsum : Tendsto (fun r => P r + 2 * Real.pi * freq) (𝓝[>] 0)
        (𝓝 (2 * Real.pi * freq)) := by
      simpa only [zero_add] using hP.add_const (2 * Real.pi * freq)
    apply hsum.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hρ)] with r hr hrρ
    exact (hsplit r hr hrρ).symm
  refine ⟨min ρ ε, C, lt_min hρ hε, (min_le_left _ _).trans hρR, hC, hP, hL, ?_⟩
  intro r hr hrδ
  obtain ⟨hrρ, hrε⟩ := lt_min_iff.mp hrδ
  exact ⟨hbound r hr hrε, hsplit r hr hrρ, hbranch r hr hrρ⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let g := orderedBranchInverse d y b
    ∀ (freq : ℝ) (h : ℂ → ℂ →L[ℝ] ℝ), ContDiffOn ℝ ∞ h c.target →
    let W := fun (r θ : ℝ) => (branchClock r θ)⁻¹ * actualNumerator d y b (branchClock r θ)
    let H := fun (r θ : ℝ) => h (branchClock r θ) (deriv (branchClock r) θ)
    let P := fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), H r θ
    let L := fun r : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), H r θ - freq * angularRate (W r) θ
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ (disjointDoublePointSites d y).radius ∧ 0 < C ∧
    Tendsto P (𝓝[>] 0) (𝓝 0) ∧ Tendsto L (𝓝[>] 0) (𝓝 (2 * Real.pi * freq)) ∧
    ∀ r : ℝ, 0 < r → r < δ →
      |P r| ≤ C * r ∧ L r = P r + 2 * Real.pi * freq ∧
      let u := fun θ : ℝ => (r : ℂ) * (Circle.exp θ : ℂ)
      let p := fun θ : ℝ => c.symm (u θ)
      let f := fun θ : ℝ => actualNumerator d y b (u θ)
      let w := fun θ : ℝ => (u θ)⁻¹ * f θ
      ContDiff ℝ ∞ w ∧ (∀ θ, w θ ≠ 0) ∧
      (∀ θ,
        let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u θ, 0)
        ∃ hp : d.map (p θ : E2) ∉ doubleImages d.map,
          (p θ : E2) ∈ interior (PuncturedSource d) ∧
          (∀ (side : Bool) (a : ℝ), p θ ≠ properSourceBoundaryCurve d side a) ∧
          g (u θ, 0) = globalProperTransform d (p θ) ∧
          (PT (p θ)).mkQ (E (0, w θ)) = actualPositiveNormal d (p θ) hp ∧
          normalBlowdown d (p θ) hp ((PT (p θ)).mkQ (E (0, w θ))) =
            (IT (p θ)).mkQ (F (p θ : E2) (basis2 0))) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((f θ)⁻¹ * deriv f θ).im) = 0 ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((w θ)⁻¹ * deriv w θ).im) = -(2 * Real.pi) ∧
      ∃ loop : Path (1 : Circle) 1,
        (∀ t : I, let v := w (2 * Real.pi * (t : ℝ))
          (loop t : ℂ) = (‖v‖⁻¹ • v) * (‖w 0‖⁻¹ • w 0)⁻¹) ∧
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd (-1 : ℤ) := the_actual_inverse_normal_correction_has_its_signed_small_circle_limit

end KnotHolonomy.ProofExecution20261113.OriginalActualBranchCorrectionHasItsSignedSmallCircleLimit
