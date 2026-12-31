import KnotHolonomy.ProofExecution20261113.OriginalBranchNormalHasItsFilledPositiveFrameTransition
import KnotHolonomy.ProofExecution20261113.OriginalBranchNormalCircleReadsItsActualSignedPeriods
import KnotHolonomy.ProofExecution20261113.OriginalUniqueGlobalRegularNormalHasItsActualTwoBranchWinding
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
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

namespace KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod

variable {K : Representative}

abbrev branchClock (r θ : ℝ) : ℂ := (r : ℂ) * (Circle.exp θ : ℂ)

abbrev angularRate (f : ℝ → ℂ) (θ : ℝ) : ℝ := ((f θ)⁻¹ * deriv f θ).im

private theorem clock_norm (r θ : ℝ) (hr : 0 < r) :
    ‖branchClock r θ‖ = r := by
  rw [branchClock, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]

private theorem clock_ne (r θ : ℝ) (hr : 0 < r) : branchClock r θ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Circle.coe_ne_zero _)

private theorem clock_smooth (r : ℝ) : ContDiff ℝ ∞ (branchClock r) := by
  have hc : ContDiff ℝ ∞ (fun θ : ℝ => (θ : ℂ) * Complex.I) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  exact (contDiff_const.mul hc.cexp :
    ContDiff ℝ ∞ (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))

private theorem clock_ends (r : ℝ) : branchClock r (2 * Real.pi) = branchClock r 0 := by
  simp [branchClock]

private theorem clock_in_target (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (r θ : ℝ) (hr : 0 < r) (hR : r < (disjointDoublePointSites d y).radius) :
    branchClock r θ ∈ (sourceSheetComplexChart d y b).target := by
  change branchClock r θ ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
  rwa [Metric.mem_ball, dist_zero_right, clock_norm r θ hr]

private theorem numerator_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    ContDiffAt ℝ ∞ (actualNumerator d y b) u := by
  have hm := (the_actual_ordered_source_and_ambient_normal_have_their_filled_positive_transition
    d y b).1
  have he : ∀ᶠ v : ℂ in 𝓝 u, actualNumerator d y b v = filledTransition d y b v 1 := by
    filter_upwards [(sourceSheetComplexChart d y b).open_target.mem_nhds hu] with v hv
    exact (hm v hv).2.2.2.2.2.2.1.symm
  exact (((hm u hu).2.2.2.2.2.1).clm_apply contDiffAt_const).congr_of_eventuallyEq he

private theorem numerator_right_halfplane (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (disjointDoublePointSites d y).radius ∧
      ∀ u : ℂ, ‖u‖ < δ →
        0 < ((actualNumerator d y b 0)⁻¹ * actualNumerator d y b u).re := by
  let h := actualNumerator d y b
  have hc : (0 : ℂ) ∈ (sourceSheetComplexChart d y b).target := by
    change (0 : ℂ) ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
    exact Metric.mem_ball_self (disjointDoublePointSites d y).radius_pos
  have hm := (the_actual_ordered_source_and_ambient_normal_have_their_filled_positive_transition
    d y b).1
  have h0 : h 0 ≠ 0 := (hm 0 hc).2.2.2.2.2.2.2
  have hright : ContinuousAt (fun u : ℂ => ((h 0)⁻¹ * h u).re) 0 :=
    Complex.continuous_re.continuousAt.comp ((numerator_smooth d y b 0 hc).continuousAt.const_mul _)
  have hpos : 0 < ((h 0)⁻¹ * h 0).re := by
    rw [inv_mul_cancel₀ h0, Complex.one_re]
    exact zero_lt_one
  have hn : {u : ℂ | 0 < ((h 0)⁻¹ * h u).re} ∈ 𝓝 (0 : ℂ) :=
    hright.preimage_mem_nhds (Ioi_mem_nhds hpos)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  let δ := min ε (disjointDoublePointSites d y).radius
  refine ⟨δ, lt_min hε (disjointDoublePointSites d y).radius_pos, min_le_right _ _, ?_⟩
  intro u hu
  apply hball
  rw [Metric.mem_ball, dist_zero_right]
  exact hu.trans_le (min_le_left _ _)

private theorem rate_continuous (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hn : ∀ θ, f θ ≠ 0) :
    Continuous (angularRate f) :=
  Complex.continuous_im.comp ((hf.continuous.inv₀ hn).mul (hf.continuous_deriv (by simp)))

private theorem product_rate (f g : ℝ → ℂ) (θ : ℝ)
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ)
    (hfn : f θ ≠ 0) (hgn : g θ ≠ 0) :
    angularRate (fun t => f t * g t) θ = angularRate f θ + angularRate g θ := by
  change ((f θ * g θ)⁻¹ * deriv (f * g) θ).im = _
  rw [(hf.hasDerivAt.mul hg.hasDerivAt).deriv]
  have he : (f θ * g θ)⁻¹ * (deriv f θ * g θ + f θ * deriv g θ) =
      (f θ)⁻¹ * deriv f θ + (g θ)⁻¹ * deriv g θ := by
    field_simp [hfn, hgn]
  rw [he, Complex.add_im]

private theorem zero_rate_integral_of_right_halfplane (f : ℝ → ℂ) (a : ℂ)
    (ha : a ≠ 0) (hf : ContDiff ℝ ∞ f) (hn : ∀ θ, f θ ≠ 0)
    (hright : ∀ θ, 0 < (a⁻¹ * f θ).re) (he : f (2 * Real.pi) = f 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), angularRate f θ) = 0 := by
  let g : ℝ → ℂ := fun θ => a⁻¹ * f θ
  let Q : ℝ → ℝ := fun θ => (Complex.log (g θ)).im
  have hQ : ∀ θ : ℝ, HasDerivAt Q (angularRate f θ) θ := by
    intro θ
    have hdiff : DifferentiableAt ℝ f θ := hf.differentiable (by simp) θ
    have hg : HasDerivAt g (a⁻¹ * deriv f θ) θ := hdiff.hasDerivAt.const_mul _
    have hs : g θ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (hright θ))
    have hl := hg.clog_real hs
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hl
    have hm : a⁻¹ * deriv f θ / g θ = (f θ)⁻¹ * deriv f θ := by
      dsimp [g]
      field_simp [ha, hn θ]
    rw [hm] at hi
    exact hi
  have hint : IntervalIntegrable (angularRate f) volume 0 (2 * Real.pi) := (rate_continuous f hf hn).intervalIntegrable 0 (2 * Real.pi)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hQ θ) hint).trans ?_
  change (Complex.log (a⁻¹ * f (2 * Real.pi))).im - (Complex.log (a⁻¹ * f 0)).im = 0
  rw [he, sub_self]

private theorem same_actual_inverse_clock_period (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (r : ℝ) (hr : 0 < r) (hR : r < (disjointDoublePointSites d y).radius) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), angularRate (fun t => (branchClock r t)⁻¹) θ) =
      -(2 * Real.pi) := by
  let s := disjointDoublePointSites d y
  let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
  let B := fun q : ℂ × ℂ => if b then A q else q
  let e := ((sheetComplexChart b).subtypeRestr
    ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
      (globalLocalSiteInclusion_isOpenEmbedding d y)
  let G := fun q : ℂ × ℂ => B (complexFour.symm ((normalizedSiteChart s).symm
    (globalBlowdown d (e.symm (A q)))))
  let z := fun θ : ℝ => (fderiv ℝ G (branchClock r θ, 0) (0, 1)).2
  obtain ⟨_, _, _, _, hz, _, _, _, hp, _⟩ :=
    the_actual_branch_normal_circle_has_its_signed_forward_and_inverse_periods d y b r hr hR
  have he : z = branchClock r := funext (fun θ => (hz θ).1)
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), angularRate (fun t => (z t)⁻¹) θ) = _ at hp
  rwa [he] at hp

private theorem actual_coefficient_period (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (r : ℝ) (hr : 0 < r) (hR : r < (disjointDoublePointSites d y).radius)
    (hhalf : ∀ θ : ℝ, 0 < ((actualNumerator d y b 0)⁻¹ *
      actualNumerator d y b (branchClock r θ)).re) :
    let f := fun θ => actualNumerator d y b (branchClock r θ)
    let v := fun θ => (branchClock r θ)⁻¹
    let w := fun θ => v θ * f θ
    ContDiff ℝ ∞ w ∧ (∀ θ, w θ ≠ 0) ∧
    (∀ θ, angularRate w θ = angularRate v θ + angularRate f θ) ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), angularRate f θ) = 0 ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), angularRate w θ) = -(2 * Real.pi) := by
  intro f v w
  let hm := (the_actual_ordered_source_and_ambient_normal_have_their_filled_positive_transition
    d y b).1
  have hmem0 : (0 : ℂ) ∈ (sourceSheetComplexChart d y b).target := by
    change (0 : ℂ) ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
    exact Metric.mem_ball_self (disjointDoublePointSites d y).radius_pos
  have h0 : actualNumerator d y b 0 ≠ 0 := (hm 0 hmem0).2.2.2.2.2.2.2
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun θ =>
    (numerator_smooth d y b _ (clock_in_target d y b r θ hr hR)).comp θ
      (clock_smooth r).contDiffAt
  have hv : ContDiff ℝ ∞ v :=
    (clock_smooth r).inv (fun θ => clock_ne r θ hr)
  have hfn : ∀ θ, f θ ≠ 0 :=
    fun θ => (hm _ (clock_in_target d y b r θ hr hR)).2.2.2.2.2.2.2
  have hvn : ∀ θ, v θ ≠ 0 := fun θ => inv_ne_zero (clock_ne r θ hr)
  have hzero := zero_rate_integral_of_right_halfplane f (actualNumerator d y b 0) h0 hf hfn
    hhalf (congrArg (actualNumerator d y b) (clock_ends r))
  have hsplit : ∀ θ, angularRate w θ = angularRate v θ + angularRate f θ :=
    fun θ => product_rate v f θ (hv.differentiable (by simp) θ)
      (hf.differentiable (by simp) θ) (hvn θ) (hfn θ)
  refine ⟨hv.mul hf, fun θ => mul_ne_zero (hvn θ) (hfn θ), hsplit, hzero, ?_⟩
  have hintv : IntervalIntegrable (angularRate v) volume 0 (2 * Real.pi) := (rate_continuous v hv hvn).intervalIntegrable 0 (2 * Real.pi)
  have hintf : IntervalIntegrable (angularRate f) volume 0 (2 * Real.pi) := (rate_continuous f hf hfn).intervalIntegrable 0 (2 * Real.pi)
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), angularRate w θ) = _
  rw [show angularRate w = fun θ => angularRate v θ + angularRate f θ from funext hsplit,
    intervalIntegral.integral_add hintv hintf, hzero, add_zero]
  exact same_actual_inverse_clock_period d y b r hr hR

/-- On both actual branches, the canonical global positive-normal inverse is
    the same coefficient that has the signed real period. Its smooth filled
    numerator contributes exactly zero, not merely a trivial holonomy. -/
theorem the_same_canonical_actual_normal_has_signed_real_angular_period_on_small_circles :
    ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let g := orderedBranchInverse d y b
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (disjointDoublePointSites d y).radius ∧
    ∀ r : ℝ, 0 < r → r < δ →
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
  intro K d y b c F PT IT g
  obtain ⟨δ, hδ, hδR, hhalf⟩ := numerator_right_halfplane d y b
  obtain ⟨L, S, hreg, hcanonical, hbranch⟩ :=
    the_unique_actual_global_regular_normal_has_negative_winding_on_both_punctured_branches d
  have H := hbranch y b
  refine ⟨δ, hδ, hδR, ?_⟩
  intro r hr hrδ u p f w
  have hR := hrδ.trans_le hδR
  obtain ⟨hw, hwn, _, hf0, hwneg⟩ :=
    actual_coefficient_period d y b r hr hR (fun θ => by
      apply hhalf
      rwa [clock_norm r θ hr])
  refine ⟨hw, hwn, ?_, hf0, hwneg, ?_⟩
  · intro θ E
    obtain ⟨_, _, hp, hi, hn, hge, _, _, _, hiff, _, _⟩ :=
      H.2.1 (u θ) (clock_in_target d y b r θ hr hR) (clock_ne r θ hr)
    refine ⟨hp, hi, hn, hge, ?_, ?_⟩
    · have hS : S (p θ) hp = actualPositiveNormal d (p θ) hp :=
        (hcanonical (p θ) hp).2.symm
      rw [← hS]
      apply (hiff (w θ)).mpr
      rfl
    · rw [(hcanonical (p θ) hp).1]
      have he : (PT (p θ)).mkQ (E (0, w θ)) = S (p θ) hp := (hiff (w θ)).mpr rfl
      rw [he]
      exact (hreg (p θ) hp).2.1
  · obtain ⟨_, _, hvalues, loop, _, hloops, _, hwd⟩ := H.2.2 r hr hR
    refine ⟨loop, ?_, hwd⟩
    intro t
    have ht := (hvalues t).2.2.2.1
    have h0 := (hvalues 0).2.2.2.1
    have hphase := (hloops t).1
    rw [ht, h0] at hphase
    change (loop t : ℂ) =
      (‖w (2 * Real.pi * (t : ℝ))‖⁻¹ • w (2 * Real.pi * (t : ℝ))) *
        (‖w (2 * Real.pi * ((0 : I) : ℝ))‖⁻¹ • w (2 * Real.pi * ((0 : I) : ℝ)))⁻¹ at hphase
    have hz : 2 * Real.pi * ((0 : I) : ℝ) = 0 := by
      change 2 * Real.pi * (0 : ℝ) = 0
      rw [mul_zero]
    simpa only [hz] using hphase

end KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod

private theorem checkedExpected :
    ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let c := sourceSheetComplexChart d y b
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let PT := fun p : PuncturedSource d =>
      LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
    let IT := fun p : PuncturedSource d =>
      LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    let g := orderedBranchInverse d y b
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (disjointDoublePointSites d y).radius ∧
    ∀ r : ℝ, 0 < r → r < δ →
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
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd (-1 : ℤ) := the_same_canonical_actual_normal_has_signed_real_angular_period_on_small_circles

end KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod
