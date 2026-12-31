import KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceRimReadsItsAnchoredNormalRotation
import KnotHolonomy.Topology.CircleFundamentalGroup
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Set Function Filter Manifold Topology MeasureTheory
open scoped Topology ContDiff Manifold ComplexConjugate unitInterval
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

namespace KnotHolonomy.ProofExecution20261113.OriginalBranchNormalCircleReadsItsActualSignedPeriods

variable {K : Representative}

private def radialValue (r θ : ℝ) : ℂ := (r : ℂ) * (Circle.exp θ : ℂ)

private theorem radial_norm (r θ : ℝ) (hr : 0 < r) :
    ‖radialValue r θ‖ = r := by
  rw [radialValue, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]

private theorem radial_ne_zero (r θ : ℝ) (hr : 0 < r) : radialValue r θ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Circle.coe_ne_zero _)

private theorem actual_loop_mem_chart (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (r θ : ℝ) (hr : 0 < r) (hR : r < (disjointDoublePointSites d y).radius) :
    radialValue r θ ∈ (sourceSheetComplexChart d y b).target := by
  change radialValue r θ ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
  rw [Metric.mem_ball, dist_zero_right, radial_norm r θ hr]
  exact hR

private theorem actual_loop_interior (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (r θ : ℝ) (hr : 0 < r) (hR : r < (disjointDoublePointSites d y).radius) :
    ((sourceSheetComplexChart d y b).symm (radialValue r θ) : E2) ∈
      interior (PuncturedSource d) := by
  let s := disjointDoublePointSites d y
  have hnorm : ‖radialValue r θ‖ < s.radius := (radial_norm r θ hr).trans_lt hR
  change (sourceSheetComplexInverse d y b (radialValue r θ) : E2) ∈ interior (PuncturedSource d)
  rw [sourceSheetComplexInverse_val d y b hnorm]
  have hm : siteSheetParameter s b (radialValue r θ) ∈ Metric.closedBall
      (siteSheetCenter s b) s.radius :=
    Metric.mem_closedBall.mpr ((siteSheetParameter_dist s b (radialValue r θ)).trans_le hnorm.le)
  cases b
  · exact s.first_closed_interior hm
  · exact s.second_closed_interior hm

private theorem actual_outer_inner_curves_are_on_frontier (d : ImmersedDisk K)
    (side : Bool) (t : ℝ) :
    (properSourceBoundaryCurve d side t : E2) ∈ frontier (PuncturedSource d) := by
  let g := punctureGeometry d
  change (properSourceBoundaryCurve d side t : E2) ∈ frontier (puncturedDomain g.center g.radius)
  rw [frontier_puncturedDomain g.radius_pos g.source_ball]
  cases side
  · right
    change innerSource g.center g.radius (Circle.exp t) ∈ Metric.sphere g.center g.radius
    rw [← range_innerSource g.center g.radius_pos]
    exact ⟨Circle.exp t, rfl⟩
  · left
    change circlePoint (Circle.exp t) ∈ Metric.sphere (0 : E2) 1
    rw [Metric.mem_sphere, dist_zero_right, circlePoint_norm]

private theorem actual_loop_not_global_rim (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (r θ : ℝ) (hr : 0 < r) (hR : r < (disjointDoublePointSites d y).radius)
    (side : Bool) (t : ℝ) :
    (sourceSheetComplexChart d y b).symm (radialValue r θ) ≠ properSourceBoundaryCurve d side t := by
  intro h
  have hi := actual_loop_interior d y b r θ hr hR
  rw [h] at hi
  have hf := actual_outer_inner_curves_are_on_frontier d side t
  exact hf.2 hi

private theorem radialValue_hasDerivAt (r θ : ℝ) :
    HasDerivAt (radialValue r) (radialValue r θ * Complex.I) θ := by
  have h₀ : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) θ := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := θ))
  have h₁ : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
    simpa only [one_mul] using h₀.mul_const Complex.I
  change HasDerivAt (fun t : ℝ => (r : ℂ) * (Circle.exp t : ℂ))
    ((r : ℂ) * (Circle.exp θ : ℂ) * Complex.I) θ
  simpa only [Circle.coe_exp, mul_assoc] using! h₁.cexp.const_mul (r : ℂ)

private theorem radial_log_rate (r θ : ℝ) (hr : 0 < r) :
    ((radialValue r θ)⁻¹ * deriv (radialValue r) θ).im = 1 := by
  rw [(radialValue_hasDerivAt r θ).deriv, ← mul_assoc,
    inv_mul_cancel₀ (radial_ne_zero r θ hr), one_mul, Complex.I_im]

private theorem radial_inverse_log_rate (r θ : ℝ) (hr : 0 < r) :
    (((radialValue r θ)⁻¹)⁻¹ * deriv (fun t => (radialValue r t)⁻¹) θ).im = -1 := by
  let z := radialValue r θ
  have hz : z ≠ 0 := radial_ne_zero r θ hr
  have hdi := ((radialValue_hasDerivAt r θ).inv (radial_ne_zero r θ hr)).deriv
  change deriv (fun t : ℝ => (radialValue r t)⁻¹) θ = -(z * Complex.I) / z ^ 2 at hdi
  change ((z⁻¹)⁻¹ * deriv (fun t => (radialValue r t)⁻¹) θ).im = -1
  rw [hdi, inv_inv]
  have h : z * (-(z * Complex.I) / z ^ 2) = -Complex.I := by
    calc
      z * (-(z * Complex.I) / z ^ 2) = -Complex.I * z ^ 2 / z ^ 2 := by ring
      _ = -Complex.I := mul_div_cancel_right₀ _ (pow_ne_zero 2 hz)
  rw [h, Complex.neg_im, Complex.I_im]

private theorem radial_phase (r θ : ℝ) (hr : 0 < r) :
    (r : ℂ)⁻¹ * radialValue r θ = (Circle.exp θ : ℂ) := by
  rw [radialValue, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]

private theorem radial_inverse_phase (r θ : ℝ) (hr : 0 < r) :
    (r : ℂ) * (radialValue r θ)⁻¹ = (Circle.exp (-θ) : ℂ) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  change (r : ℂ) * ((r : ℂ) * (Circle.exp θ : ℂ))⁻¹ = _
  rw [Circle.exp_neg, Circle.coe_inv, mul_inv_rev, ← mul_assoc]
  rw [mul_right_comm, mul_inv_cancel₀ hr', one_mul]

private theorem anchored_phase_exact (r θ₀ θ : ℝ) (hr : 0 < r) :
    ((r : ℂ)⁻¹ * radialValue r θ) * ((r : ℂ)⁻¹ * radialValue r θ₀)⁻¹ =
      (Circle.exp (θ - θ₀) : ℂ) := by
  rw [radial_phase r θ hr, radial_phase r θ₀ hr, sub_eq_add_neg, Circle.exp_add,
    Circle.exp_neg, Circle.coe_mul, Circle.coe_inv]

private theorem anchored_principal_angle_exact (r θ₀ θ : ℝ) (hr : 0 < r)
    (hlo : -(Real.pi / 2) < θ - θ₀) (hhi : θ - θ₀ < Real.pi / 2) :
    let C := ((r : ℂ)⁻¹ * radialValue r θ) * ((r : ℂ)⁻¹ * radialValue r θ₀)⁻¹
    Real.arctan (C.im / C.re) = θ - θ₀ := by
  dsimp only
  rw [anchored_phase_exact r θ₀ θ hr]
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [← Real.tan_eq_sin_div_cos, Real.arctan_tan hlo hhi]

private theorem radial_signed_periods (r : ℝ) (hr : 0 < r) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ((radialValue r θ)⁻¹ * deriv (radialValue r) θ).im) =
      2 * Real.pi ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (((radialValue r θ)⁻¹)⁻¹ * deriv (fun t => (radialValue r t)⁻¹) θ).im) =
      -(2 * Real.pi) := by
  have hp : (fun θ => ((radialValue r θ)⁻¹ * deriv (radialValue r) θ).im) =
      fun _ : ℝ => (1 : ℝ) :=
    funext fun θ => radial_log_rate r θ hr
  have hm : (fun θ => (((radialValue r θ)⁻¹)⁻¹ * deriv (fun t => (radialValue r t)⁻¹) θ).im) =
      fun _ : ℝ => (-1 : ℝ) :=
    funext fun θ => radial_inverse_log_rate r θ hr
  constructor
  · rw [hp, intervalIntegral.integral_const]
    simp [smul_eq_mul]
  · rw [hm, intervalIntegral.integral_const]
    simp [smul_eq_mul]

private theorem actual_radial_phase_based_classes (r : ℝ) (hr : 0 < r) :
    ∃ f g : Path (1 : Circle) 1,
      (∀ t : I,
        (f t : ℂ) = (r : ℂ)⁻¹ * radialValue r (2 * Real.pi * (t : ℝ)) ∧
        (g t : ℂ) = (r : ℂ) * (radialValue r (2 * Real.pi * (t : ℝ)))⁻¹) ∧
      circlePi1EquivInt (FundamentalGroup.fromPath ⟦f⟧) = Multiplicative.ofAdd (1 : ℤ) ∧
      circlePi1EquivInt (FundamentalGroup.fromPath ⟦g⟧) = Multiplicative.ofAdd (-1 : ℤ) := by
  refine ⟨positiveLoop, positiveLoop.symm, ?_, positive_generator_normalization, ?_⟩
  · intro t
    constructor
    · rw [radial_phase r _ hr, positiveLoop_apply]
    · rw [radial_inverse_phase r _ hr]
      change ((Circle.exp (2 * Real.pi * (1 - (t : ℝ)))) : ℂ) =
        (Circle.exp (-(2 * Real.pi * (t : ℝ))) : ℂ)
      rw [show 2 * Real.pi * (1 - (t : ℝ)) =
        -(2 * Real.pi * (t : ℝ)) + 2 * Real.pi by ring, Circle.exp_add_two_pi]
  · change circlePi1EquivInt positiveClass⁻¹ = Multiplicative.ofAdd (-1 : ℤ)
    exact negative_generator_normalization

private def actualCoordinateBlowdown (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  let s := disjointDoublePointSites d y
  let A := fun z : ℂ × ℂ => (sheetFiberCorrection s b z.2, sheetFiberCorrection s b z.1)
  let B := fun z : ℂ × ℂ => if b then A z else z
  let e := ((sheetComplexChart b).subtypeRestr
    ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
      (globalLocalSiteInclusion_isOpenEmbedding d y)
  B (complexFour.symm ((normalizedSiteChart s).symm (globalBlowdown d (e.symm (A q)))))

private theorem actual_coefficient_at_clock (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (r θ : ℝ) (hr : 0 < r) (hR : r < (disjointDoublePointSites d y).radius)
    (w : ℂ) :
    (fderiv ℝ (actualCoordinateBlowdown d y b) (radialValue r θ, 0) (0, w)).2 =
      radialValue r θ * w := by
  let H := the_original_ordered_branch_blowdown_reads_its_physical_normal_differential d y b
  have h := H.2.2 (radialValue r θ) (actual_loop_mem_chart d y b r θ hr hR)
  exact congrArg Prod.snd (h.2.2.2.2.1 w).2

private theorem actual_unit_coefficient (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (r : ℝ) (hr : 0 < r) (hR : r < (disjointDoublePointSites d y).radius) :
    (fun θ => (fderiv ℝ (actualCoordinateBlowdown d y b) (radialValue r θ, 0) (0, 1)).2) =
      radialValue r := by
  funext θ
  rw [actual_coefficient_at_clock d y b r θ hr hR 1, mul_one]

private theorem circle_avoids_all_exceptional_fibers (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) (r θ : ℝ)
    (hr : 0 < r) (hR : r < (disjointDoublePointSites d y).radius)
    (y' : ActualDoublePoint d) (t : BlowupSphere) :
    globalProperTransform d ((sourceSheetComplexChart d y b).symm (radialValue r θ)) ≠
      globalExceptionalMap d y' t := by
  let c := sourceSheetComplexChart d y b
  let p := c.symm (radialValue r θ)
  have hu := actual_loop_mem_chart d y b r θ hr hR
  have hp : p ∈ properTransformSheetOpen d (y, b) := c.map_target hu
  change globalProperTransform d p ≠ globalExceptionalMap d y' t
  intro hx
  obtain ⟨b', he, _⟩ := (globalProperTransform_eq_exceptional_iff d y' p t).mp hx
  by_cases hindices : (y, b) = (y', b')
  · have hy : y = y' := congrArg Prod.fst hindices
    have hb : b = b' := congrArg Prod.snd hindices
    subst y'
    subst b'
    have h := (c.right_inv hu).symm.trans (congrArg c he)
    exact radial_ne_zero r θ hr (h.trans (sourceSheetComplexChart_zero d y b))
  · have hb' : p ∈ properTransformSheetOpen d (y', b') := he.symm ▸ globalIncidenceSource_mem_sheet d y' b'
    exact Set.disjoint_left.mp (properTransformSheetOpen_pairwise d hindices) hp hb'

private theorem actual_inverse_is_unique (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (r θ : ℝ) (hr : 0 < r) (hR : r < (disjointDoublePointSites d y).radius) :
    ∀ w : ℂ, (fderiv ℝ (actualCoordinateBlowdown d y b) (radialValue r θ, 0) (0, w)).2 = 1 ↔
      w = (radialValue r θ)⁻¹ := by
  intro w
  rw [actual_coefficient_at_clock d y b r θ hr hR w]
  constructor
  · intro hw
    apply mul_left_cancel₀ (radial_ne_zero r θ hr)
    rw [hw, mul_inv_cancel₀ (radial_ne_zero r θ hr)]
  · rintro rfl
    exact mul_inv_cancel₀ (radial_ne_zero r θ hr)

/-- The original ordered branch circle, not a globally chosen annular rim,
    carries the actual physical phase. The two signs refer to forward and
    inverse normal transport, not to positive and negative double images. -/
theorem the_actual_branch_normal_circle_has_its_signed_forward_and_inverse_periods :
    ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let s := disjointDoublePointSites d y
    let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
    let B := fun q : ℂ × ℂ => if b then A q else q
    let e := ((sheetComplexChart b).subtypeRestr
      ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
        (globalLocalSiteInclusion_isOpenEmbedding d y)
    let F := fun q : ℂ × ℂ => B (complexFour.symm ((normalizedSiteChart s).symm
      (globalBlowdown d (e.symm (A q)))))
    ∀ r : ℝ, 0 < r → r < s.radius →
      let u := fun θ : ℝ => (r : ℂ) * (Circle.exp θ : ℂ)
      let p := fun θ => (sourceSheetComplexChart d y b).symm (u θ)
      let z := fun θ => (fderiv ℝ F (u θ, 0) (0, 1)).2
      let w := fun θ => (z θ)⁻¹
      let phase := fun θ => (r : ℂ)⁻¹ * z θ
      (∀ θ, e.symm (A (u θ, 0)) = globalProperTransform d (p θ)) ∧
      (∀ θ, (p θ : E2) ∈ interior (PuncturedSource d)) ∧
      (∀ (θ : ℝ) (side : Bool) (t : ℝ), p θ ≠ properSourceBoundaryCurve d side t) ∧
      (∀ (θ : ℝ) (y' : ActualDoublePoint d) (t : BlowupSphere),
        globalProperTransform d (p θ) ≠ globalExceptionalMap d y' t) ∧
      (∀ θ, z θ = u θ ∧ z θ ≠ 0 ∧ phase θ = (Circle.exp θ : ℂ) ∧
        (r : ℂ) * w θ = (Circle.exp (-θ) : ℂ)) ∧
      (∀ (θ : ℝ) (v : ℂ), (fderiv ℝ F (u θ, 0) (0, v)).2 = 1 ↔ v = w θ) ∧
      (∀ θ₀ θ : ℝ,
        let C := phase θ * (phase θ₀)⁻¹
        C = (Circle.exp (θ - θ₀) : ℂ) ∧
        (-(Real.pi / 2) < θ - θ₀ → θ - θ₀ < Real.pi / 2 →
          Real.arctan (C.im / C.re) = θ - θ₀)) ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((z θ)⁻¹ * deriv z θ).im) = 2 * Real.pi ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((w θ)⁻¹ * deriv w θ).im) = -(2 * Real.pi) ∧
      ∃ clock_forward clock_inverse : Path (1 : Circle) 1,
        (∀ t : I, (clock_forward t : ℂ) = phase (2 * Real.pi * (t : ℝ)) ∧
          (clock_inverse t : ℂ) = (r : ℂ) * w (2 * Real.pi * (t : ℝ))) ∧
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦clock_forward⟧) = Multiplicative.ofAdd (1 : ℤ) ∧
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦clock_inverse⟧) = Multiplicative.ofAdd (-1 : ℤ) := by
  intro K d y b
  dsimp only
  intro r hr hR
  let H := the_original_ordered_branch_blowdown_reads_its_physical_normal_differential d y b
  refine ⟨?_, fun θ => actual_loop_interior d y b r θ hr hR,
    fun θ => actual_loop_not_global_rim d y b r θ hr hR,
    fun θ => circle_avoids_all_exceptional_fibers d y b r θ hr hR, ?_, ?_, ?_, ?_⟩
  · intro θ
    exact (H.2.2 (radialValue r θ) (actual_loop_mem_chart d y b r θ hr hR)).1
  · intro θ
    let z := fun t => (fderiv ℝ (actualCoordinateBlowdown d y b) (radialValue r t, 0) (0, 1)).2
    change z θ = radialValue r θ ∧ z θ ≠ 0 ∧ (r : ℂ)⁻¹ * z θ = _ ∧ (r : ℂ) * (z θ)⁻¹ = _
    rw [show z = radialValue r from actual_unit_coefficient d y b r hr hR]
    exact ⟨rfl, radial_ne_zero r θ hr, radial_phase r θ hr, radial_inverse_phase r θ hr⟩
  · intro θ
    let z := fun t => (fderiv ℝ (actualCoordinateBlowdown d y b) (radialValue r t, 0) (0, 1)).2
    change ∀ v : ℂ, (fderiv ℝ (actualCoordinateBlowdown d y b) (radialValue r θ, 0) (0, v)).2 = 1 ↔
      v = (z θ)⁻¹
    rw [show z = radialValue r from actual_unit_coefficient d y b r hr hR]
    exact actual_inverse_is_unique d y b r θ hr hR
  · intro θ₀ θ
    let z := fun t => (fderiv ℝ (actualCoordinateBlowdown d y b) (radialValue r t, 0) (0, 1)).2
    change let C := ((r : ℂ)⁻¹ * z θ) * ((r : ℂ)⁻¹ * z θ₀)⁻¹
      C = (Circle.exp (θ - θ₀) : ℂ) ∧
        (-(Real.pi / 2) < θ - θ₀ → θ - θ₀ < Real.pi / 2 → Real.arctan (C.im / C.re) = θ - θ₀)
    rw [show z = radialValue r from actual_unit_coefficient d y b r hr hR]
    exact ⟨anchored_phase_exact r θ₀ θ hr, anchored_principal_angle_exact r θ₀ θ hr⟩
  · let z := fun t => (fderiv ℝ (actualCoordinateBlowdown d y b) (radialValue r t, 0) (0, 1)).2
    change (∫ θ in (0 : ℝ)..(2 * Real.pi), ((z θ)⁻¹ * deriv z θ).im) = 2 * Real.pi ∧
       (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((z θ)⁻¹)⁻¹ * deriv (fun t => (z t)⁻¹) θ).im) = -(2 * Real.pi) ∧
      ∃ clock_forward clock_inverse : Path (1 : Circle) 1,
        (∀ t : I,
          (clock_forward t : ℂ) = (r : ℂ)⁻¹ * z (2 * Real.pi * (t : ℝ)) ∧
          (clock_inverse t : ℂ) = (r : ℂ) * (z (2 * Real.pi * (t : ℝ)))⁻¹) ∧
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦clock_forward⟧) = Multiplicative.ofAdd (1 : ℤ) ∧
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦clock_inverse⟧) = Multiplicative.ofAdd (-1 : ℤ)
    rw [show z = radialValue r from actual_unit_coefficient d y b r hr hR]
    have hp := radial_signed_periods r hr
    exact ⟨hp.1, hp.2, actual_radial_phase_based_classes r hr⟩

end KnotHolonomy.ProofExecution20261113.OriginalBranchNormalCircleReadsItsActualSignedPeriods
