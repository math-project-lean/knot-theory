import KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection
import KnotHolonomy.ProofExecution20261113.OriginalBranchNormalCircleReadsItsActualSignedPeriods

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold ComplexConjugate unitInterval
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalCircleReadsItsActualSignedPeriods
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalHasItsActualInverseCircleWinding

private def physicalPhase (z : ℂ) (hz : z ≠ 0) : Circle := by
  refine ⟨‖z‖⁻¹ • z, ?_⟩
  apply mem_sphere_zero_iff_norm.mpr
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private theorem phase_multiplication (v w : ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
    physicalPhase (v * w) (mul_ne_zero hv hw) = physicalPhase v hv * physicalPhase w hw := by
  apply Circle.ext
  change ‖v * w‖⁻¹ • (v * w) = (‖v‖⁻¹ • v) * (‖w‖⁻¹ • w)
  rw [norm_mul, mul_inv, smul_mul_smul_comm]

private abbrev angle (t : I) := 2 * Real.pi * (t : ℝ)

private abbrev circleParameter (r : ℝ) (t : I) : ℂ :=
  (r : ℂ) * (Circle.exp (angle t) : ℂ)

private theorem circleParameter_norm (r : ℝ) (hr : 0 < r) (t : I) :
    ‖circleParameter r t‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

private theorem circleParameter_ends (r : ℝ) :
    circleParameter r 0 = (r : ℂ) ∧ circleParameter r 1 = (r : ℂ) := by
  constructor <;> simp [circleParameter, angle]

private theorem contracting_phases (h : ℂ → ℂ) (r R : ℝ)
    (hr : 0 < r) (hrR : r < R) (hc : ContinuousOn h (Metric.ball 0 R))
    (hn : ∀ u ∈ Metric.ball 0 R, h u ≠ 0) (γ : Path (1 : Circle) 1) :
    ∃ P Q : Path (1 : Circle) 1,
      (∀ t : I,
        (P t : ℂ) = (‖h (circleParameter r t)‖⁻¹ • h (circleParameter r t)) *
          (‖h (circleParameter r 0)‖⁻¹ • h (circleParameter r 0))⁻¹ ∧
        Q t = γ t * P t) ∧ P.Homotopic (Path.refl 1) ∧ Q.Homotopic γ := by
  let L := fun p : I × I => (p.1 : ℝ) • circleParameter r p.2
  have hLcont : Continuous L := by
    have hcirc : Continuous (circleParameter r) :=
      continuous_const.mul (continuous_subtype_val.comp
        (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)))
    exact (continuous_subtype_val.comp continuous_fst).smul (hcirc.comp continuous_snd)
  have hLin : ∀ p, L p ∈ Metric.ball (0 : ℂ) R := by
    intro p
    rw [Metric.mem_ball, dist_zero_right]
    change ‖(p.1 : ℝ) • circleParameter r p.2‖ < R
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1, circleParameter_norm r hr]
    exact (mul_le_of_le_one_left hr.le p.1.property.2).trans_lt hrR
  let v := h ∘ L
  have hv : Continuous v := hc.comp_continuous hLcont hLin
  have hvn : ∀ p, v p ≠ 0 := fun p => hn _ (hLin p)
  let phase := fun p : I × I => physicalPhase (v p) (hvn p)
  have hphase : Continuous phase := by
    exact (((hv.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hvn p)).smul hv)).subtype_mk _
  have hezero : ∀ t : I, phase (0,t) = phase (0,0) := by
    intro t
    apply Circle.ext
    change ‖h ((0 : ℝ) • circleParameter r t)‖⁻¹ • h ((0 : ℝ) • circleParameter r t) =
      ‖h ((0 : ℝ) • circleParameter r 0)‖⁻¹ • h ((0 : ℝ) • circleParameter r 0)
    simp only [zero_smul]
  have heone : ∀ a : I, phase (a,1) = phase (a,0) := by
    intro a
    have hr' := (circleParameter_ends r).2.trans (circleParameter_ends r).1.symm
    apply Circle.ext
    change ‖h ((a : ℝ) • circleParameter r 1)‖⁻¹ • h ((a : ℝ) • circleParameter r 1) =
      ‖h ((a : ℝ) • circleParameter r 0)‖⁻¹ • h ((a : ℝ) • circleParameter r 0)
    rw [hr']
  let rel := fun p : I × I => phase p * (phase (p.1, 0))⁻¹
  have hrel : Continuous rel :=
    hphase.mul ((hphase.comp (continuous_fst.prodMk continuous_const)).inv)
  have hrel0 : ∀ a : I, rel (a,0) = 1 := by intro a; exact mul_inv_cancel _
  have hrel1 : ∀ a : I, rel (a,1) = 1 := by intro a; exact (congrArg
    (fun z => z * (phase (a,0))⁻¹) (heone a)).trans (mul_inv_cancel _)
  have hrelconst : ∀ t : I, rel (0,t) = 1 := by intro t; exact (congrArg
    (fun z => z * (phase (0,0))⁻¹) (hezero t)).trans (mul_inv_cancel _)
  let P : Path (1 : Circle) 1 := {
    toFun := fun t => rel (1,t)
    continuous_toFun := hrel.comp (continuous_const.prodMk continuous_id)
    source' := hrel0 1
    target' := hrel1 1 }
  let Q : Path (1 : Circle) 1 := {
    toFun := fun t => γ t * P t
    continuous_toFun := γ.continuous.mul P.continuous
    source' := by simp
    target' := by simp }
  have hp0 : ∀ t : I,
      (P t : ℂ) = (‖h (circleParameter r t)‖⁻¹ • h (circleParameter r t)) *
        (‖h (circleParameter r 0)‖⁻¹ • h (circleParameter r 0))⁻¹ := by
    intro t
    change (‖h ((1 : ℝ) • circleParameter r t)‖⁻¹ • h ((1 : ℝ) • circleParameter r t)) *
      (‖h ((1 : ℝ) • circleParameter r 0)‖⁻¹ • h ((1 : ℝ) • circleParameter r 0))⁻¹ = _
    simp only [one_smul]
  have horig : (Path.refl (1 : Circle)).Homotopy P := by
    refine {
      toFun := rel
      continuous_toFun := hrel
      map_zero_left := hrelconst
      map_one_left := fun _ => rfl
      prop' := ?_ }
    intro a t ht
    have ht' : t = (0 : I) ∨ t = 1 := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht
    rcases ht' with rfl | rfl
    · exact hrel0 a
    · exact hrel1 a
  have hshift : γ.Homotopy Q := by
    refine {
      toFun := fun p => γ p.2 * rel p
      continuous_toFun := (γ.continuous.comp continuous_snd).mul hrel
      map_zero_left := ?_
      map_one_left := fun _ => rfl
      prop' := ?_ }
    · intro t
      change γ t * rel (0,t) = γ t
      rw [hrelconst, mul_one]
    · intro a t ht
      have ht' : t = (0 : I) ∨ t = 1 := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht
      rcases ht' with rfl | rfl
      · change γ (0 : I) * rel (a,0) = γ (0 : I)
        rw [hrel0, mul_one]
      · change γ (1 : I) * rel (a,1) = γ (1 : I)
        rw [hrel1, mul_one]
  exact ⟨P, Q, fun t => ⟨hp0 t,rfl⟩, ⟨horig.symm⟩, ⟨hshift.symm⟩⟩

-- No assumption that the disk circle is part of the outer or inner global rim.
-- The site's original isolation reads exactly the two exceptional preimages.
private theorem not_double_of_no_exceptional {K : Representative}
    (d : ImmersedDisk K) (p : PuncturedSource d)
    (h : ∀ (y : ActualDoublePoint d) (t : BlowupSphere),
      globalProperTransform d p ≠ globalExceptionalMap d y t) :
    d.map (p : E2) ∉ doubleImages d.map := by
  intro hd
  let y : ActualDoublePoint d := ⟨d.map (p : E2), hd⟩
  let s := disjointDoublePointSites d y
  have hp : d.map (p : E2) = y.val := rfl
  have ht : d.map (p : E2) ∈ s.chart.target := by
    rw [hp, ← s.chart_zero]
    exact s.chart.map_source s.zero_mem
  have hzero : s.chart.symm (d.map (p : E2)) = 0 := by
    rw [hp, ← s.chart_zero]
    exact s.chart.left_inv s.zero_mem
  have he : ∃ b : Bool, p = globalIncidenceSource d y b := by
    rcases s.isolation (p : E2) p.property.1 ht with ⟨_, hfirst⟩ | ⟨_, hsecond⟩
    · have hq : sourcePlane ((p : E2) - s.first) = 0 := hfirst.symm.trans hzero
      have hd' : (p : E2) - s.first = 0 :=
        coordinate_planes_injective.1 (by simpa only [map_zero] using hq)
      exact ⟨false, Subtype.ext (sub_eq_zero.mp hd')⟩
    · have hq : secondPlane ((p : E2) - s.second) = 0 := hsecond.symm.trans hzero
      have hd' : (p : E2) - s.second = 0 :=
        coordinate_planes_injective.2 (by simpa only [map_zero] using hq)
      exact ⟨true, Subtype.ext (sub_eq_zero.mp hd')⟩
  obtain ⟨b,hb⟩ := he
  exact h y _ ((globalProperTransform_eq_exceptional_iff d y p _).mpr ⟨b,hb,rfl⟩)

-- The actual proper transform's source parameter, read forward in the very
-- same native chart and ordered by the same A, has tangent range the first axis.
private theorem proper_source_has_the_actual_ordered_tangent {K : Representative}
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) (u : ℂ)
    (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    let s := disjointDoublePointSites d y
    let c := sourceSheetComplexChart d y b
    let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
    let e := ((sheetComplexChart b).subtypeRestr
      ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
      (globalLocalSiteInclusion_isOpenEmbedding d y)
    fderiv ℝ (fun v => A (e (globalProperTransform d (c.symm v)))) u =
      ContinuousLinearMap.inl ℝ ℂ ℂ := by
  let s := disjointDoublePointSites d y
  let c := sourceSheetComplexChart d y b
  let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
  let e := ((sheetComplexChart b).subtypeRestr
    ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
    (globalLocalSiteInclusion_isOpenEmbedding d y)
  let Iₗ := ContinuousLinearMap.inl ℝ ℂ ℂ
  change fderiv ℝ (fun v => A (e (globalProperTransform d (c.symm v)))) u = Iₗ
  have hval : ∀ v ∈ c.target, e (globalProperTransform d (c.symm v)) = A (v, 0) := by
    intro v hv
    let p := c.symm v
    have hp : p ∈ properTransformSheetOpen d (y, b) := c.map_target hv
    change e (globalProperTransform d p) = A (v, 0)
    rw [globalProperTransform_on_sheet d (y, b) ⟨p, hp⟩]
    change e (globalLocalSiteInclusion d y (properTransformSheetLocal d (y, b) ⟨p, hp⟩)) = _
    unfold e
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    change sheetComplexChart b (siteSourceLift s b (p : E2)) = A (v, 0)
    rw [sheetComplexChart_siteSourceLift]
    have hpc : siteSheetCoordinate s b (p : E2) = v := c.right_inv hv
    rw [hpc]
    simp only [A, map_zero]
  have hgerm : (fun v => A (e (globalProperTransform d (c.symm v)))) =ᶠ[𝓝 u]
      (Iₗ : ℂ → ℂ × ℂ) := by
    filter_upwards [c.open_target.mem_nhds hu] with v hv
    rw [hval v hv]
    change (sheetFiberCorrection s b (sheetFiberCorrection s b v),
      sheetFiberCorrection s b (sheetFiberCorrection s b 0)) = (v, 0)
    rw [sheetFiberCorrection_involutive, sheetFiberCorrection_involutive]
  exact hgerm.fderiv_eq.trans Iₗ.hasFDerivAt.fderiv

/-- A signed local result only. The contracted numerator comes from the same
original positive frame on the filled branch disk; multiplication by the
actual inverse clock gives the transported negative winding on its circle. -/
theorem the_actual_off_center_positive_disk_normal_has_inverse_clock_winding :
    ∀ {K : Representative} (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool),
    let s := disjointDoublePointSites d y
    let c := sourceSheetComplexChart d y b
    let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
    let B := fun q : ℂ × ℂ => if b then A q else q
    let e := ((sheetComplexChart b).subtypeRestr
      ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
      (globalLocalSiteInclusion_isOpenEmbedding d y)
    let G := fun q : ℂ × ℂ => globalBlowdown d (e.symm (A q))
    let C := fun q : ℂ × ℂ => normalizedSiteChart s (complexFour (B q))
    let J := fun u : ℂ => fderiv ℝ C (u, 0)
    let R := fun u : ℂ => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (J u).inverse
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let h := fun u : ℂ => R u (F (c.symm u : E2) (basis2 0))
    ∀ r : ℝ, 0 < r → r < s.radius →
      let u := fun t : I => (r : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)
      let p := fun t => c.symm (u t)
      let w := fun t => (u t)⁻¹ * h (u t)
      (∀ t : I, d.map (p t : E2) ∉ doubleImages d.map ∧
        (p t : E2) ∈ interior (PuncturedSource d) ∧
        (∀ (side : Bool) (a : ℝ), p t ≠ properSourceBoundaryCurve d side a) ∧
        w t ≠ 0 ∧
        fderiv ℝ (fun v => A (e (globalProperTransform d (c.symm v)))) (u t) =
          ContinuousLinearMap.inl ℝ ℂ ℂ ∧
        ∀ v : ℂ,
          let T := LinearMap.range (fderiv ℝ d.map (p t : E2)).toLinearMap
          T.mkQ (fderiv ℝ G (u t, 0) (0, v)) = T.mkQ (F (p t : E2) (basis2 0)) ↔ v = w t) ∧
      ∃ loop_h loop_w inverse_clock : Path (1 : Circle) 1,
        (∀ t : I,
          (loop_h t : ℂ) = (‖h (u t)‖⁻¹ • h (u t)) * (‖h (u 0)‖⁻¹ • h (u 0))⁻¹ ∧
          (loop_w t : ℂ) = (‖w t‖⁻¹ • w t) * (‖w 0‖⁻¹ • w 0)⁻¹ ∧
          (inverse_clock t : ℂ) = (r : ℂ) * (u t)⁻¹ ∧ loop_w t = inverse_clock t * loop_h t) ∧
        loop_h.Homotopic (Path.refl 1) ∧ loop_w.Homotopic inverse_clock ∧
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop_h⟧) = Multiplicative.ofAdd (0 : ℤ) ∧
        circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop_w⟧) = Multiplicative.ofAdd (-1 : ℤ) := by
  intro K d y b
  classical
  let s := disjointDoublePointSites d y
  let c := sourceSheetComplexChart d y b
  let A := fun q : ℂ × ℂ => (sheetFiberCorrection s b q.2, sheetFiberCorrection s b q.1)
  let B := fun q : ℂ × ℂ => if b then A q else q
  let e := ((sheetComplexChart b).subtypeRestr
    ⟨globalExceptionalLocal d y (northSphere 0)⟩).lift_openEmbedding
    (globalLocalSiteInclusion_isOpenEmbedding d y)
  let G := fun q : ℂ × ℂ => globalBlowdown d (e.symm (A q))
  let C := fun q : ℂ × ℂ => normalizedSiteChart s (complexFour (B q))
  let J := fun u : ℂ => fderiv ℝ C (u, 0)
  let R := fun u : ℂ => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (J u).inverse
  let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
  let h := fun u : ℂ => R u (F (c.symm u : E2) (basis2 0))
  have hM := the_actual_positive_disk_normal_has_its_unique_inverse_branch_coefficient d y b
  have hc : ContinuousOn h (Metric.ball 0 s.radius) := hM.1
  have hn : ∀ v ∈ Metric.ball (0 : ℂ) s.radius, h v ≠ 0 := fun v hv => (hM.2 v hv).1
  dsimp only
  intro r hr hrR
  let u := circleParameter r
  let w := fun t : I => (u t)⁻¹ * h (u t)
  have hu : ∀ t, u t ∈ c.target := by
    intro t
    change u t ∈ Metric.ball (0 : ℂ) s.radius
    rw [Metric.mem_ball, dist_zero_right, circleParameter_norm r hr]
    exact hrR
  have hU : ∀ t, u t ≠ 0 := by
    intro t h0
    have ht := circleParameter_norm r hr t
    change ‖u t‖ = r at ht
    rw [h0,norm_zero] at ht
    exact hr.ne' ht.symm
  have hw : ∀ t, w t ≠ 0 :=
    fun t => mul_ne_zero (inv_ne_zero (hU t)) (hn _ (hu t))
  have hcN := the_actual_branch_normal_circle_has_its_signed_forward_and_inverse_periods d y b r hr hrR
  obtain ⟨_, hInterior, hRim, hExcept, hUform, _, _, _, _, hClass⟩ := hcN
  obtain ⟨_, γ, hγ, _, hγClass⟩ := hClass
  refine ⟨?_, ?_⟩
  · intro t
    have hExt := hExcept (angle t)
    have hNo := not_double_of_no_exceptional d (c.symm (u t)) hExt
    exact ⟨hNo, hInterior (angle t), hRim (angle t), hw t,
      proper_source_has_the_actual_ordered_tangent d y b (u t) (hu t),
      (hM.2 (u t) (hu t)).2.2.2.2.2.2 (hU t)⟩
  have hγval : ∀ t : I, (γ t : ℂ) = (r : ℂ) * (u t)⁻¹ := by
    intro t
    have hz := (hUform (angle t)).1
    simpa only [hz] using (hγ t).2
  obtain ⟨P, Q, hPQ, hP, hQ⟩ := contracting_phases h r s.radius hr hrR hc hn γ
  have hγ' : ∀ t : I, γ t = physicalPhase ((u t)⁻¹) (inv_ne_zero (hU t)) := by
    intro t
    apply Circle.ext
    change (γ t : ℂ) = ‖(u t)⁻¹‖⁻¹ • (u t)⁻¹
    rw [hγval, norm_inv, inv_inv, circleParameter_norm r hr, Complex.real_smul]
  have hPhaseFactor : ∀ t : I,
      physicalPhase (w t) (hw t) = γ t * physicalPhase (h (u t)) (hn _ (hu t)) := by
    intro t
    rw [hγ']
    exact phase_multiplication _ _ (inv_ne_zero (hU t)) (hn _ (hu t))
  have hPfactor : ∀ t : I, P t =
      physicalPhase (h (u t)) (hn _ (hu t)) * (physicalPhase (h (u 0)) (hn _ (hu 0)))⁻¹ := by
    intro t
    apply Circle.ext
    exact (hPQ t).1
  have hQbased : ∀ t : I, Q t =
      physicalPhase (w t) (hw t) * (physicalPhase (w 0) (hw 0))⁻¹ := by
    intro t
    rw [(hPQ t).2, hPfactor, hPhaseFactor t, hPhaseFactor (0 : I), γ.source,
      one_mul, mul_assoc]
  have heq : (⟦Q⟧ : Path.Homotopic.Quotient (1 : Circle) 1) = ⟦γ⟧ :=
    Path.Homotopic.Quotient.eq.mpr hQ
  have heq0 : (⟦P⟧ : Path.Homotopic.Quotient (1 : Circle) 1) = ⟦Path.refl 1⟧ :=
    Path.Homotopic.Quotient.eq.mpr hP
  refine ⟨P, Q, γ, fun t => ⟨(hPQ t).1, ?_, hγval t, (hPQ t).2⟩, hP, hQ, ?_, ?_⟩
  · exact congrArg (fun z : Circle => (z : ℂ)) (hQbased t)
  · rw [heq0]
    exact map_one circlePi1EquivInt
  · rw [heq]
    exact hγClass

end KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalHasItsActualInverseCircleWinding
