import KnotHolonomy.ProofExecution20261113.OriginalGlobalRegularNormalIsUniquelyDeterminedByItsActualPhysicalQuotient
import KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
import KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection
import KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalHasItsActualInverseCircleWinding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold ComplexConjugate InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalBranchNormalBlowdownReadsItsActualOrderedCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalReadsItsActualBlowdownSection
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open scoped unitInterval
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalHasItsActualInverseCircleWinding
open KnotHolonomy.ProofExecution20261113.OriginalGlobalRegularNormalIsUniquelyDeterminedByItsActualPhysicalQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalUniqueGlobalRegularNormalHasItsActualTwoBranchWinding

variable {K : Representative}

private abbrev branchPoint (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) (u : ℂ) :=
  (sourceSheetComplexChart d y b).symm u

private abbrev physicalRead (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) (u : ℂ) :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ (branchTarget d y b) (u, 0)).inverse

private theorem physical_read_exact_kernel (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    (physicalRead d y b u).toLinearMap.ker = immersedTangentImage d (branchPoint d y b u) :=
  ((the_actual_positive_disk_normal_has_its_unique_inverse_branch_coefficient d y b).2 u hu).2.2.1

private def quotientPhysicalRead (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    ImmersedNormal d (branchPoint d y b u) →ₗ[ℝ] ℂ :=
  (immersedTangentImage d (branchPoint d y b u)).liftQ (physicalRead d y b u).toLinearMap
    (physical_read_exact_kernel d y b u hu).ge

/-- The winding coordinate is defined from the actual selected normal
equivalence and the original transverse physical reading, not a new loop. -/
private def nativeFiberCoordinate (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target)
    (L : ProperNormal d (branchPoint d y b u) ≃L[ℝ] ImmersedNormal d (branchPoint d y b u)) :
    ProperNormal d (branchPoint d y b u) → ℂ := fun ξ =>
  u⁻¹ * quotientPhysicalRead d y b u hu (L ξ)

private theorem quotient_physical_read_injective (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (u : ℂ) (hu : u ∈ (sourceSheetComplexChart d y b).target) :
    Injective (quotientPhysicalRead d y b u hu) := by
  let T := immersedTangentImage d (branchPoint d y b u)
  have hker := physical_read_exact_kernel d y b u hu
  intro ξ η h
  obtain ⟨v, rfl⟩ := T.mkQ_surjective ξ
  obtain ⟨z, rfl⟩ := T.mkQ_surjective η
  change physicalRead d y b u v = physicalRead d y b u z at h
  apply (Submodule.Quotient.eq T).mpr
  change v - z ∈ immersedTangentImage d (branchPoint d y b u)
  rw [← hker, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact h

/-- For every chart-normal class its coordinate is exactly the original
transverse coefficient, read through the selected equivalence and derivative. -/
private theorem coordinate_is_the_actual_transverse_inverse (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) (u : ℂ)
    (hu : u ∈ (sourceSheetComplexChart d y b).target) (hne : u ≠ 0)
    (L : ProperNormal d (branchPoint d y b u) ≃L[ℝ] ImmersedNormal d (branchPoint d y b u)) :
    let p := branchPoint d y b u
    let g := orderedBranchInverse d y b
    let E := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u, 0)
    (∀ v : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
      L ((properTangentImage d p).mkQ v) =
        (immersedTangentImage d p).mkQ (blowdownDifferential d p v)) →
    (∀ v : ℂ × ℂ, blowdownDifferential d p (E v) = fderiv ℝ (globalBlowdown d ∘ g) (u, 0) v) →
    Bijective (nativeFiberCoordinate d y b u hu L) ∧
    ∀ w : ℂ, nativeFiberCoordinate d y b u hu L ((properTangentImage d p).mkQ (E (0, w))) = w := by
  intro p g E hphys hg
  have hlocal := (the_actual_positive_disk_normal_has_its_unique_inverse_branch_coefficient d y b).2 u hu
  have hi : Injective (nativeFiberCoordinate d y b u hu L) := by
    intro ξ η he
    apply L.injective
    apply quotient_physical_read_injective d y b u hu
    apply mul_left_cancel₀ (inv_ne_zero hne)
    exact he
  have hvalue : ∀ w : ℂ, nativeFiberCoordinate d y b u hu L
      ((properTangentImage d p).mkQ (E (0, w))) = w := by
    intro w
    change u⁻¹ * quotientPhysicalRead d y b u hu
      (L ((properTangentImage d p).mkQ (E (0, w)))) = w
    have hforward : L ((properTangentImage d p).mkQ (E (0, w))) =
        (immersedTangentImage d p).mkQ (fderiv ℝ (globalBlowdown d ∘ g) (u, 0) (0, w)) :=
      (hphys (E (0, w))).trans
        (congrArg (fun z : E4 => (immersedTangentImage d p).mkQ z) (hg (0, w)))
    have hread : physicalRead d y b u
        (fderiv ℝ (globalBlowdown d ∘ g) (u, 0) (0, w)) = u * w :=
      hlocal.2.2.2.2.2.1 w
    calc
      _ = u⁻¹ * quotientPhysicalRead d y b u hu
          ((immersedTangentImage d p).mkQ (fderiv ℝ (globalBlowdown d ∘ g) (u, 0) (0, w))) :=
        congrArg (fun ξ : ImmersedNormal d p => u⁻¹ * quotientPhysicalRead d y b u hu ξ) hforward
      _ = u⁻¹ * (u * w) := congrArg (fun z : ℂ => u⁻¹ * z) hread
      _ = w := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  exact ⟨⟨hi, fun w => ⟨(properTangentImage d p).mkQ (E (0, w)), hvalue w⟩⟩, hvalue⟩

private theorem actual_canonical_coordinate_reads_positive_vector
    (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) (u : ℂ)
    (hu : u ∈ (sourceSheetComplexChart d y b).target)
    (hp : d.map (branchPoint d y b u : E2) ∉ doubleImages d.map) :
    let p := branchPoint d y b u
    nativeFiberCoordinate d y b u hu (normalBlowdown d p hp) (actualPositiveNormal d p hp) =
      u⁻¹ * branchNumerator d y b u := by
  intro p
  have h := the_regular_normal_blowdown_reads_the_original_differential_and_positive_vector d p hp
  change u⁻¹ * quotientPhysicalRead d y b u hu
    (normalBlowdown d p hp (actualPositiveNormal d p hp)) = _
  rw [h.2.1]
  rfl

private abbrev positiveClock (r : ℝ) (t : I) : ℂ :=
  (r : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)

private theorem positive_clock_nonzero (r : ℝ) (hr : 0 < r) (t : I) : positiveClock r t ≠ 0 := by
  have hnorm : ‖positiveClock r t‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  intro hz
  rw [hz, norm_zero] at hnorm
  exact hr.ne' hnorm.symm

private theorem positive_clock_mem_chart (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (r : ℝ) (hr : 0 < r) (hrR : r < (disjointDoublePointSites d y).radius) (t : I) :
    positiveClock r t ∈ (sourceSheetComplexChart d y b).target := by
  change positiveClock r t ∈ Metric.ball 0 (disjointDoublePointSites d y).radius
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  exact hrR

/-- Every point of the puncture is reached in its own positive-radius
original branch clock, without shrinking the branch or changing generator. -/
private theorem positive_clock_at_actual_point (u : ℂ) :
    ∃ t : I, positiveClock ‖u‖ t = u := by
  let a := Complex.arg u
  let θ := if 0 ≤ a then a else a + 2 * Real.pi
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hb : 0 ≤ θ ∧ θ ≤ 2 * Real.pi := by
    by_cases h : 0 ≤ a
    · have ha : a ≤ Real.pi := Complex.arg_le_pi u
      rw [show θ = a by simp only [θ, ite_eq_left h]]
      exact ⟨h, by linarith [Real.pi_pos]⟩
    · have ha : -Real.pi < a := Complex.neg_pi_lt_arg u
      rw [show θ = a + 2 * Real.pi by simp only [θ, ite_eq_right h]]
      exact ⟨by linarith [Real.pi_pos], by linarith [lt_of_not_ge h]⟩
  let t : I := ⟨θ / (2 * Real.pi), div_nonneg hb.1 hp.le, (div_le_one hp).2 hb.2⟩
  have ht : 2 * Real.pi * (t : ℝ) = θ := by
    change (2 * Real.pi) * (θ / (2 * Real.pi)) = θ
    rw [← mul_div_assoc, mul_div_cancel_left₀ θ hp.ne']
  have hθ : Circle.exp θ = Circle.exp a := by
    by_cases h : 0 ≤ a
    · simp only [θ, ite_eq_left h]
    · simp only [θ, ite_eq_right h, Circle.exp_add_two_pi]
  refine ⟨t, ?_⟩
  change (‖u‖ : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) = u
  rw [ht, hθ, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I u

theorem the_unique_actual_global_regular_normal_has_negative_winding_on_both_punctured_branches :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let PT := fun p : PuncturedSource d =>
    LinearMap.range (mfderiv (𝓡∂ 2) (𝓡∂ 4) (globalProperTransform d) p).toLinearMap
  let IT := fun p : PuncturedSource d =>
    LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
  let D := fun p : PuncturedSource d =>
    mvfderiv (𝓡∂ 4) (globalBlowdown d) (globalProperTransform d p)
  let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
  ∃ (L : ∀ (p : PuncturedSource d), d.map (p : E2) ∉ doubleImages d.map →
        (TangentSpace (𝓡∂ 4) (globalProperTransform d p) ⧸ PT p) ≃L[ℝ] (E4 ⧸ IT p))
    (S : ∀ (p : PuncturedSource d), d.map (p : E2) ∉ doubleImages d.map →
        TangentSpace (𝓡∂ 4) (globalProperTransform d p) ⧸ PT p),
    (∀ (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map),
      (∀ v : TangentSpace (𝓡∂ 4) (globalProperTransform d p),
        L p hp ((PT p).mkQ v) = (IT p).mkQ (D p v)) ∧
      L p hp (S p hp) = (IT p).mkQ (F (p : E2) (basis2 0)) ∧ S p hp ≠ 0) ∧
    (∀ (p : PuncturedSource d) (hp : d.map (p : E2) ∉ doubleImages d.map),
      normalBlowdown d p hp = L p hp ∧ actualPositiveNormal d p hp = S p hp) ∧
    ∀ (y : ActualDoublePoint d) (b : Bool),
      let c := sourceSheetComplexChart d y b
      let g := orderedBranchInverse d y b
      let E := fun u : ℂ => mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) g (u, 0)
      let R := fun u : ℂ => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
        (fderiv ℝ (branchTarget d y b) (u, 0)).inverse
      let h := fun u : ℂ => R u (F (c.symm u : E2) (basis2 0))
      let coord := fun (u : ℂ) (hu : u ∈ c.target)
        (hp : d.map (c.symm u : E2) ∉ doubleImages d.map)
        (ξ : TangentSpace (𝓡∂ 4) (globalProperTransform d (c.symm u)) ⧸ PT (c.symm u)) =>
        u⁻¹ * ((IT (c.symm u)).liftQ (R u).toLinearMap
          (((the_actual_positive_disk_normal_has_its_unique_inverse_branch_coefficient
            d y b).2 u hu).2.2.1).ge) (L (c.symm u) hp ξ)
      ContinuousOn (fun u : ℂ => u⁻¹ * h u) (c.target \ {0}) ∧
      (∀ (u : ℂ) (hu : u ∈ c.target) (_hne : u ≠ 0),
        ∃ t : I, (‖u‖ : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) = u ∧
          ∃ hp : d.map (c.symm u : E2) ∉ doubleImages d.map,
            (c.symm u : E2) ∈ interior (PuncturedSource d) ∧
            (∀ (side : Bool) (a : ℝ), c.symm u ≠ properSourceBoundaryCurve d side a) ∧
            g (u, 0) = globalProperTransform d (c.symm u) ∧
            (∀ v : ℂ × ℂ, D (c.symm u) (E u v) = fderiv ℝ (globalBlowdown d ∘ g) (u, 0) v) ∧
            Bijective (coord u hu hp) ∧
            (∀ v : ℂ, coord u hu hp ((PT (c.symm u)).mkQ (E u (0, v))) = v) ∧
            (∀ v : ℂ, (PT (c.symm u)).mkQ (E u (0, v)) = S (c.symm u) hp ↔ v = u⁻¹ * h u) ∧
            coord u hu hp (S (c.symm u) hp) = u⁻¹ * h u ∧ u⁻¹ * h u ≠ 0) ∧
      ∀ (r : ℝ), 0 < r → r < (disjointDoublePointSites d y).radius →
        let u := fun t : I => (r : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)
        let p := fun t : I => c.symm (u t)
        ∃ (hu : ∀ t : I, u t ∈ c.target)
          (hreg : ∀ t : I, d.map (p t : E2) ∉ doubleImages d.map),
          let w := fun t : I => coord (u t) (hu t) (hreg t) (S (p t) (hreg t))
          (∀ t : I, u t ≠ 0 ∧ (p t : E2) ∈ interior (PuncturedSource d) ∧
            (∀ (side : Bool) (a : ℝ), p t ≠ properSourceBoundaryCurve d side a) ∧
            w t = (u t)⁻¹ * h (u t) ∧ w t ≠ 0 ∧
            (PT (p t)).mkQ (E (u t) (0, w t)) = S (p t) (hreg t)) ∧
          ∃ loop inverse_clock : Path (1 : Circle) 1,
            (∀ t : I, (loop t : ℂ) = (‖w t‖⁻¹ • w t) * (‖w 0‖⁻¹ • w 0)⁻¹ ∧
              (inverse_clock t : ℂ) = (r : ℂ) * (u t)⁻¹) ∧
            loop.Homotopic inverse_clock ∧
            circlePi1EquivInt (FundamentalGroup.fromPath ⟦loop⟧) = Multiplicative.ofAdd (-1 : ℤ) := by
  intro K d PT IT D F
  obtain ⟨L, S, Hreg, Hbranch, Hunique, _⟩ :=
    the_same_actual_regular_normal_and_equivalence_are_uniquely_determined d
  have Hcanonical := Hunique (normalBlowdown d) (actualPositiveNormal d) (by
    intro p hp
    have h0 := the_regular_normal_blowdown_reads_the_original_differential_and_positive_vector d p hp
    exact ⟨h0.1, h0.2.1⟩)
  refine ⟨L, S, Hreg, Hcanonical.1, ?_⟩
  intro y b c g E R h coord
  have Hcoefficient := the_actual_positive_disk_normal_has_its_unique_inverse_branch_coefficient d y b
  have Hwind := the_actual_off_center_positive_disk_normal_has_inverse_clock_winding d y b
  have Hread : ∀ (u : ℂ) (hu : u ∈ c.target)
      (hp : d.map (c.symm u : E2) ∉ doubleImages d.map),
      coord u hu hp (S (c.symm u) hp) = u⁻¹ * h u := by
    intro u hu hp
    change nativeFiberCoordinate d y b u hu (L (c.symm u) hp)
      (S (c.symm u) hp) = u⁻¹ * h u
    have hcanon := Hcanonical.1 (c.symm u) hp
    rw [← hcanon.1, ← hcanon.2]
    exact actual_canonical_coordinate_reads_positive_vector d y b u hu hp
  refine ⟨?_, ?_, ?_⟩
  · have hz : ∀ u ∈ c.target \ {0}, u ≠ 0 := by
      intro u hu
      simpa only [mem_singleton_iff] using hu.2
    exact (continuousOn_id.inv₀ hz).mul ((show ContinuousOn h c.target from Hcoefficient.1).mono sdiff_subset)
  · intro u hu hne
    have hr : 0 < ‖u‖ := norm_pos_iff.mpr hne
    have hrR : ‖u‖ < (disjointDoublePointSites d y).radius := by
      change u ∈ Metric.ball 0 (disjointDoublePointSites d y).radius at hu
      simpa only [Metric.mem_ball, dist_zero_right] using hu
    obtain ⟨t, ht⟩ := positive_clock_at_actual_point u
    have hpoint := (Hwind ‖u‖ hr hrR).1 t
    have hp : d.map (c.symm u : E2) ∉ doubleImages d.map := by
      rw [← ht]
      exact hpoint.1
    have hi : (c.symm u : E2) ∈ interior (PuncturedSource d) := by
      rw [← ht]
      exact hpoint.2.1
    have hnotrim : ∀ (side : Bool) (a : ℝ),
        c.symm u ≠ properSourceBoundaryCurve d side a := by
      rw [← ht]
      exact hpoint.2.2.1
    have hbranch := Hbranch y b u hu hne hp
    have htrans := coordinate_is_the_actual_transverse_inverse d y b u hu hne
      (L (c.symm u) hp) (Hreg (c.symm u) hp).1 hbranch.2.1
    exact ⟨t, ht, hp, hi, hnotrim, hbranch.1, hbranch.2.1,
      htrans.1, htrans.2, hbranch.2.2, Hread u hu hp,
      mul_ne_zero (inv_ne_zero hne) (Hcoefficient.2 u hu).1⟩
  · intro r hr hrR u p
    have hN := Hwind r hr hrR
    have hchart : ∀ t : I, u t ∈ c.target :=
      fun t => positive_clock_mem_chart d y b r hr hrR t
    have hreg : ∀ t : I, d.map (p t : E2) ∉ doubleImages d.map := fun t => (hN.1 t).1
    refine ⟨hchart, hreg, ?_⟩
    dsimp only
    let w := fun t : I => coord (u t) (hchart t) (hreg t) (S (p t) (hreg t))
    have hw : ∀ t : I, w t = (u t)⁻¹ * h (u t) :=
      fun t => Hread (u t) (hchart t) (hreg t)
    refine ⟨?_, ?_⟩
    · intro t
      have hne : u t ≠ 0 := positive_clock_nonzero r hr t
      have ht := hN.1 t
      have hbranch := Hbranch y b (u t) (hchart t) hne (hreg t)
      have hnonzero : w t ≠ 0 := by
        rw [hw t]
        exact ht.2.2.2.1
      exact ⟨hne, ht.2.1, ht.2.2.1, hw t, hnonzero,
        (hbranch.2.2 (w t)).mpr (hw t)⟩
    · obtain ⟨_, loop, inverse_clock, hval, _, hh, _, hwnd⟩ := hN.2
      refine ⟨loop, inverse_clock, ?_, hh, hwnd⟩
      intro t
      refine ⟨?_, (hval t).2.2.1⟩
      change (loop t : ℂ) = (‖w t‖⁻¹ • w t) * (‖w 0‖⁻¹ • w 0)⁻¹
      rw [hw t, hw 0]
      exact (hval t).2.1

end KnotHolonomy.ProofExecution20261113.OriginalUniqueGlobalRegularNormalHasItsActualTwoBranchWinding
