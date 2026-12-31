import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalIntegerSiteBundle
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalExceptionalDivisorZeros

/-! # Literal exceptional equatorial transitions of the integer bundles

The base loop is the unchanged actual exceptional map. Actual disjoint site
images and the local physical unit frames identify both directions of the
integer bundle cocycle before their lifted winding is computed. Coordinate
and physical-frame directions have opposite signs. The full gates below
passed elaboration before proof development.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ChernSimonsFunctional
variable {K : Representative}

def globalIntegerSiteExceptionalChart (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    GlobalIntegerSiteChartIndex d := by
  classical
  exact fun a => if a = y then some b else none

def globalIntegerSiteExceptionalEquator (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (z : Circle) : GlobalBlowup d := globalExceptionalMap d y (northSphere (z : ℂ))

def globalIntegerSiteEquatorCoordinateMap (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ)
    (y : ActualDoublePoint d) : C(Circle, Circle) := (ContinuousMap.id Circle) ^ n y

def globalIntegerSiteEquatorFrameMap (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ)
    (y : ActualDoublePoint d) : C(Circle, Circle) := (ContinuousMap.id Circle) ^ (-n y)

#check (∀ (d : ImmersedDisk K) (y : ActualDoublePoint d),
  Continuous (globalIntegerSiteExceptionalEquator d y))

#check (∀ (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) (z : Circle),
  globalIntegerSiteExceptionalEquator d y z ∈ globalIntegerSiteBaseSet d
    (globalIntegerSiteExceptionalChart d y b))

#check (∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d) (z : Circle),
  globalIntegerSiteTransitionCoefficient d n (globalIntegerSiteExceptionalChart d y false)
    (globalIntegerSiteExceptionalChart d y true) (globalIntegerSiteExceptionalEquator d y z) =
      (globalIntegerSiteEquatorCoordinateMap d n y z : ℂ))

#check (∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d) (z : Circle),
  globalIntegerSiteTransitionCoefficient d n (globalIntegerSiteExceptionalChart d y true)
    (globalIntegerSiteExceptionalChart d y false) (globalIntegerSiteExceptionalEquator d y z) =
      (globalIntegerSiteEquatorFrameMap d n y z : ℂ))

#check (∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d),
  circleTraceWinding (globalIntegerSiteEquatorCoordinateMap d n y) = n y)

#check (∀ (d : ImmersedDisk K) (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d),
  circleTraceWinding (globalIntegerSiteEquatorFrameMap d n y) = -n y)

/-- The literal exceptional equator is a continuous loop in the unchanged quotient. -/
theorem globalIntegerSiteExceptionalEquator_continuous (d : ImmersedDisk K)
    (y : ActualDoublePoint d) : Continuous (globalIntegerSiteExceptionalEquator d y) :=
  (globalExceptionalMap_continuous d y).comp (northSphere_continuous.comp continuous_subtype_val)

/-- Both actual native site charts contain the chosen exceptional equator. -/
theorem globalIntegerSiteExceptionalEquator_mem_siteChart (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) (z : Circle) :
    globalIntegerSiteExceptionalEquator d y z ∈ globalSiteLineBaseSet d y (some b) := by
  refine ⟨globalExceptionalLocal d y (northSphere (z : ℂ)), ?_, rfl⟩
  cases b
  · have hx : exceptionalPoint (northSphere (z : ℂ)) ∈ northBlowupChart.source := by
      change blowupHeight (northSphere (z : ℂ)) ≠ -1
      exact northSphere_height_ne_neg_one (z : ℂ)
    simpa [globalCompactFormRestrictedChart, compactFormLocalChart, globalExceptionalLocal] using hx
  · have hx : exceptionalPoint (northSphere (z : ℂ)) ∈ southBlowupChart.source := by
      change blowupHeight (northSphere (z : ℂ)) ≠ 1
      exact fun h => Circle.coe_ne_zero z ((northSphere_height_eq_one_iff (z : ℂ)).mp h)
    simpa [globalCompactFormRestrictedChart, compactFormLocalChart, globalExceptionalLocal] using hx

/-- Disjointness of the original site images places every other factor in its exterior chart. -/
theorem globalIntegerSiteExceptionalEquator_mem_chart (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (b : Bool) (z : Circle) :
    globalIntegerSiteExceptionalEquator d y z ∈ globalIntegerSiteBaseSet d
      (globalIntegerSiteExceptionalChart d y b) := by
  classical
  intro a
  by_cases ha : a = y
  · subst a
    simpa [globalIntegerSiteExceptionalChart] using
      globalIntegerSiteExceptionalEquator_mem_siteChart d y b z
  · simp only [globalIntegerSiteExceptionalChart, if_neg ha]
    change globalIntegerSiteExceptionalEquator d y z ∉ globalFormSiteRegion d a
    intro hq
    exact Set.disjoint_left.mp (globalLocalSiteImages_disjoint d a y ha)
      (globalFormSiteRegion_subset_image d a hq)
      (globalExceptionalMap_mem_site d y (northSphere (z : ℂ)))

/-- The reverse site coefficient is computed from the literal physical north and south unit values. -/
theorem globalIntegerSiteExceptionalEquator_site_frame (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (z : Circle) :
    globalSiteLineTransitionCoefficient d y (some true) (some false)
      (globalIntegerSiteExceptionalEquator d y z) = (z : ℂ)⁻¹ := by
  have hn := northSphere_height_ne_neg_one (z : ℂ)
  have hs : blowupHeight (northSphere (z : ℂ)) ≠ 1 :=
    fun h => Circle.coe_ne_zero z ((northSphere_height_eq_one_iff (z : ℂ)).mp h)
  simp only [globalSiteLineTransitionCoefficient, reduceCtorEq, false_and, ite_false]
  change physicalHermitian
    (blowupLocalUnitSection false (globalFormSiteInverse d y (globalExceptionalMap d y (northSphere (z : ℂ))))).val
    (blowupLocalUnitSection true (globalFormSiteInverse d y (globalExceptionalMap d y (northSphere (z : ℂ))))).val = _
  rw [globalFormSiteInverse_exceptional]
  change physicalHermitian (tautologicalNorthUnitSection (northSphere (z : ℂ))).val
    (tautologicalSouthUnitSection (northSphere (z : ℂ))).val = _
  simp only [tautologicalNorthUnitSection, tautologicalSouthUnitSection, dif_pos hn, dif_pos hs,
    northSlope_northSphere, southSlope_northSphere (z : ℂ) (Circle.coe_ne_zero z)]
  rw [tautological_unit_frames_transition (z : ℂ) (Circle.coe_ne_zero z),
    tautological_unit_frame_phase_equator (z : ℂ) (Circle.norm_coe z),
    physicalHermitian_smul_right, physicalHermitian_self, tautologicalNorthUnitValue_norm,
    Complex.ofReal_one, mul_one]

/-- The forward site coordinate coefficient follows from the same actual cocycle and unit frame. -/
theorem globalIntegerSiteExceptionalEquator_site_coordinate (d : ImmersedDisk K)
    (y : ActualDoublePoint d) (z : Circle) :
    globalSiteLineTransitionCoefficient d y (some false) (some true)
      (globalIntegerSiteExceptionalEquator d y z) = (z : ℂ) := by
  have hn := globalIntegerSiteExceptionalEquator_mem_siteChart d y false z
  have hs := globalIntegerSiteExceptionalEquator_mem_siteChart d y true z
  have h := globalSiteLineTransitionCoefficient_comp d y (some false) (some true) (some false)
    (globalIntegerSiteExceptionalEquator d y z) hn hs hn
  rw [globalIntegerSiteExceptionalEquator_site_frame,
    globalSiteLineTransitionCoefficient_self d y (some false) _ hn] at h
  exact ((inv_mul_eq_one₀ (Circle.coe_ne_zero z)).mp h).symm

/-- The finite cocycle product restricts to the actual exponent at the selected exceptional sphere. -/
theorem globalIntegerSiteEquatorCoordinateMap_actual_coefficient (d : ImmersedDisk K)
    (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d) (z : Circle) :
    globalIntegerSiteTransitionCoefficient d n (globalIntegerSiteExceptionalChart d y false)
      (globalIntegerSiteExceptionalChart d y true) (globalIntegerSiteExceptionalEquator d y z) =
        (globalIntegerSiteEquatorCoordinateMap d n y z : ℂ) := by
  classical
  unfold globalIntegerSiteTransitionCoefficient
  change (∏ a : ActualDoublePoint d,
    (globalSiteLineTransitionCoefficient d a (globalIntegerSiteExceptionalChart d y false a)
      (globalIntegerSiteExceptionalChart d y true a) (globalIntegerSiteExceptionalEquator d y z)) ^ n a) =
        (z : ℂ) ^ n y
  rw [Finset.prod_eq_single y]
  · simp [globalIntegerSiteExceptionalChart, globalIntegerSiteExceptionalEquator_site_coordinate]
  · intro a _ hay
    simp [globalIntegerSiteExceptionalChart, hay, globalSiteLineTransitionCoefficient]
  · simp

/-- The physical-frame direction has the inverse integer phase on that same literal equator. -/
theorem globalIntegerSiteEquatorFrameMap_actual_coefficient (d : ImmersedDisk K)
    (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d) (z : Circle) :
    globalIntegerSiteTransitionCoefficient d n (globalIntegerSiteExceptionalChart d y true)
      (globalIntegerSiteExceptionalChart d y false) (globalIntegerSiteExceptionalEquator d y z) =
        (globalIntegerSiteEquatorFrameMap d n y z : ℂ) := by
  classical
  unfold globalIntegerSiteTransitionCoefficient
  change (∏ a : ActualDoublePoint d,
    (globalSiteLineTransitionCoefficient d a (globalIntegerSiteExceptionalChart d y true a)
      (globalIntegerSiteExceptionalChart d y false a) (globalIntegerSiteExceptionalEquator d y z)) ^ n a) =
        (z : ℂ) ^ (-n y)
  rw [Finset.prod_eq_single y]
  · simp [globalIntegerSiteExceptionalChart, globalIntegerSiteExceptionalEquator_site_frame,
      inv_zpow', zpow_neg]
  · intro a _ hay
    simp [globalIntegerSiteExceptionalChart, hay, globalSiteLineTransitionCoefficient]
  · simp

/-- The computed lifted coordinate degree at the actual exceptional equator is the selected integer. -/
theorem globalIntegerSiteEquatorCoordinateMap_degree (d : ImmersedDisk K)
    (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d) :
    circleTraceWinding (globalIntegerSiteEquatorCoordinateMap d n y) = n y := by
  simp [globalIntegerSiteEquatorCoordinateMap, circleTraceWinding_zpow, circleTraceWinding_id]

/-- The lifted degree of the physical unit-frame change has the opposite sign. -/
theorem globalIntegerSiteEquatorFrameMap_degree (d : ImmersedDisk K)
    (n : ActualDoublePoint d → ℤ) (y : ActualDoublePoint d) :
    circleTraceWinding (globalIntegerSiteEquatorFrameMap d n y) = -n y := by
  rw [globalIntegerSiteEquatorFrameMap, circleTraceWinding_zpow, circleTraceWinding_id, mul_one]

end KnotHolonomy.Dots.Development.ImmersedCobordism
