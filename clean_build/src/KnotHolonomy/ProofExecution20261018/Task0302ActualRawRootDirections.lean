import KnotHolonomy.ProofExecution20261018.Task0302RootChartDifference

/-!
# Directional signs of the actual whole Gauss difference at every root

All coordinates belong to the original calibrated north equator plane.
The actual inverse source chart has the original half-band clocks, so its
FIRST full time changes by twice the first plane coordinate and its SECOND
full time changes by twice the second coordinate. The positive scalar
derivative of minus cosine and the actual positive finite-width amplitude
give the first directional sign. On the zero FIRST-coordinate slice the
SECOND displacement is exactly the positive original core speed times its
clock change. No derivative of the finite-width amplitude or FIRST clock
is required, and no local degree or desired integer is an input.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualRawRootDirections

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralHurewiczSphereEquator
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine
open ActualBandTransverseFrame ActualPhaseWinding
open ActualStandardBandRoots CollaredStandardRoots StandardClosedRootPoints
open FlattenedGaussFiber RootChartDifference UniformPhaseBowlAvoidance PhaseBandSeparation

local notation "P" => NorthEquatorPlaneZ
variable (m : ℕ) (hm : 0 < m) (k : Fin m)
local notation "w" => rootPhysicalWidth m hm

private theorem plane_re (v : P) :
    (complexNorthEquatorIsometryZ.symm v).re = (v : TargetLinkingGaussMap.E3) 0 := by
  have h := complexNorthEquatorIsometryZ_coordinates (complexNorthEquatorIsometryZ.symm v) 0
  rw [complexNorthEquatorIsometryZ.apply_symm_apply] at h
  exact h.symm

private theorem plane_im (v : P) :
    (complexNorthEquatorIsometryZ.symm v).im = (v : TargetLinkingGaussMap.E3) 1 := by
  have h := complexNorthEquatorIsometryZ_coordinates (complexNorthEquatorIsometryZ.symm v) 1
  rw [complexNorthEquatorIsometryZ.apply_symm_apply] at h
  exact h.symm

/-- The original FIRST half-clock produces a positive factor two. -/
theorem firstBandTime_coordinates (v : P) :
    firstBandTime m hm k v = (standardRoot m hm k : ℝ) +
      2 * (v : TargetLinkingGaussMap.E3) 0 := by
  unfold firstBandTime rootFirstLift
  rw [plane_re]
  ring

/-- The original SECOND half-clock has the same positive factor two. -/
theorem secondBandTime_coordinates (v : P) :
    secondBandTime m hm k v = (secondRootTime m hm k : ℝ) +
      2 * (v : TargetLinkingGaussMap.E3) 1 := by
  unfold secondBandTime rootSecondLift
  rw [plane_im]
  ring

/-- The actual whole-map difference is the finite-width band/core formula
throughout the internally supplied open source-chart domain. -/
theorem difference_eq_bandCore (v : P) (hv : v ∈ rootBandDomain m hm k) :
    difference m hm k v = r3ToE3 (bandCoreDifference m hm
      (rootFirstBandTime m hm k v hv) (rootSecondBandTime m hm k v hv) (w : ℝ)) := by
  unfold difference
  rw [rootChart_symm_half_times m hm k v hv]
  exact congrArg r3ToE3 (rootDifference_half m hm
    (rootFirstBandTime m hm k v hv) (rootSecondBandTime m hm k v hv))

theorem difference_first_coordinate (v : P) (hv : v ∈ rootBandDomain m hm k) :
    difference m hm k v 0 =
      trimmedClock m hm (rootSecondBandTime m hm k v hv) -
        expandedClock m hm (rootFirstBandTime m hm k v hv) (w : ℝ) := by
  rw [difference_eq_bandCore m hm k v hv, bandCoreDifference_formula]
  rfl

theorem difference_second_coordinate (v : P) (hv : v ∈ rootBandDomain m hm k) :
    difference m hm k v 1 =
      phaseAmplitude m hm (rootFirstBandTime m hm k v hv) (w : ℝ) *
        (-Real.cos (clampedAngle m hm (firstBandTime m hm k v))) := by
  rw [difference_eq_bandCore m hm k v hv, bandCoreDifference_formula]
  change -(phaseAmplitude m hm (rootFirstBandTime m hm k v hv) (w : ℝ) *
    ((CollaredPhaseHomotopy.collaredStandardLoop m hm
      (rootFirstBandTime m hm k v hv) : Circle) : ℂ).re) = _
  rw [(collaredStandardLoop_re_im m hm (rootFirstBandTime m hm k v hv)).1]
  change -(phaseAmplitude m hm (rootFirstBandTime m hm k v hv) (w : ℝ) *
    Real.cos (clampedAngle m hm (firstBandTime m hm k v))) = _
  ring

/-- On the original zero FIRST-coordinate slice, the FIRST band time is
exactly the scalar root, while the SECOND core displacement is affine. -/
theorem difference_first_coordinate_on_slice (v : P)
    (hv : v ∈ rootBandDomain m hm k) (hx : (v : TargetLinkingGaussMap.E3) 0 = 0) :
    difference m hm k v 0 =
      2 * coreClockSpeed m hm * (v : TargetLinkingGaussMap.E3) 1 := by
  have ht : rootFirstBandTime m hm k v hv = standardRoot m hm k := by
    apply Subtype.ext
    change firstBandTime m hm k v = _
    rw [firstBandTime_coordinates, hx]
    ring
  have hs : (rootSecondBandTime m hm k v hv : ℝ) =
      (secondRootTime m hm k : ℝ) + 2 * (v : TargetLinkingGaussMap.E3) 1 :=
    secondBandTime_coordinates m hm k v
  rw [difference_first_coordinate m hm k v hv, ht]
  have hc := trimmedClock_secondRoot m hm k (w : ℝ) (rootPhysicalWidth_bound m hm)
  change firstWidthClock m hm zeroWidth + coreClockSpeed m hm *
    (secondRootTime m hm k : ℝ) = expandedClock m hm (standardRoot m hm k) (w : ℝ) at hc
  change firstWidthClock m hm zeroWidth + coreClockSpeed m hm *
    (rootSecondBandTime m hm k v hv : ℝ) -
      expandedClock m hm (standardRoot m hm k) (w : ℝ) = _
  rw [hs, ← hc]
  ring

/-- The real clamped phase itself supplies a strictly positive transverse
scalar derivative at every explicit root. -/
theorem negative_cos_hasDerivAt_standardRoot :
    HasDerivAt (fun t : ℝ => -Real.cos (clampedAngle m hm t))
      (northYTimeSlope m hm) (standardRoot m hm k : ℝ) := by
  have h := (clampedAngle_hasDerivAt_standardRoot m hm k).cos.neg
  convert h using 1
  rw [(standardRoot_cos_sin m hm k).2]
  unfold northYTimeSlope
  ring

private theorem positive_derivative_eventual_sign {f : ℝ → ℝ} {a f' : ℝ}
    (hf : HasDerivAt f f' a) (hzero : f a = 0) (hpos : 0 < f') :
    ∀ᶠ t in 𝓝 a, t ≠ a → 0 < (t - a) * f t := by
  have hs : ∀ᶠ t in 𝓝[≠] a, 0 < slope f a t :=
    hf.tendsto_slope.eventually (isOpen_Ioi.mem_nhds hpos)
  rw [nhdsWithin, Filter.eventually_inf_principal] at hs
  filter_upwards [hs] with t ht hta
  have hp := ht hta
  rw [slope_def_field, hzero, sub_zero] at hp
  rcases div_pos_iff.mp hp with h | h
  · exact mul_pos h.2 h.1
  · exact mul_pos_of_neg_of_neg h.2 h.1

theorem negative_cos_eventual_sign :
    ∀ᶠ t in 𝓝 (standardRoot m hm k : ℝ),
      t ≠ (standardRoot m hm k : ℝ) →
        0 < (t - (standardRoot m hm k : ℝ)) * (-Real.cos (clampedAngle m hm t)) := by
  apply positive_derivative_eventual_sign (negative_cos_hasDerivAt_standardRoot m hm k)
  · rw [(standardRoot_cos_sin m hm k).1, neg_zero]
  · exact northYTimeSlope_pos m hm

/-- The actual FIRST raw direction has the sign of the original first
source coordinate on an actual two-dimensional neighborhood of zero. -/
theorem difference_eventually_first_sign :
    ∀ᶠ v : P in 𝓝 (0 : P), (v : TargetLinkingGaussMap.E3) 0 ≠ 0 →
      0 < (v : TargetLinkingGaussMap.E3) 0 * difference m hm k v 1 := by
  have htend : Tendsto (firstBandTime m hm k) (𝓝 (0 : P))
      (𝓝 (standardRoot m hm k : ℝ)) := by
    have hc : ContinuousAt (firstBandTime m hm k) (0 : P) :=
      (firstBandTime_continuous m hm k).continuousAt
    simpa only [firstBandTime_zero] using hc.tendsto
  have hs := htend.eventually (negative_cos_eventual_sign m hm k)
  filter_upwards [(rootBandDomain_isOpen m hm k).mem_nhds
    (zero_mem_rootBandDomain m hm k), hs] with v hv hphase hx
  have htime : firstBandTime m hm k v ≠ (standardRoot m hm k : ℝ) := by
    rw [firstBandTime_coordinates]
    intro h
    apply hx
    linarith
  have hsign := hphase htime
  rw [firstBandTime_coordinates] at hsign
  have hscalar : 0 < (v : TargetLinkingGaussMap.E3) 0 *
      (-Real.cos (clampedAngle m hm (firstBandTime m hm k v))) := by
    rw [firstBandTime_coordinates]
    nlinarith [hsign]
  rw [difference_second_coordinate m hm k v hv]
  have hA := phaseAmplitude_pos m hm (rootFirstBandTime m hm k v hv) w
    (rootPhysicalWidth_pos m hm)
  nlinarith [mul_pos hA hscalar]

theorem difference_second_sign_on_slice (v : P) (hv : v ∈ rootBandDomain m hm k)
    (hx : (v : TargetLinkingGaussMap.E3) 0 = 0)
    (hy : (v : TargetLinkingGaussMap.E3) 1 ≠ 0) :
    0 < (v : TargetLinkingGaussMap.E3) 1 * difference m hm k v 0 := by
  rw [difference_first_coordinate_on_slice m hm k v hv hx]
  have h := mul_pos (coreClockSpeed_pos m hm) (sq_pos_of_ne_zero hy)
  nlinarith

/-- Both original-plane triangular signs are supplied internally for the
same actual whole-map raw difference. -/
theorem difference_eventually_directional_sign :
    ∀ᶠ v : P in 𝓝 (0 : P),
      ((v : TargetLinkingGaussMap.E3) 0 ≠ 0 →
        0 < (v : TargetLinkingGaussMap.E3) 0 * difference m hm k v 1) ∧
      ((v : TargetLinkingGaussMap.E3) 0 = 0 →
        (v : TargetLinkingGaussMap.E3) 1 ≠ 0 →
        0 < (v : TargetLinkingGaussMap.E3) 1 * difference m hm k v 0) := by
  filter_upwards [difference_eventually_first_sign m hm k,
    (rootBandDomain_isOpen m hm k).mem_nhds (zero_mem_rootBandDomain m hm k)] with v hfirst hv
  exact ⟨hfirst, difference_second_sign_on_slice m hm k v hv⟩

theorem difference_eventually_positive_directional_sign :
    ∀ᶠ v : P in 𝓝 (0 : P), 0 < difference m hm k v 2 ∧
      ((v : TargetLinkingGaussMap.E3) 0 ≠ 0 →
        0 < (v : TargetLinkingGaussMap.E3) 0 * difference m hm k v 1) ∧
      ((v : TargetLinkingGaussMap.E3) 0 = 0 →
        (v : TargetLinkingGaussMap.E3) 1 ≠ 0 →
        0 < (v : TargetLinkingGaussMap.E3) 1 * difference m hm k v 0) :=
  (difference_eventually_positive m hm k).and (difference_eventually_directional_sign m hm k)

end KnotHolonomy.ProofExecution20261018.Task0302.ActualRawRootDirections
