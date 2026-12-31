import KnotHolonomy.ProofExecution20261018.Task0302ElevenRootChartDifference
import KnotHolonomy.ProofExecution20261018.Task0302ActualRawRootDirections

/-!
# Directional signs of the actual physical-zero whole difference at every root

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

namespace KnotHolonomy.ProofExecution20261018.Task0302.ElevenActualRawRootDirections

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralHurewiczSphereEquator
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine
open ActualBandTransverseFrame ActualPhaseWinding
open ActualStandardBandRoots CollaredStandardRoots ElevenClosedRootPoints
open ElevenGaussFiber ElevenRootChartDifference UniformPhaseBowlAvoidance PhaseBandSeparation

local notation "P" => NorthEquatorPlaneZ
variable (m : ℕ) (hm : 0 < m) (k : Fin m)
local notation "w" => rootPhysicalWidth m hm

/-- The original FIRST half-clock produces a positive factor two at the
same actual physical-zero root. -/
theorem firstBandTime_coordinates (v : P) :
    firstBandTime m hm k v = (standardRoot m hm k : ℝ) +
      2 * (v : TargetLinkingGaussMap.E3) 0 :=
  ElevenClosedRootPoints.firstBandTime_coordinates m hm k v

/-- The original SECOND half-clock uses the same new actual root width. -/
theorem secondBandTime_coordinates (v : P) :
    secondBandTime m hm k v = (secondRootTime m hm k : ℝ) +
      2 * (v : TargetLinkingGaussMap.E3) 1 :=
  ElevenClosedRootPoints.secondBandTime_coordinates m hm k v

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
  have hc := ElevenClosedRootPoints.secondRootTime_clock m hm k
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
      (northYTimeSlope m hm) (standardRoot m hm k : ℝ) :=
  ActualRawRootDirections.negative_cos_hasDerivAt_standardRoot m hm k

/-- This scalar phase theorem is independent of the physical box and width;
its previously verified original phase is used without alteration. -/
theorem negative_cos_eventual_sign :
    ∀ᶠ t in 𝓝 (standardRoot m hm k : ℝ),
      t ≠ (standardRoot m hm k : ℝ) →
        0 < (t - (standardRoot m hm k : ℝ)) * (-Real.cos (clampedAngle m hm t)) :=
  ActualRawRootDirections.negative_cos_eventual_sign m hm k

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

end KnotHolonomy.ProofExecution20261018.Task0302.ElevenActualRawRootDirections
