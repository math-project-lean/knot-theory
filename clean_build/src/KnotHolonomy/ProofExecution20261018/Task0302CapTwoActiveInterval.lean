import KnotHolonomy.ProofExecution20261018.Task0302CapTwoClock

/-! The original closed radial interval supplies actual activeTube2 membership.
The raw point is constructed before using any active-premise coordinate theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.CapTwoActiveInterval
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertBandLocalGeometry
open DoubleTwistSeifertPositiveBandPreparation DoubleTwistSeifertGlobalPortSources
open DoubleTwistCrossingIndex OffDiagonalTenShear
variable (m : ℕ) (hm : 0 < m)

private theorem endClock_two_zero : endClock m hm 2 0 = firstWidthClock m hm zeroWidth := by
  have hy : capY (firstRadius m hm) (firstRadius_pos m hm) zeroWidth = 0 :=
    capY_zero (firstRadius m hm) (firstRadius_pos m hm)
  have hc : endClock m hm (firstCapIndex 1) 0 = firstWidthClock m hm zeroWidth := by
    change endClock m hm (firstCapIndex 1) 0 =
      OrientedCrossingSmoothing.actualInverse m (endRoot m hm (firstCapIndex 0))
        (OrientedCrossingSmoothing.capGap (firstRadius m hm) (firstRadius m hm / 2)
          (capY (firstRadius m hm) (firstRadius_pos m hm) zeroWidth))
    rw [endClock_formula, firstEndRadius_eq, hy]
    simp only [firstEndRoot_eq]
  simpa only [firstCapIndex, Matrix.cons_val_one, Matrix.cons_val_zero] using hc

/-- Closed radial interval membership produces the SAME original active seed. -/
theorem capTwo_clock_interval_active (t : unitInterval)
    (ht : (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t : ℝ) ∈
      Icc (rootRadius m hm / 2) (rootRadius m hm)) :
    familyRibbon m hm 1 (positiveHeight m hm)
      (bandRectangleHomeomorph m hm (t, zeroWidth)) ∈ activeTube m hm 2 := by
  let r := (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t : ℝ)
  let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
  let u : DoubleTwistSeifertPositiveBandSurface.Space := ![0, -r, 0]
  have hr : r ∈ Icc (rootRadius m hm / 2) (rootRadius m hm) := ht
  have hρ := rootRadius_pos m hm
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hu : u ∈ rawActiveTube m hm 2 := by
    constructor
    · change (0 : ℝ) ∈ Icc (-axialSupportRadius m hm 2) (axialSupportRadius m hm 2)
      constructor <;> linarith [axialSupportRadius_pos m hm (2 : Fin 4)]
    · change (-r)^2 + (0 : ℝ)^2 ≤ (rootRadius m hm)^2
      have hprod : 0 ≤ (rootRadius m hm - r) * (rootRadius m hm + r) :=
        mul_nonneg (by linarith [hr.2]) (by linarith)
      nlinarith [hprod]
  have hroot : (0, -r) ∈ rootTubeOpen m hm 2 := rawActiveTube_root_margin m hm 2 u hu
  have hrect : (bandRectangleHomeomorph m hm (t, zeroWidth) : DoubleTwistSeifertPositiveBandSurface.E2) =
      bandRectanglePoint m hm (t, zeroWidth) := bandRectangleHomeomorph_formula m hm (t, zeroWidth)
  have hx0 : x 0 = firstWidthClock m hm zeroWidth + r := by
    change (bandRectangleHomeomorph m hm (t, zeroWidth) : DoubleTwistSeifertPositiveBandSurface.E2) 0 =
      firstWidthClock m hm zeroWidth +
        (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t : ℝ)
    rw [hrect, bandRectanglePoint_clock]
  have hx1 : x 1 = 0 := by
    change bandRectanglePoint m hm (t, zeroWidth) 1 = (0 : ℝ)
    exact bandRectanglePoint_width m hm (t, zeroWidth)
  have hside : SmoothTwistBox.strandSign (attachingSides (2 : Fin 4)) = -1 := by
    norm_num [attachingSides, SmoothTwistBox.strandSign]
  have hphase : endPhaseParameter m hm 2 (0, -r) = x 0 := by
    change endClock m hm 2 0 + SmoothTwistBox.strandSign (attachingSides 2) * (-r) = x 0
    rw [endClock_two_zero m hm, hside, hx0]
    ring
  have hheight : positiveHeight m hm (x 0) = 0 := by
    have hh := (rootTube_profiles_zero m hm 2 (0, -r) hroot).2.1
    rw [hphase] at hh
    exact hh
  have hbox : endBox m hm 2 = 1 := endBox_eq_vector m hm 2
  have hX : portX m hm 2 0 = physicalTranslation m 1 0 + firstWidthClock m hm zeroWidth := by
    have he := endClock_two_zero m hm
    change portX m hm 2 0 - physicalTranslation m (endBox m hm 2) 0 =
      firstWidthClock m hm zeroWidth at he
    rw [hbox] at he
    linarith
  have hY : portY m hm 2 = physicalTranslation m 1 1 := by
    change physicalTranslation m (endBox m hm 2) 1 = physicalTranslation m 1 1
    rw [hbox]
  have hframe : familyRibbon m hm 1 (positiveHeight m hm) x =
      DoubleTwistSeifertGlobalPortSources.frame m hm 2 (attachingSides 2) u := by
    ext i
    fin_cases i
    · change familyRibbon m hm 1 (positiveHeight m hm) x 0 =
        portX m hm 2 0 + SmoothTwistBox.strandSign (attachingSides 2) * (-r)
      rw [familyRibbon_coordinate_zero, hside, hX, hx0]
      ring
    · change familyRibbon m hm 1 (positiveHeight m hm) x 1 = portY m hm 2 + 0
      rw [familyRibbon_coordinate_one, hx1, hY]
      ring
    · change familyRibbon m hm 1 (positiveHeight m hm) x 2 = (0 : ℝ)
      rw [familyRibbon_coordinate_two, hheight, hx1]
      ring
  apply (mem_activeTube_iff m hm 2 _).mpr
  change DoubleTwistSeifertGlobalPortSources.frameInverse m hm 2 (attachingSides 2)
    (familyRibbon m hm 1 (positiveHeight m hm) x) ∈ rawActiveTube m hm 2
  rw [hframe, DoubleTwistSeifertGlobalPortSources.frameInverse_frame]
  exact hu

/-- Actual removed core coordinates on the closed radial interval, with its actual angle. -/
theorem portTwoRemoved_physicalCore1_interval_coordinates (t : unitInterval)
    (ht : (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t : ℝ) ∈
      Icc (rootRadius m hm / 2) (rootRadius m hm)) :
    let r := (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t : ℝ)
    let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
    let q := bandPortCoordinates m hm 2 1 x
    let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 2)
      (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
      (Real.smoothTransition (2 * (1 : ℝ))) q
    θ = -(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm) (r^2) ∧
      portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) =
        ![portX m hm 2 0 + r * Real.cos θ, -2, -r * Real.sin θ] := by
  let r := (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t : ℝ)
  let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
  let q := bandPortCoordinates m hm 2 1 x
  let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 2)
    (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
    (Real.smoothTransition (2 * (1 : ℝ))) q
  change θ = -(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm) (r^2) ∧
    portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) =
      ![portX m hm 2 0 + r * Real.cos θ, -2, -r * Real.sin θ]
  have hactive := capTwo_clock_interval_active m hm t ht
  have hclock := (CapTwoClock.active_capTwo_clock_coordinates m hm t).2 hactive
  change q 1 = -r ∧ SupportedNormalTubeRotation.radiusSq q = r^2 ∧
    θ = -(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm) (r^2) at hclock
  rcases hclock with ⟨hq1, hrad, hangle⟩
  have hcoords := PortTwoCoordinates.portTwoRemoved_physicalCore1_active_coordinates m hm t hactive
  have hv : portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) =
      ![portX m hm 2 0 - Real.cos θ * q 1, -2, Real.sin θ * q 1] := hcoords.2.2.2.2
  refine ⟨hangle, ?_⟩
  rw [hv, hq1]
  ext i
  fin_cases i <;> simp <;> ring

#check capTwo_clock_interval_active
#check portTwoRemoved_physicalCore1_interval_coordinates
#print axioms capTwo_clock_interval_active
#print axioms portTwoRemoved_physicalCore1_interval_coordinates
#print capTwo_clock_interval_active
#print portTwoRemoved_physicalCore1_interval_coordinates
end KnotHolonomy.ProofExecution20261018.Task0302.CapTwoActiveInterval
