import KnotHolonomy.ProofExecution20261018.Task0302PortTwoCore

/-! Actual closed cap2 raw(-epsilon) and actual active2 physical1 core coordinates.
These regional coordinate identities assert no north-fibre count or original numeric value. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.PortTwoCoordinates
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertBandLocalGeometry DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistCrossingIndex OffDiagonalTenShear
variable (m : ℕ) (hm : 0 < m)

private theorem port_two_y : portY m hm 2 = -2 := by
  change physicalTranslation m (endBox m hm 2) 1 = -2
  rw [endBox_eq_vector]
  norm_num [physicalTranslation]

/-- The original generated unit normal and original raw time are used on the full closed cap2. -/
theorem capTwo_rawNormalOffset_coordinates (ε y : ℝ)
    (hy : y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2)) :
    KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
        (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y))) =
      ![portX m hm 2 y + ε / Real.sqrt (1 + (deriv (endClock m hm 2) y)^2),
        -2 + y - ε * deriv (endClock m hm 2) y / Real.sqrt (1 + (deriv (endClock m hm 2) y)^2), 0] := by
  have hY := port_two_y m hm
  have hb : (bowlBoundaryCircle m hm (portSource m hm 2 y) :
      DoubleTwistSeifertPositiveBandSurface.Space) = ![portX m hm 2 y, -2 + y, 0] := by
    rw [bowlBoundaryCircle_port_axis m hm 2 y hy, ← portGraph_fold_axis]
    simp only [portGraph, hY]
  have hn : positiveUnitNormal m hm
      (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y))) =
      normalized3 ![-1, deriv (endClock m hm 2) y, 0] := by
    change positiveUnitNormalAmbient m hm
      (bowlBoundaryCircle m hm (portSource m hm 2 y) : DoubleTwistSeifertPositiveBandSurface.Space) = _
    rw [positiveUnitNormalAmbient_eq_bowl m hm _
      (bowlBoundaryCircle m hm (portSource m hm 2 y)).property,
      bowlOrientedNormalAmbient, bowlGeneratedOrientationSign_eq_one, one_smul,
      bowlBoundaryCircle_port_axis m hm 2 y hy, bowlNormalAmbient_port_axis m hm 2 y hy]
    norm_num [insideSign, attachingSides, SmoothTwistBox.strandSign]
  have hd : dot3 (![-1, deriv (endClock m hm 2) y, 0] :
      DoubleTwistSeifertPositiveBandSurface.Space) ![-1, deriv (endClock m hm 2) y, 0] =
      1 + (deriv (endClock m hm 2) y)^2 := by
    simp [dot3, Fin.sum_univ_succ, pow_two]
  change (bowlBoundaryCircle m hm (portSource m hm 2 y) :
    DoubleTwistSeifertPositiveBandSurface.Space) + (-ε) • positiveUnitNormal m hm
      (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y))) = _
  rw [hb, hn, normalized3, hd]
  ext i
  fin_cases i <;> simp [div_eq_mul_inv] <;> ring <;> simp

/-- Actual active2 seed coordinates, with the same original closed core clock and original angle. -/
theorem portTwoRemoved_physicalCore1_active_coordinates (t : unitInterval)
    (ht : familyRibbon m hm 1 (positiveHeight m hm)
      (bandRectangleHomeomorph m hm (t, zeroWidth)) ∈ activeTube m hm 2) :
    let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
    let q := bandPortCoordinates m hm 2 1 x
    let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 2)
      (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
      (Real.smoothTransition (2 * (1 : ℝ))) q
    q 0 = 0 ∧ q 2 = 0 ∧ q 1 ≤ 0 ∧ θ ∈ Icc (-Real.pi / 2) 0 ∧
      portTwoShearRemoval m hm 1
          (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) =
        ![portX m hm 2 0 - Real.cos θ * q 1, -2, Real.sin θ * q 1] := by
  let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
  let q := bandPortCoordinates m hm 2 1 x
  let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 2)
    (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
    (Real.smoothTransition (2 * (1 : ℝ))) q
  change q 0 = 0 ∧ q 2 = 0 ∧ q 1 ≤ 0 ∧ θ ∈ Icc (-Real.pi / 2) 0 ∧
    portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) =
      ![portX m hm 2 0 - Real.cos θ * q 1, -2, Real.sin θ * q 1]
  have hx : x ∈ trimmedBandSource m hm := (bandRectangleHomeomorph m hm (t, zeroWidth)).property
  have hw : x 1 = 0 := by
    change (bandRectangleHomeomorph m hm (t, zeroWidth) : DoubleTwistSeifertPositiveBandSurface.E2) 1 = 0
    have hr : (bandRectangleHomeomorph m hm (t, zeroWidth) :
        DoubleTwistSeifertPositiveBandSurface.E2) = bandRectanglePoint m hm (t, zeroWidth) :=
      bandRectangleHomeomorph_formula m hm (t, zeroWidth)
    rw [hr]
    exact bandRectanglePoint_width m hm (t, zeroWidth)
  have hq0 : q 0 = 0 := by
    change bandPortCoordinates m hm 2 1 x 0 = 0
    rw [bandPort_axial_eq m hm 2 1 x hx ht]
    simp only [physicalY, hw, zero_mul]
  have hq2 : q 2 = 0 := (bandPort_profiles_height_zero m hm 2 1 x hx ht).2.2.2.2
  have hq1 : q 1 ≤ 0 := bandPort_radial_nonpos m hm 2 1 x hx ht
  have hθ : θ ∈ Icc (-Real.pi / 2) 0 := rawRotation_angle_bounds m hm 2 1 q
  have hr0 : rawRotation m hm 2 1 q 0 = 0 := by
    simpa only [rawRotation, SupportedNormalTubeRotation.rotate_y] using hq0
  have hr1 : rawRotation m hm 2 1 q 1 = Real.cos θ * q 1 := by
    change Real.cos θ * q 1 - Real.sin θ * q 2 = _
    rw [hq2, mul_zero, sub_zero]
  have hr2 : rawRotation m hm 2 1 q 2 = Real.sin θ * q 1 := by
    change Real.sin θ * q 1 + Real.cos θ * q 2 = _
    rw [hq2, mul_zero, add_zero]
  have he : portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) =
      frame m hm 2 (attachingSides 2) (rawRotation m hm 2 1 q) := by
    change portTwoShearRemoval m hm 1 (positivePortMap m hm (1,
      familyRibbon m hm 1 (positiveHeight m hm) x)) = _
    exact final_on_reserved2 m hm _ (activeTube_subset_reserved m hm 2 ht)
  refine ⟨hq0, hq2, hq1, hθ, ?_⟩
  rw [he]
  change ![portX m hm 2 (rawRotation m hm 2 1 q 0) +
      SmoothTwistBox.strandSign (attachingSides 2) * rawRotation m hm 2 1 q 1,
      portY m hm 2 + rawRotation m hm 2 1 q 0, rawRotation m hm 2 1 q 2] = _
  rw [hr0, hr1, hr2, port_two_y]
  ext i
  fin_cases i <;> norm_num [attachingSides, SmoothTwistBox.strandSign] <;> ring

#check capTwo_rawNormalOffset_coordinates
#check portTwoRemoved_physicalCore1_active_coordinates
#print axioms capTwo_rawNormalOffset_coordinates
#print axioms portTwoRemoved_physicalCore1_active_coordinates
#print capTwo_rawNormalOffset_coordinates
#print portTwoRemoved_physicalCore1_active_coordinates
end KnotHolonomy.ProofExecution20261018.Task0302.PortTwoCoordinates
