import KnotHolonomy.ProofExecution20261018.Task0302CapTwoHorizontal

/-! Actual closed-core clock, radial coordinate, and the transition annulus under
 the two original horizontal equalities. No north-hit existence or count is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.CapTwoClock
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertBandLocalGeometry
open DoubleTwistSeifertPositiveBandPreparation DoubleTwistSeifertGlobalPortSources
open OffDiagonalTenShear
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

private theorem quarterAngle_two_zero : quarterAngle m hm 2 0 = Real.pi / 2 := by
  have ha := DoubleTwistSeifertPositivePortMotion.axialCutoff_one m hm 2 0 (by
    rw [abs_zero]
    dsimp [axialPlateauRadius]
    linarith [endRadius_pos m hm (2 : Fin 4), axialPad_pos m hm (2 : Fin 4)])
  simp only [quarterAngle, ha, mul_one]

/-- The original active seed has radial coordinate equal to minus its actual affine clock. -/
theorem active_capTwo_clock_coordinates (t : unitInterval) :
    let Δ := lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth
    let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
    let q := bandPortCoordinates m hm 2 1 x
    let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 2)
      (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
      (Real.smoothTransition (2 * (1 : ℝ))) q
    0 < Δ ∧ (familyRibbon m hm 1 (positiveHeight m hm) x ∈ activeTube m hm 2 →
      q 1 = -(Δ * (t : ℝ)) ∧
      SupportedNormalTubeRotation.radiusSq q = (Δ * (t : ℝ))^2 ∧
      θ = -(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff
        (rootRadius m hm) ((Δ * (t : ℝ))^2)) := by
  let Δ := lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth
  let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
  let q := bandPortCoordinates m hm 2 1 x
  let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 2)
    (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
    (Real.smoothTransition (2 * (1 : ℝ))) q
  change 0 < Δ ∧ (familyRibbon m hm 1 (positiveHeight m hm) x ∈ activeTube m hm 2 →
    q 1 = -(Δ * (t : ℝ)) ∧
    SupportedNormalTubeRotation.radiusSq q = (Δ * (t : ℝ))^2 ∧
    θ = -(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff
      (rootRadius m hm) ((Δ * (t : ℝ))^2))
  have hb := widthClock_bounds m hm zeroWidth
  have hΔ : 0 < Δ := by
    dsimp [Δ]
    linarith [hb.2.1, hb.2.2.1, hb.2.2.2.1]
  refine ⟨hΔ, ?_⟩
  intro ht
  have hcoords := PortTwoCoordinates.portTwoRemoved_physicalCore1_active_coordinates m hm t ht
  have hq0 : q 0 = 0 := hcoords.1
  have hq2 : q 2 = 0 := hcoords.2.1
  have hx : x ∈ trimmedBandSource m hm := (bandRectangleHomeomorph m hm (t, zeroWidth)).property
  have hphase := (bandPort_box_clock m hm 2 1 x hx ht).2
  change x 0 = endClock m hm 2 (q 0) + SmoothTwistBox.strandSign (attachingSides 2) * q 1 at hphase
  rw [hq0, endClock_two_zero m hm] at hphase
  norm_num [attachingSides, SmoothTwistBox.strandSign] at hphase
  have hr : (bandRectangleHomeomorph m hm (t, zeroWidth) : DoubleTwistSeifertPositiveBandSurface.E2) =
      bandRectanglePoint m hm (t, zeroWidth) := bandRectangleHomeomorph_formula m hm (t, zeroWidth)
  have hclock : x 0 = firstWidthClock m hm zeroWidth + Δ * (t : ℝ) := by
    change (bandRectangleHomeomorph m hm (t, zeroWidth) : DoubleTwistSeifertPositiveBandSurface.E2) 0 =
      firstWidthClock m hm zeroWidth +
        (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t : ℝ)
    rw [hr, bandRectanglePoint_clock]
  have hq1 : q 1 = -(Δ * (t : ℝ)) := by linarith [hphase, hclock]
  have hrad : SupportedNormalTubeRotation.radiusSq q = (Δ * (t : ℝ))^2 := by
    change (q 1)^2 + (q 2)^2 = _
    rw [hq1, hq2]
    ring
  refine ⟨hq1, hrad, ?_⟩
  change -(Real.smoothTransition (2 * (1 : ℝ))) * quarterAngle m hm 2 (q 0) *
    DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm)
      (SupportedNormalTubeRotation.radiusSq q) = _
  rw [hq0, quarterAngle_two_zero m hm, hrad, show 2 * (1 : ℝ) = 2 by norm_num]
  rw [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
  ring

/-- Horizontal coincidence lies strictly inside the original radial transition annulus. -/
theorem exists_capTwo_horizontal_clock_annulus : ∃ δ : ℝ, 0 < δ ∧
    ∀ ε ∈ Ioo 0 δ, ∀ y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2),
    ∀ t : unitInterval,
      let p := KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
        (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm (portSource m hm 2 y)))
      let c := portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)
      let Δ := lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth
      let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
      let q := bandPortCoordinates m hm 2 1 x
      let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 2)
        (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
        (Real.smoothTransition (2 * (1 : ℝ))) q
      p 0 = c 0 → p 1 = c 1 → y = 0 ∧
        familyRibbon m hm 1 (positiveHeight m hm) x ∈ activeTube m hm 2 ∧
        rootRadius m hm / 2 < Δ * (t : ℝ) ∧ Δ * (t : ℝ) < rootRadius m hm ∧
        θ = -(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff
          (rootRadius m hm) ((Δ * (t : ℝ))^2) ∧
        ε = Δ * (t : ℝ) * Real.cos θ ∧
        c - p = ![0, 0, -(Δ * (t : ℝ)) * Real.sin θ] ∧ 0 < (c - p) 2 := by
  obtain ⟨δ, hδ, hhorizontal⟩ := CapTwoHorizontal.exists_capTwo_horizontal_coordinates m hm
  refine ⟨δ, hδ, ?_⟩
  intro ε hε y hy t
  let p := KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
    (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm (portSource m hm 2 y)))
  let c := portTwoShearRemoval m hm 1
    (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)
  let Δ := lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth
  let x : DoubleTwistSeifertPositiveBandSurface.E2 := bandRectangleHomeomorph m hm (t, zeroWidth)
  let q := bandPortCoordinates m hm 2 1 x
  let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 2)
    (DoubleTwistSeifertGlobalPortRotation.radialCutoff (rootRadius m hm))
    (Real.smoothTransition (2 * (1 : ℝ))) q
  change p 0 = c 0 → p 1 = c 1 → y = 0 ∧
    familyRibbon m hm 1 (positiveHeight m hm) x ∈ activeTube m hm 2 ∧
    rootRadius m hm / 2 < Δ * (t : ℝ) ∧ Δ * (t : ℝ) < rootRadius m hm ∧
    θ = -(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff
      (rootRadius m hm) ((Δ * (t : ℝ))^2) ∧
    ε = Δ * (t : ℝ) * Real.cos θ ∧
    c - p = ![0, 0, -(Δ * (t : ℝ)) * Real.sin θ] ∧ 0 < (c - p) 2
  intro hp0 hp1
  have hparent := hhorizontal ε hε y hy t hp0 hp1
  change y = 0 ∧ familyRibbon m hm 1 (positiveHeight m hm) x ∈ activeTube m hm 2 ∧
    q 0 = 0 ∧ q 2 = 0 ∧ q 1 < 0 ∧ θ ∈ Ioo (-Real.pi / 2) 0 ∧
    0 < Real.cos θ ∧ ε = -Real.cos θ * q 1 ∧
    c - p = ![0, 0, Real.sin θ * q 1] ∧ 0 < (c - p) 2 at hparent
  rcases hparent with ⟨hy0, hactive, hq0, hq2, hqneg, hθ, hcos, heps, hD, hDpos⟩
  have hclock := (active_capTwo_clock_coordinates m hm t).2 hactive
  change q 1 = -(Δ * (t : ℝ)) ∧
    SupportedNormalTubeRotation.radiusSq q = (Δ * (t : ℝ))^2 ∧
    θ = -(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff
      (rootRadius m hm) ((Δ * (t : ℝ))^2) at hclock
  rcases hclock with ⟨hq1, hrad, hangle⟩
  have ha : 0 < Δ * (t : ℝ) := by linarith [hqneg, hq1]
  have hρ := rootRadius_pos m hm
  have hlower : rootRadius m hm / 2 < Δ * (t : ℝ) := by
    by_contra hn
    have hprod : 0 ≤ (rootRadius m hm / 2 - Δ * (t : ℝ)) *
        (rootRadius m hm / 2 + Δ * (t : ℝ)) := mul_nonneg (by linarith) (by linarith)
    have hs : (Δ * (t : ℝ))^2 ≤ (rootRadius m hm)^2 / 4 := by nlinarith [hprod]
    have hcut := DoubleTwistSeifertGlobalPortRotation.radialCutoff_one
      (rootRadius m hm) hρ ((Δ * (t : ℝ))^2) hs
    rw [hcut, mul_one] at hangle
    linarith [hθ.1]
  have hupper : Δ * (t : ℝ) < rootRadius m hm := by
    by_contra hn
    have hprod : 0 ≤ (Δ * (t : ℝ) - rootRadius m hm) *
        (Δ * (t : ℝ) + rootRadius m hm) := mul_nonneg (by linarith) (by linarith)
    have hs : (rootRadius m hm)^2 ≤ (Δ * (t : ℝ))^2 := by nlinarith [hprod]
    have hcut := DoubleTwistSeifertGlobalPortRotation.radialCutoff_zero
      (rootRadius m hm) hρ ((Δ * (t : ℝ))^2) hs
    rw [hcut, mul_zero] at hangle
    linarith [hθ.2]
  have heps' : ε = Δ * (t : ℝ) * Real.cos θ := by
    rw [hq1] at heps
    nlinarith [heps]
  have hD' : c - p = ![0, 0, -(Δ * (t : ℝ)) * Real.sin θ] := by
    rw [hD, hq1]
    ext i
    fin_cases i <;> simp <;> ring
  exact ⟨hy0, hactive, hlower, hupper, hangle, heps', hD', hDpos⟩

#check active_capTwo_clock_coordinates
#check exists_capTwo_horizontal_clock_annulus
#print axioms active_capTwo_clock_coordinates
#print axioms exists_capTwo_horizontal_clock_annulus
#print active_capTwo_clock_coordinates
#print exists_capTwo_horizontal_clock_annulus
end KnotHolonomy.ProofExecution20261018.Task0302.CapTwoClock
