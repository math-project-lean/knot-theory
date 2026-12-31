import KnotHolonomy.ProofExecution20261018.Task0302ActualBandTransverseFrame

/-!
# Original physical-zero band data for the actual 11 entry

The original carrier basis uses Fin.rev, so the 11 entry uses physical band
zero on both ordered source factors. Both physical bands have the SAME
trimmed rectangle, phase, height and split function. Their pre-bands differ
only by the literal physical translation. The first and last cap radii are
also shared, so the already constructed physical-y rectangle parameters
give an actual strip on physical zero with the exact cap1/cap3 endpoints.

The original supported port inverse cancels the original final port map.
After that cancellation the physical-zero band is the literal translate
of the verified physical-one curve, and their ordered band/core differences
are equal. These statements concern the actual bands. They do not assert
that the whole Bowl, a closed return pair, or the original normal field is
carried to its physical-one counterpart by this translation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ElevenBandTranslation

open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertNegativeBowl DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistSeifertBandLocalGeometry DoubleTwistCrossingIndex
open DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertGlobalPortSources (portGraph)
open ActualBandParallelStrip ActualBandTransverseFrame

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)

/-- The two physical boxes have identical radii at corresponding ends. -/
theorem physical0_endRadius_eq_physical1 (e : Fin 2) :
    endRadius m hm (physicalEnd (0 : Fin 2) e) =
      endRadius m hm (physicalEnd (Fin.rev (0 : Fin 2)) e) := by
  fin_cases e
  · change endRadius m hm (firstCapIndex (0 : Fin 2)) =
      endRadius m hm (firstCapIndex (1 : Fin 2))
    rw [firstEndRadius_eq, firstEndRadius_eq]
  · change endRadius m hm (lastCapIndex (0 : Fin 2)) =
      endRadius m hm (lastCapIndex (1 : Fin 2))
    rw [lastEndRadius_eq, lastEndRadius_eq]

/-- Literal original physical-zero band on the same actual y parameters. -/
def elevenBandStrip : C(unitInterval × PhysicalWidth m hm, PositiveCarrier m hm) :=
  (bandSquare m hm (0 : Fin 2)).comp (rectangleParameters m hm)

theorem elevenBandStrip_continuous : Continuous (elevenBandStrip m hm) :=
  (elevenBandStrip m hm).continuous

/-- End matching uses the actual common radii, not a new reparameterization. -/
theorem elevenBandStrip_end (e : Fin 2) (y : PhysicalWidth m hm) :
    (elevenBandStrip m hm (endpointClock e, y) : R3) =
      portGraph m hm (physicalEnd (0 : Fin 2) e) y := by
  have hw : interpolatedWidth m hm (endpointClock e, y) = sideWidth m hm e y := by
    apply Subtype.ext
    fin_cases e <;> simp [interpolatedWidth, endpointClock]
  change (bandSquare m hm (0 : Fin 2)
    (endpointClock e, interpolatedWidth m hm (endpointClock e, y)) : R3) = _
  rw [hw, bandSquare_end]
  change portGraph m hm (physicalEnd (0 : Fin 2) e)
    (endY m hm (0 : Fin 2) e (sideWidth m hm e y)) = _
  have he : endY m hm (0 : Fin 2) e (sideWidth m hm e y) = y := by
    change capY (endRadius m hm (physicalEnd (0 : Fin 2) e))
      (endRadius_pos m hm _) (sideWidth m hm e y) = _
    simpa only [endY, physical0_endRadius_eq_physical1 m hm e] using
      (sideWidth_endY m hm e y)
  rw [he]

/-- Physical zero goes from actual cap1 to actual cap3, in that order. -/
theorem elevenBandStrip_first_last (y : PhysicalWidth m hm) :
    (elevenBandStrip m hm (0, y) : R3) = portGraph m hm 1 y ∧
      (elevenBandStrip m hm (1, y) : R3) = portGraph m hm 3 y :=
  ⟨elevenBandStrip_end m hm 0 y, elevenBandStrip_end m hm 1 y⟩

/-- The center keeps the original physical-zero core and its exact clock. -/
theorem elevenBandStrip_center (t : unitInterval) :
    elevenBandStrip m hm (t, zeroPhysicalWidth m hm) = physicalCorePath m hm 0 t := by
  change bandSquare m hm 0 (t, interpolatedWidth m hm (t, zeroPhysicalWidth m hm)) =
    bandSquare m hm 0 (t, zeroWidth)
  rw [← expandedWidth_eq_actual]
  change bandSquare m hm 0 (t, expandedWidth m hm t 0) = bandSquare m hm 0 (t, zeroWidth)
  rw [expandedWidth_zero]

/-- The original band embedding and the actual common rectangle parameters
give injectivity on the whole strip. -/
theorem elevenBandStrip_injective : Injective (elevenBandStrip m hm) := by
  intro q r he
  have hp := bandSquare_injective m hm (0 : Fin 2) he
  apply actualBandStrip_injective m hm
  change bandSquare m hm (Fin.rev (0 : Fin 2)) (rectangleParameters m hm q) =
    bandSquare m hm (Fin.rev (0 : Fin 2)) (rectangleParameters m hm r)
  rw [hp]

theorem elevenBandStrip_ambient_injective :
    Injective (fun q : unitInterval × PhysicalWidth m hm => (elevenBandStrip m hm q : R3)) := by
  intro q r he
  exact elevenBandStrip_injective m hm (Subtype.ext he)

theorem elevenBandStrip_ambient_isClosedEmbedding :
    IsClosedEmbedding (fun q : unitInterval × PhysicalWidth m hm =>
      (elevenBandStrip m hm q : R3)) :=
  (continuous_subtype_val.comp (elevenBandStrip_continuous m hm)).isClosedEmbedding
    (elevenBandStrip_ambient_injective m hm)

/-- Distinct actual widths give disjoint entire physical-zero band curves. -/
theorem elevenBandStrip_ranges_disjoint (y z : PhysicalWidth m hm) (hyz : y ≠ z) :
    Disjoint (range (fun t : unitInterval => (elevenBandStrip m hm (t, y) : R3)))
      (range (fun t : unitInterval => (elevenBandStrip m hm (t, z) : R3))) := by
  apply Set.disjoint_left.mpr
  intro w hw hz
  obtain ⟨t, ht⟩ := hw
  obtain ⟨s, hs⟩ := hz
  exact hyz (congrArg Prod.snd (elevenBandStrip_ambient_injective m hm (ht.trans hs.symm)))

/-- Only the actual attaching ends meet the original whole Bowl. This uses
the original three-dimensional band theorem, not a projection separation. -/
theorem elevenBandStrip_mem_bowl_iff (t : unitInterval) (y : PhysicalWidth m hm) :
    (elevenBandStrip m hm (t, y) : R3) ∈ negativeBowlSet m hm ↔ t = 0 ∨ t = 1 :=
  bandSquare_mem_bowl_iff m hm (0 : Fin 2) (t, interpolatedWidth m hm (t, y))

/-- The actual physical translation from the physical-one to the physical-zero box. -/
def bandTranslation : R3 := physicalTranslation m 0 - physicalTranslation m 1

theorem preBand_translation (x : EuclideanSpace ℝ (Fin 2)) :
    preBand m hm 0 x = bandTranslation m + preBand m hm 1 x := by
  unfold preBand familyRibbon bandTranslation
  abel

/-- The same real-width extension, now on the original physical-zero band. -/
def inverseElevenBandCurve (t : unitInterval) (y : ℝ) : R3 :=
  positivePortInverse m hm (1, (bandSquare m hm 0 (t, expandedWidth m hm t y) : R3))

theorem inverseElevenBandCurve_eq_actual (t : unitInterval) (y : PhysicalWidth m hm) :
    inverseElevenBandCurve m hm t (y : ℝ) =
      positivePortInverse m hm (1, (elevenBandStrip m hm (t, y) : R3)) := rfl

theorem inverseElevenBandCurve_zero (t : unitInterval) :
    inverseElevenBandCurve m hm t 0 =
      positivePortInverse m hm (1, (physicalCorePath m hm 0 t : R3)) := by
  change positivePortInverse m hm (1,
    (bandSquare m hm 0 (t, expandedWidth m hm t 0) : R3)) = _
  rw [expandedWidth_zero]
  rfl

/-- Cancel the actual final port map on each literal band. The remaining
map is exactly the common pre-band formula plus its actual box translation. -/
theorem inverseElevenBandCurve_translation (t : unitInterval) (y : ℝ) :
    inverseElevenBandCurve m hm t y = bandTranslation m + inverseBandCurve m hm t y := by
  change positivePortInverse m hm (1,
    finalBand m hm 0 (bandRectangleHomeomorph m hm (t, expandedWidth m hm t y))) =
    bandTranslation m + positivePortInverse m hm (1,
      finalBand m hm 1 (bandRectangleHomeomorph m hm (t, expandedWidth m hm t y)))
  rw [finalBand, finalBand, positivePort_inverse_left, positivePort_inverse_left]
  exact preBand_translation m hm _

/-- No change of clock or width is hidden in the physical-zero formula. -/
theorem inverseElevenBandCurve_formula (t : unitInterval) (y : ℝ) :
    inverseElevenBandCurve m hm t y =
      ![1 + expandedClock m hm t y,
        (expandedWidth m hm t y : ℝ) * Real.cos (SmoothTwistBox.fullPhase m (expandedClock m hm t y)),
        positiveHeight m hm (expandedClock m hm t y) +
          (expandedWidth m hm t y : ℝ) *
            (splitBeta m hm (expandedClock m hm t y) *
              Real.sin (SmoothTwistBox.fullPhase m (expandedClock m hm t y)))] := by
  rw [inverseElevenBandCurve_translation, inverseBandCurve_formula]
  ext i
  fin_cases i <;> simp [bandTranslation, physicalTranslation]
  ring

/-- The actual band/core SECOND-minus-FIRST difference is identical after
translation cancels; both source clocks and the finite width are unchanged. -/
theorem inverseElevenBandDifference_eq (t v : unitInterval) (y : ℝ) :
    inverseElevenBandCurve m hm v 0 - inverseElevenBandCurve m hm t y =
      inverseBandCurve m hm v 0 - inverseBandCurve m hm t y := by
  rw [inverseElevenBandCurve_translation, inverseElevenBandCurve_translation]
  abel

/-- The actual physical-zero y derivative equals the already computed
physical-one velocity because the genuine inverse-band difference is constant. -/
theorem inverseElevenBandCurve_hasDerivAt_zero (t : unitInterval) :
    HasDerivAt (inverseElevenBandCurve m hm t) (inverseBandWidthVelocity m hm t) 0 := by
  have h := (inverseBandCurve_hasDerivAt_zero m hm t).const_add (bandTranslation m)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun y => inverseElevenBandCurve_translation m hm t y))

end KnotHolonomy.ProofExecution20261018.Task0302.ElevenBandTranslation
