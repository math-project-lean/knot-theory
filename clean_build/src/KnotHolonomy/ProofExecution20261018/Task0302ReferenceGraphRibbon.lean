import KnotHolonomy.ProofExecution20261018.Task0302SlitWholeBowlSeparation
import KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine

/-!
# An actual graph ribbon over the physical-one slit

The horizontal coordinates are those of the original G1 slit, and the height
is the original positive-band height at the corresponding physical clock.
The center at height parameter one is bound to the original width-zero core
after the actual supported port inverse.  Active support forces the original
height profile to vanish; no invariance or height bound for the whole inverse
Bowl is assumed.

This supplies geometry for a prospective regular reference annulus.  It does
not assert a glued smooth annulus, a normal-push comparison, or class zero.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContDiff

namespace KnotHolonomy.ProofExecution20261018.Task0302.ReferenceGraphRibbon

open KnotHolonomy.Geometry KnotHolonomy.Family
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex
open DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertBandLocalGeometry
open DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistSeifertPositivePortMotion
open DoubleTwistSeifertGlobalPortSources (portGraph portX portY frame frameInverse)
open SeifertPositiveSurfaceSpine
open BowlSlitBinding ActualFoldStraightening SlitWholeBowlSeparation

abbrev E3 := Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

/-- The actual physical-one phase coordinate, read from the actual slit. -/
def graphClock (q : ℝ × ℝ) : ℝ :=
  originalZeroSlitStrip m hm q 0 - physicalTranslation m (Fin.rev (0 : Fin 2)) 0

/-- The original height profile over the exact actual slit, with height parameter `κ`. -/
def graphRibbon (κ : ℝ) (q : ℝ × ℝ) : E3 :=
  ![originalZeroSlitStrip m hm q 0,
    originalZeroSlitStrip m hm q 1,
    κ * positiveHeight m hm (graphClock m hm q)]

private theorem slit_height_zero (q : ℝ × ℝ) :
    originalZeroSlitStrip m hm q 2 = 0 := by
  simp [originalZeroSlitStrip, portGraph]

theorem graphRibbon_zero (q : ℝ × ℝ) :
    graphRibbon m hm 0 q = originalZeroSlitStrip m hm q := by
  ext i
  fin_cases i <;> simp [graphRibbon, slit_height_zero]

theorem graphRibbon_eq_slit_of_profile_zero (κ : ℝ) (q : ℝ × ℝ)
    (hb : positiveHeight m hm (graphClock m hm q) = 0) :
    graphRibbon m hm κ q = originalZeroSlitStrip m hm q := by
  ext i
  fin_cases i <;> simp [graphRibbon, hb, slit_height_zero]

private theorem graphClock_first (y : ℝ) :
    graphClock m hm (0, y) = endClock m hm (firstCapIndex 1) y := by
  unfold graphClock
  rw [(originalZeroSlitStrip_endpoints m hm y).1]
  change portX m hm (firstCapIndex 1) y - physicalTranslation m 1 0 = _
  unfold endClock
  rw [endBox_eq_vector]
  rfl

private theorem graphClock_last (y : ℝ) :
    graphClock m hm (1, y) = endClock m hm (lastCapIndex 1) y := by
  unfold graphClock
  rw [(originalZeroSlitStrip_endpoints m hm y).2]
  change portX m hm (lastCapIndex 1) y - physicalTranslation m 1 0 = _
  unfold endClock
  rw [endBox_eq_vector]
  rfl

private theorem graphClock_affine (t y : ℝ) :
    graphClock m hm (t, y) =
      (1 - t) * graphClock m hm (0, y) + t * graphClock m hm (1, y) := by
  simp only [graphClock, originalZeroSlitStrip, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem slit_clock_mem_box (t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm) :
    graphClock m hm (t, y) ∈ Icc (-1) (width m - 1) := by
  have hformula := originalZeroSlitStrip_formula m hm t y
    (hy.trans (collarHalfWidth_le_slit m hm))
  have hgap := l_width_pos m hm (y - 2)
  have hx : originalZeroSlitStrip m hm (t, y) 0 ∈
      Icc (lLeft m hm (y - 2)) (lRight m hm (y - 2)) := by
    rw [hformula]
    change lLeft m hm (y - 2) ≤ (1 - t) * lLeft m hm (y - 2) +
      t * lRight m hm (y - 2) ∧
      (1 - t) * lLeft m hm (y - 2) + t * lRight m hm (y - 2) ≤
        lRight m hm (y - 2)
    constructor <;> nlinarith [ht.1, ht.2]
  have hs := closed_slit_x_mem_twistSlab m hm _ (y - 2) hx
  change -1 ≤ originalZeroSlitStrip m hm (t, y) 0 - (width m + 5) ∧
    originalZeroSlitStrip m hm (t, y) 0 - (width m + 5) ≤ width m - 1
  constructor <;> linarith [hs.1, hs.2]

/-- The graph's actual phase height is zero on every original active port tube.
This is supplied by the original root-tube profiles and physical-box separation. -/
theorem graphRibbon_active_height_zero (a : Fin 4) (κ t y : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm)
    (hp : graphRibbon m hm κ (t, y) ∈ activeTube m hm a) :
    positiveHeight m hm (graphClock m hm (t, y)) = 0 := by
  let p := graphRibbon m hm κ (t, y)
  let q := frameInverse m hm a (attachingSides a) p
  have hq : q ∈ rawActiveTube m hm a := (mem_activeTube_iff m hm a p).mp hp
  have hroot := rawActiveTube_root_margin m hm a q hq
  have hphase := rootTube_phase_in_box_strip m hm a (q 0, q 1) hroot
  have hclock := slit_clock_mem_box m hm t y ht hy
  have hframe := congrArg (fun w : E3 => w 0)
    (DoubleTwistSeifertGlobalPortSources.frame_frameInverse m hm a (attachingSides a) p)
  have hphaseX : physicalTranslation m (endBox m hm a) 0 +
      endPhaseParameter m hm a (q 0, q 1) = p 0 := by
    change portX m hm a (q 0) + strandSign (attachingSides a) * q 1 = p 0 at hframe
    dsimp [endPhaseParameter, endClock]
    linarith
  have hx : physicalTranslation m (1 : Fin 2) 0 + graphClock m hm (t, y) = p 0 := by
    change physicalTranslation m 1 0 +
      (originalZeroSlitStrip m hm (t, y) 0 - physicalTranslation m 1 0) =
        originalZeroSlitStrip m hm (t, y) 0
    ring
  have hbox := physicalBox_unique_on_strip m 1 (endBox m hm a)
    (graphClock m hm (t, y)) (endPhaseParameter m hm a (q 0, q 1))
    hclock hphase (hx.trans hphaseX.symm)
  have he : graphClock m hm (t, y) = endPhaseParameter m hm a (q 0, q 1) := by
    rw [← hbox] at hphaseX
    linarith
  rw [he]
  exact (rootTube_profiles_zero m hm a (q 0, q 1) hroot).2.1

private theorem endClock_first_zero :
    endClock m hm (firstCapIndex 1) 0 = firstWidthClock m hm zeroWidth := by
  have he := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0)
    (bandRectangle_end m hm 1 0 zeroWidth)
  change bandRectanglePoint m hm (endpointClock 0, zeroWidth) 0 =
    endCoordinates m hm (physicalEnd 1 0) (endY m hm 1 0 zeroWidth, 0) 0 at he
  have hz : endY m hm 1 0 zeroWidth = 0 := endY_zero m hm 1 0
  rw [hz, bandRectanglePoint_clock, endCoordinates_formula] at he
  change firstWidthClock m hm zeroWidth +
    (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * 0 =
      endClock m hm (firstCapIndex 1) 0 + strandSign (attachingSides (firstCapIndex 1)) * 0 at he
  simpa using he.symm

private theorem endClock_last_zero :
    endClock m hm (lastCapIndex 1) 0 = lastWidthClock m hm zeroWidth := by
  have he := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0)
    (bandRectangle_end m hm 1 1 zeroWidth)
  change bandRectanglePoint m hm (endpointClock 1, zeroWidth) 0 =
    endCoordinates m hm (physicalEnd 1 1) (endY m hm 1 1 zeroWidth, 0) 0 at he
  have hz : endY m hm 1 1 zeroWidth = 0 := endY_zero m hm 1 1
  rw [hz, bandRectanglePoint_clock, endCoordinates_formula] at he
  change firstWidthClock m hm zeroWidth +
    (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * 1 =
      endClock m hm (lastCapIndex 1) 0 + strandSign (attachingSides (lastCapIndex 1)) * 0 at he
  simpa using he.symm

/-- The normalized parameter is exactly the original core's parameter; this is
the precise affine clock dictionary, before any reference-annulus construction. -/
theorem graphClock_center_actual (t : ℝ) :
    graphClock m hm (t, 0) = firstWidthClock m hm zeroWidth +
      (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * t := by
  rw [graphClock_affine, graphClock_first, graphClock_last,
    endClock_first_zero, endClock_last_zero]
  ring

theorem graphClock_center_strictMono : StrictMono (fun t : ℝ => graphClock m hm (t, 0)) := by
  intro t s hts
  change graphClock m hm (t, 0) < graphClock m hm (s, 0)
  rw [graphClock_center_actual, graphClock_center_actual]
  have hb := widthClock_bounds m hm zeroWidth
  have hg : 0 < lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth := by
    linarith [hb.2.1, hb.2.2.1, hb.2.2.2.1]
  nlinarith

/-- Literal equality with the original physical `Fin.rev 0` core after the
original supported inverse, using exactly the original unit-interval parameter. -/
theorem graphRibbon_one_center_eq_inverse_actualCore (t : unitInterval) :
    graphRibbon m hm 1 ((t : ℝ), 0) =
      positivePortInverse m hm (1,
        (physicalCorePath m hm (Fin.rev (0 : Fin 2)) t :
          DoubleTwistSeifertPositiveBandSurface.Space)) := by
  change graphRibbon m hm 1 ((t : ℝ), 0) = positivePortInverse m hm (1,
    DoubleTwistSeifertPositiveBandSurface.finalBand m hm (Fin.rev (0 : Fin 2))
      (bandRectangleHomeomorph m hm (t, zeroWidth)))
  rw [DoubleTwistSeifertPositiveBandSurface.finalBand, positivePort_inverse_left]
  change graphRibbon m hm 1 ((t : ℝ), 0) =
    familyRibbon m hm (Fin.rev (0 : Fin 2)) (positiveHeight m hm)
      (bandRectangleHomeomorph m hm (t, zeroWidth))
  have hc : (bandRectangleHomeomorph m hm (t, zeroWidth) :
      EuclideanSpace ℝ (Fin 2)) 0 = graphClock m hm ((t : ℝ), 0) := by
    change bandRectanglePoint m hm (t, zeroWidth) 0 = _
    rw [bandRectanglePoint_clock, graphClock_center_actual]
  have hw : (bandRectangleHomeomorph m hm (t, zeroWidth) :
      EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
    change bandRectanglePoint m hm (t, zeroWidth) 1 = 0
    exact bandRectanglePoint_width m hm (t, zeroWidth)
  have hs := originalZeroSlitStrip_formula m hm (t : ℝ) 0
    (by simpa using (collarHalfWidth_pos m hm).le.trans (collarHalfWidth_le_slit m hm))
  ext i
  fin_cases i
  · change originalZeroSlitStrip m hm ((t : ℝ), 0) 0 =
      familyRibbon m hm (Fin.rev (0 : Fin 2)) (positiveHeight m hm)
        (bandRectangleHomeomorph m hm (t, zeroWidth)) 0
    rw [familyRibbon_coordinate_zero, hc]
    change originalZeroSlitStrip m hm ((t : ℝ), 0) 0 =
      physicalTranslation m 1 0 +
        (originalZeroSlitStrip m hm ((t : ℝ), 0) 0 - physicalTranslation m 1 0)
    ring
  · change originalZeroSlitStrip m hm ((t : ℝ), 0) 1 =
      familyRibbon m hm (Fin.rev (0 : Fin 2)) (positiveHeight m hm)
        (bandRectangleHomeomorph m hm (t, zeroWidth)) 1
    rw [familyRibbon_coordinate_one, hw, zero_mul, add_zero]
    change originalZeroSlitStrip m hm ((t : ℝ), 0) 1 = (-2 : ℝ)
    rw [hs]
    norm_num
  · change 1 * positiveHeight m hm (graphClock m hm ((t : ℝ), 0)) =
      familyRibbon m hm (Fin.rev (0 : Fin 2)) (positiveHeight m hm)
        (bandRectangleHomeomorph m hm (t, zeroWidth)) 2
    rw [familyRibbon_coordinate_two, hw, zero_mul, add_zero, hc]
    ring

/-- Smoothness in the height parameter and both strip coordinates is inherited
from the original slit and original positive-band height profile. -/
theorem graphRibbon_joint_smooth :
    ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => graphRibbon m hm q.1 q.2) := by
  have hx : ContDiff ℝ ∞ (fun q : ℝ × ℝ => originalZeroSlitStrip m hm q 0) :=
    (contDiff_pi.mp (originalZeroSlitStrip_smooth m hm)) 0
  have hy : ContDiff ℝ ∞ (fun q : ℝ × ℝ => originalZeroSlitStrip m hm q 1) :=
    (contDiff_pi.mp (originalZeroSlitStrip_smooth m hm)) 1
  have hc : ContDiff ℝ ∞ (graphClock m hm) := hx.sub contDiff_const
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hx.comp contDiff_snd
  · exact hy.comp contDiff_snd
  · exact contDiff_fst.mul ((positiveHeight_smooth m hm).comp (hc.comp contDiff_snd))

/-- Every member is injective on the same actual common width, including both
closed end edges. This is a property of the constructed graph, not an input. -/
theorem graphRibbon_injOn (κ : ℝ) :
    InjOn (graphRibbon m hm κ) {q : ℝ × ℝ | |q.2| ≤ collarHalfWidth m hm} := by
  intro q hq r hr he
  apply originalZeroSlitStrip_injOn m hm
    (hq.trans (collarHalfWidth_le_slit m hm))
    (hr.trans (collarHalfWidth_le_slit m hm))
  ext i
  fin_cases i
  · exact congrFun he 0
  · exact congrFun he 1
  · change originalZeroSlitStrip m hm q 2 = originalZeroSlitStrip m hm r 2
    simp only [slit_height_zero]

private theorem signedCap_profile_zero (a : Fin 4) (y ρ : ℝ)
    (hy : |y| ≤ 3 * endRadius m hm a / 2)
    (hρ : |ρ| ≤ commonFoldWidth m hm) :
    positiveHeight m hm (endPhaseParameter m hm a (y, ρ)) = 0 := by
  have hraw := fullSignedCap_mem_rawTube m hm a y ρ hy hρ
  have hroot := rawActiveTube_root_margin m hm a ![y, ρ, 0] hraw
  exact (rootTube_profiles_zero m hm a (y, ρ) hroot).2.1

private theorem endpoint_profiles_zero (y : ℝ) (hy : |y| ≤ collarHalfWidth m hm) :
    positiveHeight m hm (graphClock m hm (0, y)) = 0 ∧
      positiveHeight m hm (graphClock m hm (1, y)) = 0 := by
  have hρ : |(0 : ℝ)| ≤ commonFoldWidth m hm :=
    (by simpa using (collarHalfWidth_pos m hm).le.trans (collarHalfWidth_le_fold m hm))
  constructor
  · rw [graphClock_first]
    have hyR := hy.trans (collarHalfWidth_le_first m hm)
    have h := signedCap_profile_zero m hm (firstCapIndex 1) y 0
      (by linarith [endRadius_pos m hm (firstCapIndex 1)]) hρ
    simpa [endPhaseParameter] using h
  · rw [graphClock_last]
    have hyR := hy.trans (collarHalfWidth_le_last m hm)
    have h := signedCap_profile_zero m hm (lastCapIndex 1) y 0
      (by linarith [endRadius_pos m hm (lastCapIndex 1)]) hρ
    simpa [endPhaseParameter] using h

/-- At every nonnegative graph height and every real time, the actual graph
ribbon meets the WHOLE inversely moved Bowl exactly at its two end edges. -/
theorem graphRibbon_mem_inverseBowl_iff (κ τ t y : ℝ) (hκ : 0 ≤ κ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ collarHalfWidth m hm) :
    graphRibbon m hm κ (t, y) ∈
        (fun p => positivePortInverse m hm (τ, p)) '' negativeBowlSet m hm ↔
      t = 0 ∨ t = 1 := by
  constructor
  · intro hp
    have he : graphRibbon m hm κ (t, y) = originalZeroSlitStrip m hm (t, y) := by
      by_cases hb : positiveHeight m hm (graphClock m hm (t, y)) = 0
      · exact graphRibbon_eq_slit_of_profile_zero m hm κ (t, y) hb
      · have hoff : ∀ a : Fin 4, graphRibbon m hm κ (t, y) ∉ activeTube m hm a := by
          intro a ha
          exact hb (graphRibbon_active_height_zero m hm a κ t y ht hy ha)
        have hfix : positivePortMap m hm (τ, graphRibbon m hm κ (t, y)) =
            graphRibbon m hm κ (t, y) := by
          unfold positivePortMap independentPortMap
          rw [(port_off_active m hm 0 τ _ (hoff 0)).1,
            (port_off_active m hm 1 τ _ (hoff 1)).1,
            (port_off_active m hm 2 τ _ (hoff 2)).1,
            (port_off_active m hm 3 τ _ (hoff 3)).1]
        have hB : graphRibbon m hm κ (t, y) ∈ negativeBowlSet m hm := by
          rcases hp with ⟨p, hpB, hpEq⟩
          rw [← hfix, ← hpEq, positivePort_inverse_right]
          exact hpB
        have hzle : κ * positiveHeight m hm (graphClock m hm (t, y)) ≤ 0 := hB.1
        have hzge : 0 ≤ κ * positiveHeight m hm (graphClock m hm (t, y)) :=
          mul_nonneg hκ (positiveHeight_nonneg_le m hm _).1
        have hz := le_antisymm hzle hzge
        ext i
        fin_cases i <;> simp [graphRibbon, hz, slit_height_zero]
    rw [he] at hp
    exact (originalZeroSlitStrip_mem_inverseBowl_iff m hm τ t y ht hy).mp hp
  · intro hEnd
    have hb : positiveHeight m hm (graphClock m hm (t, y)) = 0 := by
      rcases hEnd with rfl | rfl
      · exact (endpoint_profiles_zero m hm y hy).1
      · exact (endpoint_profiles_zero m hm y hy).2
    rw [graphRibbon_eq_slit_of_profile_zero m hm κ (t, y) hb]
    exact (originalZeroSlitStrip_mem_inverseBowl_iff m hm τ t y ht hy).mpr hEnd

/-- Actual first signed-collar coordinate in the slit parameter. -/
def firstCollarParameter (y ρ : ℝ) : ℝ :=
  -ρ / (lRight m hm (y - 2) - lLeft m hm (y - 2))

/-- Actual last signed-collar coordinate in the slit parameter. -/
def lastCollarParameter (y ρ : ℝ) : ℝ :=
  1 + ρ / (lRight m hm (y - 2) - lLeft m hm (y - 2))

private theorem slit_firstCollar_formula (y ρ : ℝ) (hy : |y| ≤ collarHalfWidth m hm) :
    originalZeroSlitStrip m hm (firstCollarParameter m hm y ρ, y) =
      ![lLeft m hm (y - 2) - ρ, y - 2, 0] := by
  rw [originalZeroSlitStrip_formula m hm _ y (hy.trans (collarHalfWidth_le_slit m hm))]
  ext i
  fin_cases i
  · change (1 - firstCollarParameter m hm y ρ) * lLeft m hm (y - 2) +
      firstCollarParameter m hm y ρ * lRight m hm (y - 2) = lLeft m hm (y - 2) - ρ
    unfold firstCollarParameter
    field_simp [(l_width_pos m hm (y - 2)).ne']
    ring
  · rfl
  · rfl

private theorem slit_lastCollar_formula (y ρ : ℝ) (hy : |y| ≤ collarHalfWidth m hm) :
    originalZeroSlitStrip m hm (lastCollarParameter m hm y ρ, y) =
      ![lRight m hm (y - 2) + ρ, y - 2, 0] := by
  rw [originalZeroSlitStrip_formula m hm _ y (hy.trans (collarHalfWidth_le_slit m hm))]
  ext i
  fin_cases i
  · change (1 - lastCollarParameter m hm y ρ) * lLeft m hm (y - 2) +
      lastCollarParameter m hm y ρ * lRight m hm (y - 2) = lRight m hm (y - 2) + ρ
    unfold lastCollarParameter
    field_simp [(l_width_pos m hm (y - 2)).ne']
    ring
  · rfl
  · rfl

private theorem firstCollar_profile_zero (y ρ : ℝ)
    (hy : |y| ≤ collarHalfWidth m hm) (hρ : |ρ| ≤ collarHalfWidth m hm) :
    positiveHeight m hm (graphClock m hm (firstCollarParameter m hm y ρ, y)) = 0 := by
  have hyR := hy.trans (collarHalfWidth_le_first m hm)
  have hyCap : |y| ≤ 3 * endRadius m hm (firstCapIndex 1) / 2 := by
    linarith [endRadius_pos m hm (firstCapIndex 1)]
  have hρCap := hρ.trans (collarHalfWidth_le_fold m hm)
  have hprod : originalZeroSlitStrip m hm (firstCollarParameter m hm y ρ, y) =
      frame m hm (firstCapIndex 1) (attachingSides (firstCapIndex 1)) ![y, ρ, 0] := by
    rw [slit_firstCollar_formula m hm y ρ hy,
      ← physical1_first_inverse_one m hm y ρ hy hρ,
      inverse_one_actual_signedFold m hm _ y ρ hyCap hρCap]
  have hc : graphClock m hm (firstCollarParameter m hm y ρ, y) =
      endPhaseParameter m hm (firstCapIndex 1) (y, ρ) := by
    unfold graphClock
    rw [hprod]
    change portX m hm (firstCapIndex 1) y + strandSign (attachingSides (firstCapIndex 1)) * ρ -
      physicalTranslation m 1 0 = _
    dsimp [endPhaseParameter, endClock]
    rw [endBox_eq_vector]
    change portX m hm (firstCapIndex 1) y + strandSign (attachingSides (firstCapIndex 1)) * ρ -
      physicalTranslation m 1 0 = portX m hm (firstCapIndex 1) y -
        physicalTranslation m 1 0 + strandSign (attachingSides (firstCapIndex 1)) * ρ
    ring
  rw [hc]
  exact signedCap_profile_zero m hm (firstCapIndex 1) y ρ hyCap hρCap

private theorem lastCollar_profile_zero (y ρ : ℝ)
    (hy : |y| ≤ collarHalfWidth m hm) (hρ : |ρ| ≤ collarHalfWidth m hm) :
    positiveHeight m hm (graphClock m hm (lastCollarParameter m hm y ρ, y)) = 0 := by
  have hyR := hy.trans (collarHalfWidth_le_last m hm)
  have hyCap : |y| ≤ 3 * endRadius m hm (lastCapIndex 1) / 2 := by
    linarith [endRadius_pos m hm (lastCapIndex 1)]
  have hρCap := hρ.trans (collarHalfWidth_le_fold m hm)
  have hprod : originalZeroSlitStrip m hm (lastCollarParameter m hm y ρ, y) =
      frame m hm (lastCapIndex 1) (attachingSides (lastCapIndex 1)) ![y, ρ, 0] := by
    rw [slit_lastCollar_formula m hm y ρ hy,
      ← physical1_last_inverse_one m hm y ρ hy hρ,
      inverse_one_actual_signedFold m hm _ y ρ hyCap hρCap]
  have hc : graphClock m hm (lastCollarParameter m hm y ρ, y) =
      endPhaseParameter m hm (lastCapIndex 1) (y, ρ) := by
    unfold graphClock
    rw [hprod]
    change portX m hm (lastCapIndex 1) y + strandSign (attachingSides (lastCapIndex 1)) * ρ -
      physicalTranslation m 1 0 = _
    dsimp [endPhaseParameter, endClock]
    rw [endBox_eq_vector]
    change portX m hm (lastCapIndex 1) y + strandSign (attachingSides (lastCapIndex 1)) * ρ -
      physicalTranslation m 1 0 = portX m hm (lastCapIndex 1) y -
        physicalTranslation m 1 0 + strandSign (attachingSides (lastCapIndex 1)) * ρ
    ring
  rw [hc]
  exact signedCap_profile_zero m hm (lastCapIndex 1) y ρ hyCap hρCap

/-- Every graph ribbon agrees on two-sided CLOSED collars with the actual
signed fold collars after the SAME original supported ambient inverse. -/
theorem graphRibbon_originalZero_signedCollars (κ y ρ : ℝ)
    (hy : |y| ≤ collarHalfWidth m hm) (hρ : |ρ| ≤ collarHalfWidth m hm) :
    graphRibbon m hm κ (firstCollarParameter m hm y ρ, y) =
      positivePortInverse m hm (1,
        portFoldAmbient m hm (firstCapIndex (Fin.rev (0 : Fin 2))) (y, ρ)) ∧
    graphRibbon m hm κ (lastCollarParameter m hm y ρ, y) =
      positivePortInverse m hm (1,
        portFoldAmbient m hm (lastCapIndex (Fin.rev (0 : Fin 2))) (y, ρ)) := by
  constructor
  · rw [graphRibbon_eq_slit_of_profile_zero m hm κ _
      (firstCollar_profile_zero m hm y ρ hy hρ), slit_firstCollar_formula m hm y ρ hy]
    exact (physical1_first_inverse_one m hm y ρ hy hρ).symm
  · rw [graphRibbon_eq_slit_of_profile_zero m hm κ _
      (lastCollar_profile_zero m hm y ρ hy hρ), slit_lastCollar_formula m hm y ρ hy]
    exact (physical1_last_inverse_one m hm y ρ hy hρ).symm

end KnotHolonomy.ProofExecution20261018.Task0302.ReferenceGraphRibbon
