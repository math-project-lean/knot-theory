import KnotHolonomy.ProofExecution20261018.Task0302ActualPhaseOneRibbon
import KnotHolonomy.ProofExecution20261018.Task0302CollaredPhaseBand
import KnotHolonomy.ProofExecution20261018.Task0302PhaseProjectionBowlAvoidance

/-!
# One genuine physical width for every phase comparison

All endpoint, whole-Bowl and planar-projection bounds are selected from
their proved properties of the original geometry. The only external real
parameter is an arbitrary positive upper bound for the physical width.
Thus later concrete root bounds can use this same selected actual curve.
No noncollision, framing, fibre count or degree is supplied as an input.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.PhaseComparisonData

open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertBandLocalGeometry SmoothTwistBox
open BowlSlitBinding ActualFoldStraightening ActualBandParallelStrip ActualBandTransverseFrame
open ActualPhaseOneRibbon ReferenceGraphRibbon
open FiniteWidthPhaseHomotopy UniformPhaseBowlAvoidance
open CollaredPhaseBand PhaseProjectionBowlAvoidance

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)

/-- Literal cap geometry, including the actual nonzero physical offset. -/
def CapPointProperty (t : unitInterval) (y : ℝ) : Prop :=
  splitThreshold m hm < Real.cos (fullPhase m (expandedClock m hm t y)) ∧
  splitBeta m hm (expandedClock m hm t y) = 0 ∧
  0 < ribbonAmplitude m hm t y ∧
  ribbonAmplitude m hm t y < collarHalfWidth m hm ∧
  ribbonParameter m hm t y ∈ Icc (0 : ℝ) 1 ∧
  (0 < (t : ℝ) → (t : ℝ) < 1 → ribbonParameter m hm t y ∈ Ioo (0 : ℝ) 1) ∧
  inverseBandCurve m hm t y =
    graphRibbon m hm 1 (ribbonParameter m hm t y, ribbonAmplitude m hm t y) ∧
  (∀ κ : ℝ, heightPoint m hm κ t y =
    graphRibbon m hm κ (ribbonParameter m hm t y, ribbonAmplitude m hm t y)) ∧
  (∀ κ τ : ℝ, 0 ≤ κ →
    (heightPoint m hm κ t y ∈
      (fun p => positivePortInverse m hm (τ, p)) '' negativeBowlSet m hm ↔
      t = 0 ∨ t = 1))

def CapProperty (a η : ℝ) : Prop :=
  ∀ (t : unitInterval) (y : ℝ), 0 < y → y < η →
    ((t : ℝ) ≤ a ∨ 1 - a ≤ (t : ℝ)) → CapPointProperty m hm t y

private theorem capData_exists :
    ∃ a : ℝ, 0 < a ∧ a < finiteCollarWidth m hm ∧
      ∃ η : ℝ, 0 < η ∧ η < finiteWidthBound m hm ∧
        η < collarHalfWidth m hm ∧ CapProperty m hm a η := by
  obtain ⟨a, ha, _, haF, η, hη, _, hηF, hηC, h⟩ :=
    exists_actual_phase_one_ribbon_below m hm
      (finiteCollarWidth m hm) (finiteWidthBound m hm)
      (finiteCollarWidth_pos m hm) (finiteWidthBound_pos m hm)
  exact ⟨a, ha, haF, η, hη, hηF, hηC, h⟩

def commonCollar : ℝ := Classical.choose (capData_exists m hm)

theorem commonCollar_pos : 0 < commonCollar m hm :=
  (Classical.choose_spec (capData_exists m hm)).1

theorem commonCollar_lt_finite : commonCollar m hm < finiteCollarWidth m hm :=
  (Classical.choose_spec (capData_exists m hm)).2.1

def capWidthBound : ℝ :=
  Classical.choose (Classical.choose_spec (capData_exists m hm)).2.2

private theorem capWidthBound_spec :
    0 < capWidthBound m hm ∧ capWidthBound m hm < finiteWidthBound m hm ∧
      capWidthBound m hm < collarHalfWidth m hm ∧
        CapProperty m hm (commonCollar m hm) (capWidthBound m hm) :=
  Classical.choose_spec (Classical.choose_spec (capData_exists m hm)).2.2

theorem capWidthBound_pos : 0 < capWidthBound m hm := (capWidthBound_spec m hm).1

theorem capWidthBound_lt_finite : capWidthBound m hm < finiteWidthBound m hm :=
  (capWidthBound_spec m hm).2.1

theorem capWidthBound_lt_collar : capWidthBound m hm < collarHalfWidth m hm :=
  (capWidthBound_spec m hm).2.2.1

theorem capSpec : CapProperty m hm (commonCollar m hm) (capWidthBound m hm) :=
  (capWidthBound_spec m hm).2.2.2

def projectionBound : ℝ := Classical.choose
  (exists_uniform_flatPhaseBand_avoids_flatBowl m hm (commonCollar m hm) (commonCollar_pos m hm))

theorem projectionBound_pos : 0 < projectionBound m hm :=
  (Classical.choose_spec (exists_uniform_flatPhaseBand_avoids_flatBowl m hm
    (commonCollar m hm) (commonCollar_pos m hm))).1

theorem projectionBound_spec (z : Circle) (t : unitInterval) (y : ℝ)
    (hta : commonCollar m hm ≤ (t : ℝ)) (htb : (t : ℝ) ≤ 1 - commonCollar m hm)
    (hy : |y| < projectionBound m hm) :
    flatPhaseBand m hm z t y ∉ flatBowl m hm :=
  (Classical.choose_spec (exists_uniform_flatPhaseBand_avoids_flatBowl m hm
    (commonCollar m hm) (commonCollar_pos m hm))).2 z t y hta htb hy

def commonWidthBound (η : ℝ) : ℝ := min η (min (capWidthBound m hm) (projectionBound m hm))

theorem commonWidthBound_pos (η : ℝ) (hη : 0 < η) : 0 < commonWidthBound m hm η :=
  lt_min hη (lt_min (capWidthBound_pos m hm) (projectionBound_pos m hm))

/-- Exactly the width used by the verified original-band phase homotopy. -/
def chosenWidth (η : ℝ) (hη : 0 < η) : PhysicalWidth m hm :=
  comparisonWidth m hm (commonCollar m hm) (commonCollar_pos m hm)
    (commonCollar_lt_finite m hm).le (commonWidthBound m hm η) (commonWidthBound_pos m hm η hη)

variable (η : ℝ) (hη : 0 < η)

theorem chosenWidth_pos : 0 < (chosenWidth m hm η hη : ℝ) :=
  comparisonWidth_pos m hm _ _ _ _ _

theorem chosenWidth_ne_zero : chosenWidth m hm η hη ≠ zeroPhysicalWidth m hm :=
  comparisonWidth_ne_zero m hm _ _ _ _ _

private theorem chosenWidth_lt_common :
    (chosenWidth m hm η hη : ℝ) < commonWidthBound m hm η :=
  comparisonWidth_lt_bound m hm _ _ _ _ _

theorem chosenWidth_lt_extra : (chosenWidth m hm η hη : ℝ) < η :=
  (chosenWidth_lt_common m hm η hη).trans_le (min_le_left _ _)

theorem chosenWidth_lt_cap : (chosenWidth m hm η hη : ℝ) < capWidthBound m hm :=
  (chosenWidth_lt_common m hm η hη).trans_le ((min_le_right _ _).trans (min_le_left _ _))

theorem chosenWidth_lt_projection : (chosenWidth m hm η hη : ℝ) < projectionBound m hm :=
  (chosenWidth_lt_common m hm η hη).trans_le ((min_le_right _ _).trans (min_le_right _ _))

theorem chosenWidth_phase_bound : |(chosenWidth m hm η hη : ℝ)| < finiteWidthBound m hm :=
  comparisonWidth_phase_bound m hm _ _ _ _ _

theorem chosenWidth_cap (t : unitInterval)
    (ht : (t : ℝ) ≤ commonCollar m hm ∨ 1 - commonCollar m hm ≤ (t : ℝ)) :
    CapPointProperty m hm t (chosenWidth m hm η hη : ℝ) :=
  capSpec m hm t _ (chosenWidth_pos m hm η hη) (chosenWidth_lt_cap m hm η hη) ht

theorem chosenWidth_avoids_inverseBowl (κ τ : unitInterval) (z : Circle) (t : unitInterval)
    (hta : commonCollar m hm ≤ (t : ℝ)) (htb : (t : ℝ) ≤ 1 - commonCollar m hm) :
    phaseBand m hm (κ : ℝ) z t (chosenWidth m hm η hη : ℝ) ∉
      (fun p => positivePortInverse m hm ((τ : ℝ), p)) '' negativeBowlSet m hm :=
  comparisonWidth_avoids_inverseBowl m hm _ _ _ _ _ κ τ z t hta htb

theorem chosenWidth_avoids_flatBowl (z : Circle) (t : unitInterval)
    (hta : commonCollar m hm ≤ (t : ℝ)) (htb : (t : ℝ) ≤ 1 - commonCollar m hm) :
    flatPhaseBand m hm z t (chosenWidth m hm η hη : ℝ) ∉ flatBowl m hm := by
  apply projectionBound_spec m hm z t _ hta htb
  rw [abs_of_pos (chosenWidth_pos m hm η hη)]
  exact chosenWidth_lt_projection m hm η hη

theorem chosenWidth_avoids_verticalBowl (κ ρ : ℝ) (z : Circle) (t : unitInterval)
    (hta : commonCollar m hm ≤ (t : ℝ)) (htb : (t : ℝ) ≤ 1 - commonCollar m hm) :
    phaseBand m hm κ z t (chosenWidth m hm η hη : ℝ) ∉
      BowlVerticalFlattening.verticalScale ρ '' negativeBowlSet m hm := by
  rintro ⟨p, hp, he⟩
  apply chosenWidth_avoids_flatBowl m hm η hη z t hta htb
  refine ⟨p, hp, ?_⟩
  have h := congrArg (BowlVerticalFlattening.verticalScale 0) he
  rw [verticalScale_zero_comp, verticalScale_zero_phaseBand] at h
  exact h

end KnotHolonomy.ProofExecution20261018.Task0302.PhaseComparisonData
