import KnotHolonomy.ProofExecution20261018.Task0302ElevenBandTranslation
import KnotHolonomy.ProofExecution20261018.Task0302ElevenBowlConnector
import KnotHolonomy.ProofExecution20261018.Task0302UniformPhaseBowlAvoidance

/-!
# Uniform north-ray exclusion for the actual physical-zero Bowl return

The FIRST point is the literal physical-zero translate of the original
finite-width phaseBand at graph height zero.  The SECOND point remains on
the original negative Bowl connector at width zero.  The avoided closed
north ray includes the origin, so the resulting bound excludes collisions
as well as positive north-pole differences on every compact middle interval.

At width zero the FIRST point is exactly the affine K-cell row at height
zero.  Vanishing horizontal x difference forces the same row parameter on
the Bowl connector.  Its actual interior height is strictly negative.
The existing compact uniform-width theorem then supplies one positive width
for all circle phases and all SECOND return times.  This file does not
assert a whole closed Gauss fibre or the original numerical 11 value.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ElevenPhaseNorthExclusion

open KnotHolonomy.Geometry KnotHolonomy.Family
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex
open DoubleTwistSeifertOuterPlanarCarrier DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertPositiveBandPreparation
open SeifertPositiveSurfaceSpine
open BowlSlitBinding ActualFoldStraightening ReferenceGraphRibbon
open ActualBandTransverseFrame UniformPhaseBowlAvoidance
open ElevenBandTranslation ElevenBowlConnector

local notation "R3" => Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

/-- The exact translated original finite-width phase family, with graph
height zero and unchanged circle phase, band clock and width. -/
def translatedPhaseBand (z : Circle) (t : unitInterval) (y : ℝ) : R3 :=
  bandTranslation m + phaseBand m hm 0 z t y

theorem translatedPhaseBand_formula (z : Circle) (t : unitInterval) (y : ℝ) :
    translatedPhaseBand m hm z t y =
      ![1 + expandedClock m hm t y,
        phaseAmplitude m hm t y * (z : ℂ).re,
        phaseAmplitude m hm t y * (z : ℂ).im] := by
  ext i
  fin_cases i <;> simp [translatedPhaseBand, bandTranslation, phaseBand, physicalTranslation]
  ring

theorem translatedPhaseBand_joint_continuous :
    Continuous (fun q : Circle × unitInterval × ℝ => translatedPhaseBand m hm q.1 q.2.1 q.2.2) := by
  have hq : Continuous (fun q : Circle × unitInterval × ℝ =>
      ((0 : ℝ), q.1, q.2.1, q.2.2)) := by fun_prop
  have hp : Continuous (fun q : Circle × unitInterval × ℝ =>
      phaseBand m hm 0 q.1 q.2.1 q.2.2) :=
    Continuous.comp
      (g := fun q : ℝ × Circle × unitInterval × ℝ =>
        phaseBand m hm q.1 q.2.1 q.2.2.1 q.2.2.2)
      (f := fun q : Circle × unitInterval × ℝ => ((0 : ℝ), q.1, q.2.1, q.2.2))
      (phaseBand_joint_continuous m hm) hq
  change Continuous (fun q : Circle × unitInterval × ℝ =>
    bandTranslation m + phaseBand m hm 0 q.1 q.2.1 q.2.2)
  exact continuous_const.add hp

/-- At width zero the original clock is exactly the same affine K-cell
clock as the SECOND Bowl connector, in the original physical-zero box. -/
theorem translatedPhaseBand_zero (z : Circle) (t : unitInterval) :
    translatedPhaseBand m hm z t 0 =
      ![planarConnector m hm ((t : ℝ), 0) 0, 0, 0] := by
  rw [translatedPhaseBand, phaseBand_zero, graphRibbon_zero,
    originalZeroSlitStrip_formula m hm (t : ℝ) 0 (by simpa using (slitHalfWidth_pos m hm).le)]
  ext i
  fin_cases i <;>
    simp [bandTranslation, physicalTranslation, planarConnector, kLeft, kRight, lLeft, lRight]
  ring

/-- The literal SECOND-minus-FIRST difference, keeping the actual negative
Bowl return instead of flattening it onto its planar row. -/
def bowlDifference (z : Circle) (t u : unitInterval) (y : ℝ) : R3 :=
  bowlConnector m hm ((u : ℝ), 0) - translatedPhaseBand m hm z t y

theorem bowlDifference_joint_continuous :
    Continuous (fun q : Circle × unitInterval × unitInterval × ℝ =>
      bowlDifference m hm q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hu : Continuous (fun q : Circle × unitInterval × unitInterval × ℝ =>
      ((q.2.2.1 : ℝ), (0 : ℝ))) := by fun_prop
  have hp : Continuous (fun q : Circle × unitInterval × unitInterval × ℝ =>
      (q.1, q.2.1, q.2.2.2)) := by fun_prop
  have hB : Continuous (fun q : Circle × unitInterval × unitInterval × ℝ =>
      bowlConnector m hm ((q.2.2.1 : ℝ), 0)) :=
    Continuous.comp (g := bowlConnector m hm)
      (f := fun q : Circle × unitInterval × unitInterval × ℝ => ((q.2.2.1 : ℝ), (0 : ℝ)))
      (bowlConnector_continuous m hm) hu
  have hP : Continuous (fun q : Circle × unitInterval × unitInterval × ℝ =>
      translatedPhaseBand m hm q.1 q.2.1 q.2.2.2) :=
    Continuous.comp
      (g := fun q : Circle × unitInterval × ℝ => translatedPhaseBand m hm q.1 q.2.1 q.2.2)
      (f := fun q : Circle × unitInterval × unitInterval × ℝ => (q.1, q.2.1, q.2.2.2))
      (translatedPhaseBand_joint_continuous m hm) hp
  change Continuous (fun q : Circle × unitInterval × unitInterval × ℝ =>
    bowlConnector m hm ((q.2.2.1 : ℝ), 0) - translatedPhaseBand m hm q.1 q.2.1 q.2.2.2)
  exact hB.sub hP

/-- The north ray including zero, in the original ambient x,y,z order. -/
def closedNorthRay : Set R3 := {d | d 0 = 0 ∧ d 1 = 0 ∧ 0 ≤ d 2}

theorem closedNorthRay_isClosed : IsClosed closedNorthRay :=
  (isClosed_eq (continuous_apply 0) continuous_const).inter
    ((isClosed_eq (continuous_apply 1) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply 2)))

/-- At width zero a horizontal x match forces the exact same Bowl row
parameter; the genuine negative interior depth excludes the entire closed ray. -/
theorem bowlDifference_zero_not_mem_closedNorthRay (z : Circle) (t u : unitInterval)
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) : bowlDifference m hm z t u 0 ∉ closedNorthRay := by
  intro hd
  have hx := hd.1
  have hz := hd.2.2
  rw [bowlDifference, translatedPhaseBand_zero] at hx hz
  change (1 - (u : ℝ)) * kLeft m hm 0 + (u : ℝ) * kRight m hm 0 -
    ((1 - (t : ℝ)) * kLeft m hm 0 + (t : ℝ) * kRight m hm 0) = 0 at hx
  have hw := k_width_pos m hm 0
  have hut : (u : ℝ) = (t : ℝ) := by nlinarith
  change 0 ≤ bowlConnector m hm ((u : ℝ), 0) 2 - 0 at hz
  rw [hut, sub_zero] at hz
  exact (not_le_of_gt (bowlConnector_height_neg m hm (t : ℝ) 0 ht
    (by simpa using (collarHalfWidth_pos m hm).le))) hz

private abbrev Parameters := Circle × unitInterval × unitInterval

private def middleParameters (a : ℝ) : Set Parameters :=
  {q | a ≤ (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) ≤ 1 - a}

private theorem middleParameters_isCompact (a : ℝ) : IsCompact (middleParameters a) := by
  have ht : Continuous (fun q : Parameters => (q.2.1 : ℝ)) := by fun_prop
  exact ((isClosed_le continuous_const ht).inter
    (isClosed_le ht continuous_const)).isCompact

private def parameterDifference (q : Parameters × ℝ) : R3 :=
  bowlDifference m hm q.1.1 q.1.2.1 q.1.2.2 q.2

private theorem parameterDifference_continuous : Continuous (parameterDifference m hm) := by
  have hq : Continuous (fun q : Parameters × ℝ =>
      (q.1.1, q.1.2.1, q.1.2.2, q.2)) := by fun_prop
  exact (bowlDifference_joint_continuous m hm).comp hq

/-- A single internally produced real width excludes every closed north
ray difference, uniformly in all phases and all Bowl return times, on the
chosen genuine compact middle of the FIRST band. -/
theorem exists_uniform_width_not_mem_closedNorthRay
    (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : Circle) (t u : unitInterval) (y : ℝ),
      a ≤ (t : ℝ) → (t : ℝ) ≤ 1 - a → |y| < δ →
        bowlDifference m hm z t u y ∉ closedNorthRay := by
  have hzero : ∀ q ∈ middleParameters a, parameterDifference m hm (q, 0) ∉ closedNorthRay := by
    intro q hq
    exact bowlDifference_zero_not_mem_closedNorthRay m hm q.1 q.2.1 q.2.2
      ⟨ha.1.trans_le hq.1, lt_of_le_of_lt hq.2 (by linarith [ha.1])⟩
  rcases exists_uniform_width_of_compact (middleParameters a) (middleParameters_isCompact a)
    closedNorthRay closedNorthRay_isClosed (parameterDifference m hm)
    (parameterDifference_continuous m hm) hzero with ⟨δ, hδ, hδall⟩
  refine ⟨δ, hδ, ?_⟩
  intro z t u y hta htb hy
  exact hδall (z, t, u) y ⟨hta, htb⟩ hy

/-- Public literal-coordinate form of the same bound, with the original
SECOND-minus-FIRST expression exposed for the whole-curve consumer. -/
theorem exists_uniform_translated_phaseBand_north_exclusion
    (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : Circle) (t u : unitInterval) (y : ℝ),
      a ≤ (t : ℝ) → (t : ℝ) ≤ 1 - a → |y| < δ →
        ¬ ((bowlConnector m hm ((u : ℝ), 0) -
            (bandTranslation m + phaseBand m hm 0 z t y)) 0 = 0 ∧
          (bowlConnector m hm ((u : ℝ), 0) -
            (bandTranslation m + phaseBand m hm 0 z t y)) 1 = 0 ∧
          0 ≤ (bowlConnector m hm ((u : ℝ), 0) -
            (bandTranslation m + phaseBand m hm 0 z t y)) 2) :=
  exists_uniform_width_not_mem_closedNorthRay m hm a ha

end KnotHolonomy.ProofExecution20261018.Task0302.ElevenPhaseNorthExclusion
