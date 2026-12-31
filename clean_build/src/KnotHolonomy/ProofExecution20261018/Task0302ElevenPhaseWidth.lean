import KnotHolonomy.ProofExecution20261018.Task0302ElevenGraphBowlSeparation
import KnotHolonomy.ProofExecution20261018.Task0302FiniteWidthPhaseHomotopy

/-!
# An actual uniform phase width for the original physical-zero band

The phase family is the literal physical translation of the original
finite-width family. Its zero-width curve is the actual physical-zero
graph ribbon. The verified whole inverse-Bowl separation of that graph,
together with compactness of the phase, graph-height, port-time and middle
band-time parameters, supplies a positive width without a separation input.

The chosen width is an original PhysicalWidth, below the actual phase-collar
bound and any prescribed positive upper bound. No numerical Gauss value or
whole closed-curve comparison is asserted in this file.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ElevenPhaseWidth

open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertNegativeBowl DoubleTwistSeifertPositivePortMotion
open SeifertPositiveSurfaceSpine BowlSlitBinding ActualFoldStraightening
open ActualBandTransverseFrame UniformPhaseBowlAvoidance
open SmallWidthParallelGauss ActualBandParallelStrip ActualParallelLoops FiniteWidthPhaseHomotopy
open ElevenBandTranslation ElevenGraphBowlSeparation

local notation "R3" => Fin 3 → ℝ

variable (m : ℕ) (hm : 0 < m)

/-- The same phase, clock and width in the original physical-zero box. -/
def translatedPhaseBand (κ : ℝ) (z : Circle) (t : unitInterval) (y : ℝ) : R3 :=
  bandTranslation m + phaseBand m hm κ z t y

theorem translatedPhaseBand_joint_continuous :
    Continuous (fun q : ℝ × Circle × unitInterval × ℝ =>
      translatedPhaseBand m hm q.1 q.2.1 q.2.2.1 q.2.2.2) :=
  continuous_const.add (phaseBand_joint_continuous m hm)

theorem translatedPhaseBand_zero (κ : ℝ) (z : Circle) (t : unitInterval) :
    translatedPhaseBand m hm κ z t 0 = elevenGraphRibbon m hm κ ((t : ℝ), 0) := by
  rw [translatedPhaseBand, phaseBand_zero]
  rfl

/-- At its original normalized raw phase the translated family is exactly
the inverse of the actual physical-zero band at the same finite width. -/
theorem translatedPhaseBand_rawPhase_eq_inverseElevenBandCurve (t : unitInterval) (y : ℝ) :
    translatedPhaseBand m hm 1 (rawPhase m hm (expandedClock m hm t y)) t y =
      inverseElevenBandCurve m hm t y := by
  rw [translatedPhaseBand, phaseBand_rawPhase_eq_inverseBandCurve,
    inverseElevenBandCurve_translation]

private abbrev Parameters := unitInterval × unitInterval × Circle × unitInterval

private def middleParameters (a : ℝ) : Set Parameters :=
  {q | a ≤ (q.2.2.2 : ℝ) ∧ (q.2.2.2 : ℝ) ≤ 1 - a}

private theorem middleParameters_isCompact (a : ℝ) : IsCompact (middleParameters a) := by
  have ht : Continuous (fun q : Parameters => (q.2.2.2 : ℝ)) := by fun_prop
  exact ((isClosed_le continuous_const ht).inter
    (isClosed_le ht continuous_const)).isCompact

private def forwardTranslatedPhaseBand (q : Parameters × ℝ) : R3 :=
  positivePortMap m hm ((q.1.2.1 : ℝ),
    translatedPhaseBand m hm (q.1.1 : ℝ) q.1.2.2.1 q.1.2.2.2 q.2)

private theorem forwardTranslatedPhaseBand_continuous :
    Continuous (forwardTranslatedPhaseBand m hm) := by
  have hf : Continuous (fun q : Parameters × ℝ =>
      ((q.1.1 : ℝ), q.1.2.2.1, q.1.2.2.2, q.2)) := by fun_prop
  have ht : Continuous (fun q : Parameters × ℝ => (q.1.2.1 : ℝ)) := by fun_prop
  have hp : Continuous (fun q : Parameters × ℝ =>
      translatedPhaseBand m hm (q.1.1 : ℝ) q.1.2.2.1 q.1.2.2.2 q.2) :=
    Continuous.comp
      (g := fun q : ℝ × Circle × unitInterval × ℝ =>
        translatedPhaseBand m hm q.1 q.2.1 q.2.2.1 q.2.2.2)
      (f := fun q : Parameters × ℝ => ((q.1.1 : ℝ), q.1.2.2.1, q.1.2.2.2, q.2))
      (translatedPhaseBand_joint_continuous m hm) hf
  have hpair := ht.prodMk hp
  apply continuous_pi
  intro i
  have hcoordinate := (contDiff_pi.mp (positivePort_joint_smooth m hm) i).continuous
  simpa only [forwardTranslatedPhaseBand, Function.comp_def] using hcoordinate.comp hpair

/-- One actual width bound works on the compact middle for all circle
phases and all graph-height and supported port-time parameters in [0,1]. -/
theorem exists_uniform_translatedPhaseBand_avoids_inverseBowl
    (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (κ τ : unitInterval) (z : Circle) (t : unitInterval) (y : ℝ),
      a ≤ (t : ℝ) → (t : ℝ) ≤ 1 - a → |y| < ε →
        translatedPhaseBand m hm (κ : ℝ) z t y ∉
          (fun p => positivePortInverse m hm ((τ : ℝ), p)) '' negativeBowlSet m hm := by
  have hzero : ∀ q ∈ middleParameters a,
      forwardTranslatedPhaseBand m hm (q, 0) ∉ negativeBowlSet m hm := by
    intro q hq
    apply (forward_not_mem_bowl_iff m hm (q.2.1 : ℝ) _).mpr
    rw [translatedPhaseBand_zero]
    intro hb
    have he := (elevenGraphRibbon_mem_inverseBowl_iff m hm (q.1 : ℝ) (q.2.1 : ℝ)
      (q.2.2.2 : ℝ) 0 q.1.property.1 q.2.2.2.property
      (by simpa using (collarHalfWidth_pos m hm).le)).mp hb
    rcases he with he | he
    · exact (ne_of_gt (ha.1.trans_le hq.1)) he
    · have hlt : (q.2.2.2 : ℝ) < 1 := lt_of_le_of_lt hq.2 (by linarith [ha.1])
      exact (ne_of_lt hlt) he
  rcases exists_uniform_width_of_compact (middleParameters a) (middleParameters_isCompact a)
    (negativeBowlSet m hm) (negativeBowlSet_isClosed m hm)
    (forwardTranslatedPhaseBand m hm) (forwardTranslatedPhaseBand_continuous m hm) hzero with
    ⟨ε, hε, hεall⟩
  refine ⟨ε, hε, ?_⟩
  intro κ τ z t y hta htb hy
  apply (forward_not_mem_bowl_iff m hm (τ : ℝ) _).mp
  exact hεall (κ, τ, z, t) y ⟨hta, htb⟩ hy

/-- A fixed positive collar strictly inside the verified actual phase collar. -/
def comparisonCollar : ℝ := finiteCollarWidth m hm / 2

theorem comparisonCollar_pos : 0 < comparisonCollar m hm :=
  div_pos (finiteCollarWidth_pos m hm) (by norm_num)

theorem comparisonCollar_le_finite : comparisonCollar m hm ≤ finiteCollarWidth m hm := by
  unfold comparisonCollar
  linarith [finiteCollarWidth_pos m hm]

theorem comparisonCollar_lt_half : comparisonCollar m hm < 1 / 2 := by
  unfold comparisonCollar
  linarith [finiteCollarWidth_lt_quarter m hm]

theorem comparisonCollar_mem_Ioo : comparisonCollar m hm ∈ Ioo (0 : ℝ) (1 / 2) :=
  ⟨comparisonCollar_pos m hm, comparisonCollar_lt_half m hm⟩

def uniformWidthBound : ℝ := Classical.choose
  (exists_uniform_translatedPhaseBand_avoids_inverseBowl m hm
    (comparisonCollar m hm) (comparisonCollar_mem_Ioo m hm))

private theorem uniformWidthBound_spec :
    0 < uniformWidthBound m hm ∧
      ∀ (κ τ : unitInterval) (z : Circle) (t : unitInterval) (y : ℝ),
        comparisonCollar m hm ≤ (t : ℝ) → (t : ℝ) ≤ 1 - comparisonCollar m hm →
        |y| < uniformWidthBound m hm →
          translatedPhaseBand m hm (κ : ℝ) z t y ∉
            (fun p => positivePortInverse m hm ((τ : ℝ), p)) '' negativeBowlSet m hm :=
  Classical.choose_spec (exists_uniform_translatedPhaseBand_avoids_inverseBowl m hm
    (comparisonCollar m hm) (comparisonCollar_mem_Ioo m hm))

theorem uniformWidthBound_pos : 0 < uniformWidthBound m hm :=
  (uniformWidthBound_spec m hm).1

theorem uniformWidthBound_avoids_inverseBowl
    (κ τ : unitInterval) (z : Circle) (t : unitInterval) (y : ℝ)
    (hta : comparisonCollar m hm ≤ (t : ℝ))
    (htb : (t : ℝ) ≤ 1 - comparisonCollar m hm) (hy : |y| < uniformWidthBound m hm) :
    translatedPhaseBand m hm (κ : ℝ) z t y ∉
      (fun p => positivePortInverse m hm ((τ : ℝ), p)) '' negativeBowlSet m hm :=
  (uniformWidthBound_spec m hm).2 κ τ z t y hta htb hy

variable (η : ℝ) (hη : 0 < η)

include hη in
private theorem widthMinimum_pos :
    0 < min (uniformWidthBound m hm) (min (finiteWidthBound m hm) η) :=
  lt_min (uniformWidthBound_pos m hm) (lt_min (finiteWidthBound_pos m hm) hη)

/-- A genuine original positive PhysicalWidth below all three actual bounds. -/
def comparisonWidth : PhysicalWidth m hm :=
  smallPositiveWidth m hm (min (uniformWidthBound m hm) (min (finiteWidthBound m hm) η))
    (widthMinimum_pos m hm η hη)

private theorem comparisonWidth_pos_lt_min :
    0 < (comparisonWidth m hm η hη : ℝ) ∧
      (comparisonWidth m hm η hη : ℝ) <
        min (uniformWidthBound m hm) (min (finiteWidthBound m hm) η) :=
  smallPositiveWidth_pos_lt m hm _ (widthMinimum_pos m hm η hη)

theorem comparisonWidth_pos : 0 < (comparisonWidth m hm η hη : ℝ) :=
  (comparisonWidth_pos_lt_min m hm η hη).1

theorem comparisonWidth_ne_zero : comparisonWidth m hm η hη ≠ zeroPhysicalWidth m hm :=
  smallPositiveWidth_ne_zero m hm _ (widthMinimum_pos m hm η hη)

theorem comparisonWidth_lt_bound : (comparisonWidth m hm η hη : ℝ) < η :=
  (comparisonWidth_pos_lt_min m hm η hη).2.trans_le
    ((min_le_right _ _).trans (min_le_right _ _))

theorem comparisonWidth_phase_bound :
    |(comparisonWidth m hm η hη : ℝ)| < finiteWidthBound m hm := by
  rw [abs_of_pos (comparisonWidth_pos m hm η hη)]
  exact (comparisonWidth_pos_lt_min m hm η hη).2.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))

theorem comparisonWidth_uniform_bound :
    |(comparisonWidth m hm η hη : ℝ)| < uniformWidthBound m hm := by
  rw [abs_of_pos (comparisonWidth_pos m hm η hη)]
  exact (comparisonWidth_pos_lt_min m hm η hη).2.trans_le (min_le_left _ _)

theorem comparisonWidth_avoids_inverseBowl
    (κ τ : unitInterval) (z : Circle) (t : unitInterval)
    (hta : comparisonCollar m hm ≤ (t : ℝ))
    (htb : (t : ℝ) ≤ 1 - comparisonCollar m hm) :
    translatedPhaseBand m hm (κ : ℝ) z t (comparisonWidth m hm η hη : ℝ) ∉
      (fun p => positivePortInverse m hm ((τ : ℝ), p)) '' negativeBowlSet m hm :=
  uniformWidthBound_avoids_inverseBowl m hm κ τ z t _ hta htb
    (comparisonWidth_uniform_bound m hm η hη)

end KnotHolonomy.ProofExecution20261018.Task0302.ElevenPhaseWidth
