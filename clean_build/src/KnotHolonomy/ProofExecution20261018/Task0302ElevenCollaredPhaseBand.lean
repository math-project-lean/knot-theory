import KnotHolonomy.ProofExecution20261018.Task0302ElevenPhaseWidth
import KnotHolonomy.ProofExecution20261018.Task0302ElevenParallelGauss
import KnotHolonomy.ProofExecution20261018.Task0302PhaseBandSeparation

/-!
# Actual original 11 finite-width collared phase deformation

The positive physical-zero width is selected internally. The phase alone
moves while the exact original clock and amplitude are retained. The actual
whole inverse zero circle is avoided on the fixed collars and compact middle.
The Bowl return is the actual constant-y negative Bowl connector.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ElevenCollaredPhaseBand

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass
open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertPositivePortMotion
open DoubleTwistSeifertNegativeBowl SeifertPositiveSurfaceSpine
open ActualBandParallelStrip ActualBandTransverseFrame
open UniformPhaseBowlAvoidance
open FiniteWidthPhaseHomotopy CollaredPhaseHomotopy
open ElevenBandTranslation ElevenParallelLoops ElevenParallelGauss ElevenPhaseWidth

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)

private theorem actualClosedRange_ne_zeroCircle (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (p : PositiveCarrier m hm)
    (hp : p ∈ range (actualClosedLoop m hm y)) (s : LoopCircle) :
    p ≠ actualZeroCircle m hm s := by
  rintro he
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, rfl⟩ := unitInterval_coe_surjective s
  change p = closedLoopMap (actualClosedLoop m hm (zeroPhysicalWidth m hm))
    ((v : ℝ) : LoopCircle) at he
  rw [closedLoopMap_apply] at he
  exact hy (actualClosedLoop_parameter_eq_of_eq m hm u v _ _ (hu.trans he))

theorem elevenBandStrip_ne_zeroCircle (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (t : unitInterval) (s : LoopCircle) :
    elevenBandStrip m hm (t, y) ≠ actualZeroCircle m hm s := by
  apply actualClosedRange_ne_zeroCircle m hm y hy
  rw [actualClosedLoop_range]
  exact Or.inl ⟨t, rfl⟩

theorem actualBowlStrip_ne_zeroCircle (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (t : unitInterval) (s : LoopCircle) :
    actualBowlStrip m hm (t, y) ≠ actualZeroCircle m hm s := by
  apply actualClosedRange_ne_zeroCircle m hm y hy
  rw [actualClosedLoop_range]
  exact Or.inr ⟨t, rfl⟩

theorem inverseElevenBandCurve_ne_inverseZeroCircle (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (t : unitInterval) (s : LoopCircle) :
    inverseElevenBandCurve m hm t (y : ℝ) ≠
      positivePortInverse m hm (1, (actualZeroCircle m hm s : R3)) := by
  rw [inverseElevenBandCurve_eq_actual]
  intro he
  have h := congrArg (fun p : R3 => positivePortMap m hm (1, p)) he
  simp only [positivePort_inverse_right] at h
  exact elevenBandStrip_ne_zeroCircle m hm y hy t s (Subtype.ext h)

theorem inverseBowlStrip_ne_inverseZeroCircle (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (t : unitInterval) (s : LoopCircle) :
    positivePortInverse m hm (1, (actualBowlStrip m hm (t, y) : R3)) ≠
      positivePortInverse m hm (1, (actualZeroCircle m hm s : R3)) := by
  intro he
  have h := congrArg (fun p : R3 => positivePortMap m hm (1, p)) he
  simp only [positivePort_inverse_right] at h
  exact actualBowlStrip_ne_zeroCircle m hm y hy t s (Subtype.ext h)

/-- Translation cancels in the literal phase-band versus zero-band comparison. -/
theorem translatedPhaseBand_ne_inverseBand_zero (z : Circle) (t s : unitInterval)
    (y : PhysicalWidth m hm) (hy : 0 < (y : ℝ)) :
    translatedPhaseBand m hm 1 z t (y : ℝ) ≠ inverseElevenBandCurve m hm s 0 := by
  rw [translatedPhaseBand, inverseElevenBandCurve_translation]
  exact fun h => PhaseBandSeparation.phaseBand_ne_inverseBand_zero m hm z t s y hy
    (add_left_cancel h)

variable (η : ℝ) (hη : 0 < η)
local notation "a" => comparisonCollar m hm

/-- Only the actual transverse phase moves; the original finite x clock and
amplitude remain exactly those at the internally chosen positive width. -/
def bandHomotopy : C(unitInterval × unitInterval, R3) where
  toFun q := translatedPhaseBand m hm 1
    (finiteWidthCollaredHomotopy m hm (comparisonWidth m hm η hη : ℝ)
      (comparisonWidth_phase_bound m hm η hη) q)
    q.2 (comparisonWidth m hm η hη : ℝ)
  continuous_toFun :=
    by
      let H : C(unitInterval × unitInterval, Circle) :=
        (finiteWidthCollaredHomotopy m hm (comparisonWidth m hm η hη : ℝ)
          (comparisonWidth_phase_bound m hm η hη)).toHomotopy.toContinuousMap
      have hQ : Continuous (fun q : unitInterval × unitInterval =>
          ((1 : ℝ), H q, q.2, (comparisonWidth m hm η hη : ℝ))) :=
        (continuous_const : Continuous (fun _ : unitInterval × unitInterval => (1 : ℝ))).prodMk
          (H.continuous.prodMk (continuous_snd.prodMk continuous_const))
      exact Continuous.comp
        (g := fun q : ℝ × Circle × unitInterval × ℝ =>
          translatedPhaseBand m hm q.1 q.2.1 q.2.2.1 q.2.2.2)
        (f := fun q : unitInterval × unitInterval =>
          ((1 : ℝ), H q, q.2, (comparisonWidth m hm η hη : ℝ)))
        (translatedPhaseBand_joint_continuous m hm) hQ

theorem bandHomotopy_zero (t : unitInterval) :
    bandHomotopy m hm η hη (0, t) =
      inverseElevenBandCurve m hm t (comparisonWidth m hm η hη : ℝ) :=
by
  change bandTranslation m + phaseBand m hm 1 _ _ _ = _
  rw [finiteWidthCollaredHomotopy_initial_band, inverseElevenBandCurve_translation]

theorem bandHomotopy_one (t : unitInterval) :
    bandHomotopy m hm η hη (1, t) =
      translatedPhaseBand m hm 1 (collaredStandardLoop m hm t) t
        (comparisonWidth m hm η hη : ℝ) := by
  change translatedPhaseBand m hm 1 _ _ _ = _
  rw [finiteWidthCollaredHomotopy_one, collaredStandardLoop_apply]

private theorem smaller_collar_subset (t : unitInterval)
    (ht : (t : ℝ) ≤ a ∨ 1 - a ≤ (t : ℝ)) : t ∈ finitePhaseCollar m hm := by
  rcases ht with ht | ht
  · exact Or.inl (ht.trans (comparisonCollar_le_finite m hm))
  · right
    linarith [comparisonCollar_le_finite m hm]

theorem bandHomotopy_collar (τ t : unitInterval)
    (ht : (t : ℝ) ≤ a ∨ 1 - a ≤ (t : ℝ)) :
    bandHomotopy m hm η hη (τ, t) =
      inverseElevenBandCurve m hm t (comparisonWidth m hm η hη : ℝ) := by
  have htC := smaller_collar_subset m hm t ht
  change translatedPhaseBand m hm 1 _ _ _ = _
  rw [finiteWidthCollaredHomotopy_fixed _ _ _ _ τ t htC]
  rw [← actual_finite_rawPhase_collar m hm t
    (comparisonWidth m hm η hη : ℝ) htC
    (comparisonWidth_phase_bound m hm η hη)]
  exact translatedPhaseBand_rawPhase_eq_inverseElevenBandCurve m hm t _

theorem bandHomotopy_endpoints (τ : unitInterval) (e : Fin 2) :
    bandHomotopy m hm η hη (τ, endpointClock e) =
      inverseElevenBandCurve m hm (endpointClock e) (comparisonWidth m hm η hη : ℝ) := by
  apply bandHomotopy_collar
  fin_cases e
  · exact Or.inl (comparisonCollar_pos m hm).le
  · right
    change 1 - a ≤ 1
    linarith [comparisonCollar_pos m hm]

/-- The whole original zero circle is handled: actual whole-curve separation
on the fixed collars, and graph-core/whole-Bowl separation on the middle. -/
theorem bandHomotopy_ne_inverseZeroCircle (τ t : unitInterval) (s : LoopCircle) :
    bandHomotopy m hm η hη (τ, t) ≠
      positivePortInverse m hm (1, (actualZeroCircle m hm s : R3)) := by
  by_cases ht : (t : ℝ) ≤ a ∨ 1 - a ≤ (t : ℝ)
  · rw [bandHomotopy_collar m hm η hη τ t ht]
    exact inverseElevenBandCurve_ne_inverseZeroCircle m hm _
      (comparisonWidth_ne_zero m hm η hη) t s
  · have hta : a ≤ (t : ℝ) := le_of_lt (lt_of_not_ge (fun h => ht (Or.inl h)))
    have htb : (t : ℝ) ≤ 1 - a := le_of_lt (lt_of_not_ge (fun h => ht (Or.inr h)))
    rcases actualCircle_band_or_bowl m hm (zeroPhysicalWidth m hm) s with ⟨v, hv⟩ | ⟨v, hv⟩
    · have he : positivePortInverse m hm (1, (actualZeroCircle m hm s : R3)) =
          inverseElevenBandCurve m hm v 0 := by
        change positivePortInverse m hm
          (1, (actualCircle m hm (zeroPhysicalWidth m hm) s : R3)) = _
        rw [hv]
        exact (inverseElevenBandCurve_eq_actual m hm v (zeroPhysicalWidth m hm)).symm
      rw [he]
      exact translatedPhaseBand_ne_inverseBand_zero m hm _ t v _
        (comparisonWidth_pos m hm η hη)
    · have havoid := comparisonWidth_avoids_inverseBowl m hm η hη 1 1
        (finiteWidthCollaredHomotopy m hm (comparisonWidth m hm η hη : ℝ)
          (comparisonWidth_phase_bound m hm η hη) (τ, t)) t hta htb
      intro he
      apply havoid
      refine ⟨(actualBowlStrip m hm (v, zeroPhysicalWidth m hm) : R3),
        actualBowlStrip_mem_bowl m hm v (zeroPhysicalWidth m hm), ?_⟩
      have hInv := congrArg (fun p : PositiveCarrier m hm => positivePortInverse m hm (1, (p : R3))) hv
      exact hInv.symm.trans he.symm

end KnotHolonomy.ProofExecution20261018.Task0302.ElevenCollaredPhaseBand
