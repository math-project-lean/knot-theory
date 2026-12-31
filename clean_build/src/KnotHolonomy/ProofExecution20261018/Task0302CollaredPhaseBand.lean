import KnotHolonomy.ProofExecution20261018.Task0302FiniteWidthPhaseHomotopy
import KnotHolonomy.ProofExecution20261018.Task0302PhaseBandSeparation

/-!
# The actual finite-width band phase homotopy avoids the entire fixed core loop

The common positive width is chosen internally below the phase-collar bound,
the actual whole-Bowl compactness bound, and any additional positive bound.
The original finite-width raw phase is deformed through the proved fixed
collars.  Central points avoid the entire inverse Bowl and the entire graph
core; collar points are exactly the original actual band points.  Thus every
time avoids the literal whole inverse zero circle, including its Bowl return.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.CollaredPhaseBand

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass
open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertPositivePortMotion
open DoubleTwistSeifertNegativeBowl SeifertPositiveSurfaceSpine
open ActualBandParallelStrip ActualParallelLoops ActualBandTransverseFrame
open UniformPhaseBowlAvoidance PhaseBandSeparation
open FiniteWidthPhaseHomotopy CollaredPhaseHomotopy

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)
variable (a : ℝ) (ha : 0 < a) (haC : a ≤ finiteCollarWidth m hm) (η : ℝ) (hη : 0 < η)

include ha haC hη in
private theorem comparisonWidth_exists :
    ∃ y : PhysicalWidth m hm, 0 < (y : ℝ) ∧
      (y : ℝ) < min η (finiteWidthBound m hm) ∧ y ≠ zeroPhysicalWidth m hm ∧
      ∀ (κ τ : unitInterval) (z : Circle) (t : unitInterval),
        a ≤ (t : ℝ) → (t : ℝ) ≤ 1 - a →
        phaseBand m hm (κ : ℝ) z t (y : ℝ) ∉
          (fun p => positivePortInverse m hm ((τ : ℝ), p)) '' negativeBowlSet m hm := by
  have ha' : a ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨ha, ?_⟩
    have hC := finiteCollarWidth_lt_quarter m hm
    linarith
  exact exists_actual_positive_width_lt_avoiding_inverseBowl m hm a ha'
    (min η (finiteWidthBound m hm)) (lt_min hη (finiteWidthBound_pos m hm))

/-- A genuine original positive physical width satisfying every needed
bound; no noncollision or desired numerical value is supplied by the caller. -/
def comparisonWidth : PhysicalWidth m hm :=
  Classical.choose (comparisonWidth_exists m hm a ha haC η hη)

private theorem comparisonWidth_spec :
    0 < (comparisonWidth m hm a ha haC η hη : ℝ) ∧
      (comparisonWidth m hm a ha haC η hη : ℝ) < min η (finiteWidthBound m hm) ∧
      comparisonWidth m hm a ha haC η hη ≠ zeroPhysicalWidth m hm ∧
      ∀ (κ τ : unitInterval) (z : Circle) (t : unitInterval),
        a ≤ (t : ℝ) → (t : ℝ) ≤ 1 - a →
        phaseBand m hm (κ : ℝ) z t (comparisonWidth m hm a ha haC η hη : ℝ) ∉
          (fun p => positivePortInverse m hm ((τ : ℝ), p)) '' negativeBowlSet m hm :=
  Classical.choose_spec (comparisonWidth_exists m hm a ha haC η hη)

theorem comparisonWidth_pos : 0 < (comparisonWidth m hm a ha haC η hη : ℝ) :=
  (comparisonWidth_spec m hm a ha haC η hη).1

theorem comparisonWidth_lt_bound : (comparisonWidth m hm a ha haC η hη : ℝ) < η :=
  (comparisonWidth_spec m hm a ha haC η hη).2.1.trans_le (min_le_left _ _)

theorem comparisonWidth_phase_bound :
    |(comparisonWidth m hm a ha haC η hη : ℝ)| < finiteWidthBound m hm := by
  rw [abs_of_pos (comparisonWidth_pos m hm a ha haC η hη)]
  exact (comparisonWidth_spec m hm a ha haC η hη).2.1.trans_le (min_le_right _ _)

theorem comparisonWidth_ne_zero : comparisonWidth m hm a ha haC η hη ≠ zeroPhysicalWidth m hm :=
  (comparisonWidth_spec m hm a ha haC η hη).2.2.1

theorem comparisonWidth_avoids_inverseBowl (κ τ : unitInterval) (z : Circle) (t : unitInterval)
    (hta : a ≤ (t : ℝ)) (htb : (t : ℝ) ≤ 1 - a) :
    phaseBand m hm (κ : ℝ) z t (comparisonWidth m hm a ha haC η hη : ℝ) ∉
      (fun p => positivePortInverse m hm ((τ : ℝ), p)) '' negativeBowlSet m hm :=
  (comparisonWidth_spec m hm a ha haC η hη).2.2.2 κ τ z t hta htb

/-- Only the actual transverse phase moves; the original finite x clock and
amplitude remain exactly those at the internally chosen positive width. -/
def bandHomotopy : C(unitInterval × unitInterval, R3) where
  toFun q := phaseBand m hm 1
    (finiteWidthCollaredHomotopy m hm (comparisonWidth m hm a ha haC η hη : ℝ)
      (comparisonWidth_phase_bound m hm a ha haC η hη) q)
    q.2 (comparisonWidth m hm a ha haC η hη : ℝ)
  continuous_toFun :=
    by
      let H : C(unitInterval × unitInterval, Circle) :=
        (finiteWidthCollaredHomotopy m hm (comparisonWidth m hm a ha haC η hη : ℝ)
          (comparisonWidth_phase_bound m hm a ha haC η hη)).toHomotopy.toContinuousMap
      have hQ : Continuous (fun q : unitInterval × unitInterval =>
          ((1 : ℝ), H q, q.2, (comparisonWidth m hm a ha haC η hη : ℝ))) :=
        (continuous_const : Continuous (fun _ : unitInterval × unitInterval => (1 : ℝ))).prodMk
          (H.continuous.prodMk (continuous_snd.prodMk continuous_const))
      exact Continuous.comp
        (g := fun q : ℝ × Circle × unitInterval × ℝ =>
          phaseBand m hm q.1 q.2.1 q.2.2.1 q.2.2.2)
        (f := fun q : unitInterval × unitInterval =>
          ((1 : ℝ), H q, q.2, (comparisonWidth m hm a ha haC η hη : ℝ)))
        (phaseBand_joint_continuous m hm) hQ

theorem bandHomotopy_zero (t : unitInterval) :
    bandHomotopy m hm a ha haC η hη (0, t) =
      inverseBandCurve m hm t (comparisonWidth m hm a ha haC η hη : ℝ) :=
  finiteWidthCollaredHomotopy_initial_band m hm _ _ t

theorem bandHomotopy_one (t : unitInterval) :
    bandHomotopy m hm a ha haC η hη (1, t) =
      phaseBand m hm 1 (collaredStandardLoop m hm t) t
        (comparisonWidth m hm a ha haC η hη : ℝ) := by
  change phaseBand m hm 1 _ _ _ = _
  rw [finiteWidthCollaredHomotopy_one, collaredStandardLoop_apply]

include haC in
private theorem smaller_collar_subset (t : unitInterval)
    (ht : (t : ℝ) ≤ a ∨ 1 - a ≤ (t : ℝ)) : t ∈ finitePhaseCollar m hm := by
  rcases ht with ht | ht
  · exact Or.inl (ht.trans haC)
  · right
    linarith

theorem bandHomotopy_collar (τ t : unitInterval)
    (ht : (t : ℝ) ≤ a ∨ 1 - a ≤ (t : ℝ)) :
    bandHomotopy m hm a ha haC η hη (τ, t) =
      inverseBandCurve m hm t (comparisonWidth m hm a ha haC η hη : ℝ) := by
  have htC := smaller_collar_subset m hm a haC t ht
  change phaseBand m hm 1 _ _ _ = _
  rw [finiteWidthCollaredHomotopy_fixed _ _ _ _ τ t htC]
  rw [← actual_finite_rawPhase_collar m hm t
    (comparisonWidth m hm a ha haC η hη : ℝ) htC
    (comparisonWidth_phase_bound m hm a ha haC η hη)]
  exact phaseBand_rawPhase_eq_inverseBandCurve m hm t _

theorem bandHomotopy_endpoints (τ : unitInterval) (e : Fin 2) :
    bandHomotopy m hm a ha haC η hη (τ, endpointClock e) =
      inverseBandCurve m hm (endpointClock e) (comparisonWidth m hm a ha haC η hη : ℝ) := by
  apply bandHomotopy_collar
  fin_cases e
  · exact Or.inl ha.le
  · right
    change 1 - a ≤ 1
    linarith

/-- The whole original zero circle is handled: actual whole-curve separation
on the fixed collars, and graph-core/whole-Bowl separation on the middle. -/
theorem bandHomotopy_ne_inverseZeroCircle (τ t : unitInterval) (s : LoopCircle) :
    bandHomotopy m hm a ha haC η hη (τ, t) ≠
      positivePortInverse m hm (1, (actualZeroCircle m hm s : R3)) := by
  by_cases ht : (t : ℝ) ≤ a ∨ 1 - a ≤ (t : ℝ)
  · rw [bandHomotopy_collar m hm a ha haC η hη τ t ht]
    exact inverseBandCurve_ne_inverseZeroCircle m hm _
      (comparisonWidth_ne_zero m hm a ha haC η hη) t s
  · have hta : a ≤ (t : ℝ) := le_of_lt (lt_of_not_ge (fun h => ht (Or.inl h)))
    have htb : (t : ℝ) ≤ 1 - a := le_of_lt (lt_of_not_ge (fun h => ht (Or.inr h)))
    rcases actualCircle_band_or_bowl m hm (zeroPhysicalWidth m hm) s with ⟨v, hv⟩ | ⟨v, hv⟩
    · have he : positivePortInverse m hm (1, (actualZeroCircle m hm s : R3)) =
          inverseBandCurve m hm v 0 := by
        change positivePortInverse m hm
          (1, (actualCircle m hm (zeroPhysicalWidth m hm) s : R3)) = _
        rw [hv]
        exact (inverseBandCurve_eq_actual m hm v (zeroPhysicalWidth m hm)).symm
      rw [he]
      exact phaseBand_ne_inverseBand_zero m hm _ t v _
        (comparisonWidth_pos m hm a ha haC η hη)
    · have havoid := comparisonWidth_avoids_inverseBowl m hm a ha haC η hη 1 1
        (finiteWidthCollaredHomotopy m hm (comparisonWidth m hm a ha haC η hη : ℝ)
          (comparisonWidth_phase_bound m hm a ha haC η hη) (τ, t)) t hta htb
      intro he
      apply havoid
      refine ⟨(actualBowlStrip m hm (v, zeroPhysicalWidth m hm) : R3),
        actualBowlStrip_mem_bowl m hm v (zeroPhysicalWidth m hm), ?_⟩
      have hInv := congrArg (fun p : PositiveCarrier m hm => positivePortInverse m hm (1, (p : R3))) hv
      exact hInv.symm.trans he.symm

end KnotHolonomy.ProofExecution20261018.Task0302.CollaredPhaseBand
