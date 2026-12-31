import KnotHolonomy.ProofExecution20261018.Task0302ElevenPhaseWidth
import KnotHolonomy.ProofExecution20261018.Task0302ElevenParallelGauss
import KnotHolonomy.ProofExecution20261018.Task0302StandardPhaseCarrierPieces

/-!
# Actual physical-zero standard-phase and original Bowl pieces

The first band is the literal physical translation of the original finite
standard-phase band. Its return is the original constant-y K-cell Bowl
connector, moved by the same actual supported inverse as the second return.
The second band is the literal translated zero graph ribbon.

The original cap axes are fixed at every real port time, so all endpoints
match for every real graph-height and port-time parameter. The exact global
y coordinate separates the first Bowl from both second pieces. The first
band avoids the second graph by the verified transverse calculation; its
middle avoids the whole inverse Bowl by the actual compact-width supplier,
while its fixed phase-one collars have strictly positive y.

No closed Gauss map or numerical 11 value is asserted here.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.ElevenPhaseCarrierPieces

open KnotHolonomy.Geometry KnotHolonomy.Family
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex
open DoubleTwistSeifertPositiveBandPreparation DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl DoubleTwistSeifertPositivePortMotion
open DoubleTwistSeifertGlobalPortSources (portGraph frame)
open SeifertPositiveSurfaceSpine
open BowlSlitBinding ActualFoldStraightening ActualBandParallelStrip
open ActualBandTransverseFrame UniformPhaseBowlAvoidance PhaseBandSeparation
open CollaredPhaseHomotopy FiniteWidthPhaseHomotopy
open ElevenBandTranslation ElevenBowlConnector ElevenGraphBowlSeparation
open ElevenPhaseWidth

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)

/-- Same finite-width clock and standard circle phase in physical zero. -/
def standardBand (κ : ℝ) (t : unitInterval) (y : ℝ) : R3 :=
  bandTranslation m + StandardPhaseCarrierPieces.standardBand m hm κ t y

/-- The original actual Bowl return under the same supported inverse. -/
def movedBowl (τ : ℝ) (t : unitInterval) (y : PhysicalWidth m hm) : R3 :=
  positivePortInverse m hm (τ, bowlConnector m hm ((t : ℝ), (y : ℝ)))

/-- The complete second band, at the original zero physical width. -/
def graphZero (κ : ℝ) (t : unitInterval) : R3 :=
  elevenGraphRibbon m hm κ ((t : ℝ), 0)

/-- The original second Bowl return, at zero physical width. -/
def movedZeroBowl (τ : ℝ) (t : unitInterval) : R3 :=
  movedBowl m hm τ t (zeroPhysicalWidth m hm)

theorem standardBand_eq_translatedPhaseBand (κ : ℝ) (t : unitInterval) (y : ℝ) :
    standardBand m hm κ t y =
      translatedPhaseBand m hm κ (collaredStandardLoop m hm t) t y := rfl

theorem standardBand_joint_continuous :
    Continuous (fun q : ℝ × unitInterval × ℝ => standardBand m hm q.1 q.2.1 q.2.2) :=
  continuous_const.add (StandardPhaseCarrierPieces.standardBand_joint_continuous m hm)

theorem movedBowl_eq_inverse_actualBowlStrip (τ : ℝ) (t : unitInterval)
    (y : PhysicalWidth m hm) :
    movedBowl m hm τ t y = positivePortInverse m hm
      (τ, (ElevenParallelLoops.actualBowlStrip m hm (t, y) : R3)) := rfl

theorem movedBowl_joint_continuous :
    Continuous (fun q : ℝ × unitInterval × PhysicalWidth m hm =>
      movedBowl m hm q.1 q.2.1 q.2.2) := by
  have hb : Continuous (fun q : ℝ × unitInterval × PhysicalWidth m hm =>
      (ElevenParallelLoops.actualBowlStrip m hm (q.2.1, q.2.2) : R3)) :=
    continuous_subtype_val.comp
      ((ElevenParallelLoops.actualBowlStrip m hm).continuous.comp continuous_snd)
  exact (positivePortInverse_joint_smooth m hm).continuous.comp (continuous_fst.prodMk hb)

theorem graphZero_joint_continuous :
    Continuous (fun q : ℝ × unitInterval => graphZero m hm q.1 q.2) := by
  exact (elevenGraphRibbon_joint_smooth m hm).continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const))

theorem movedZeroBowl_joint_continuous :
    Continuous (fun q : ℝ × unitInterval => movedZeroBowl m hm q.1 q.2) := by
  change Continuous (fun q : ℝ × unitInterval =>
    movedBowl m hm q.1 q.2 (zeroPhysicalWidth m hm))
  exact Continuous.comp
    (g := fun q : ℝ × unitInterval × PhysicalWidth m hm =>
      movedBowl m hm q.1 q.2.1 q.2.2)
    (f := fun q : ℝ × unitInterval => (q.1, q.2, zeroPhysicalWidth m hm))
    (movedBowl_joint_continuous m hm)
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

/-- Every actual Bowl point retains its literal physical width through every
real inverse-port time. -/
theorem movedBowl_coordinate_one (τ : ℝ) (t : unitInterval) (y : PhysicalWidth m hm) :
    movedBowl m hm τ t y 1 = (y : ℝ) := by
  rw [movedBowl, ElevenParallelGauss.positivePortInverse_coordinate_one,
    bowlConnector_coordinate_one]

theorem movedZeroBowl_coordinate_one (τ : ℝ) (t : unitInterval) :
    movedZeroBowl m hm τ t 1 = 0 :=
  movedBowl_coordinate_one m hm τ t (zeroPhysicalWidth m hm)

theorem graphZero_coordinate_one (κ : ℝ) (t : unitInterval) :
    graphZero m hm κ t 1 = 0 := by
  rw [graphZero, elevenGraphRibbon_formula m hm κ t 0
    (by simpa using (collarHalfWidth_pos m hm).le)]
  rfl

theorem standardBand_coordinate_one (κ : ℝ) (t : unitInterval) (y : ℝ) :
    standardBand m hm κ t y 1 =
      phaseAmplitude m hm t y * (collaredStandardLoop m hm t : ℂ).re := by
  simp [standardBand, StandardPhaseCarrierPieces.standardBand, phaseBand,
    bandTranslation, physicalTranslation]

/-- The literal zero-width standard band is the same translated graph. -/
theorem standardBand_zero (κ : ℝ) (t : unitInterval) :
    standardBand m hm κ t 0 = graphZero m hm κ t := by
  rw [standardBand_eq_translatedPhaseBand, translatedPhaseBand_zero]
  rfl

private theorem positivePort_axis_fixed_closed (a : Fin 4) (τ y : ℝ)
    (hy : |y| ≤ 3 * endRadius m hm a / 2) :
    positivePortMap m hm (τ, portGraph m hm a y) = portGraph m hm a y := by
  have hframe : portGraph m hm a y = frame m hm a (attachingSides a) ![y, 0, 0] := by
    ext i
    fin_cases i <;> simp [portGraph, frame]
  have hp : portGraph m hm a y ∈
      DoubleTwistSeifertGlobalPortSeparation.reservedTube m hm a (rootRadius m hm) := by
    rw [hframe]
    exact fullSignedCap_mem_reserved m hm a y 0 hy
      (by simpa using (commonFoldWidth_spec m hm).1.le)
  rw [positivePortMap, independent_on_reserved m hm (fun _ => τ) a _ hp]
  exact port_axis_fixed m hm a τ y

private theorem positivePortInverse_axis_fixed_closed (a : Fin 4) (τ y : ℝ)
    (hy : |y| ≤ 3 * endRadius m hm a / 2) :
    positivePortInverse m hm (τ, portGraph m hm a y) = portGraph m hm a y := by
  have h := positivePort_inverse_left m hm τ (portGraph m hm a y)
  rw [positivePort_axis_fixed_closed m hm a τ y hy] at h
  exact h

/-- Both Bowl endpoints are the original physical-zero cap axes, fixed at
every real port time. -/
theorem movedBowl_end (τ : ℝ) (e : Fin 2) (y : PhysicalWidth m hm) :
    movedBowl m hm τ (endpointClock e) y =
      bandTranslation m + originalZeroSlitStrip m hm ((endpointClock e : ℝ), (y : ℝ)) := by
  have hy := abs_le.mpr y.property
  have hB := bowlConnector_port_endpoints m hm (y : ℝ) hy
  have hS := elevenFlatStrip_endpoints m hm (y : ℝ) hy
  fin_cases e
  · change positivePortInverse m hm (τ, bowlConnector m hm (0, (y : ℝ))) =
      elevenFlatStrip m hm (0, (y : ℝ))
    rw [hB.1, hS.1]
    apply positivePortInverse_axis_fixed_closed m hm 1 τ y
    have h := hy.trans (collarHalfWidth_le_first0 m hm)
    linarith [endRadius_pos m hm 1]
  · change positivePortInverse m hm (τ, bowlConnector m hm (1, (y : ℝ))) =
      elevenFlatStrip m hm (1, (y : ℝ))
    rw [hB.2, hS.2]
    apply positivePortInverse_axis_fixed_closed m hm 3 τ y
    have h := hy.trans (collarHalfWidth_le_last0 m hm)
    linarith [endRadius_pos m hm 3]

/-- Every real graph height has the same actual cap endpoints. -/
theorem standardBand_end (κ : ℝ) (e : Fin 2) (y : PhysicalWidth m hm)
    (hy : |(y : ℝ)| < finiteWidthBound m hm) :
    standardBand m hm κ (endpointClock e) (y : ℝ) =
      bandTranslation m + originalZeroSlitStrip m hm ((endpointClock e : ℝ), (y : ℝ)) := by
  rw [standardBand, StandardPhaseCarrierPieces.standardBand_end m hm κ e y hy]

theorem standardBand_end_eq_movedBowl (κ τ : ℝ) (e : Fin 2) (y : PhysicalWidth m hm)
    (hy : |(y : ℝ)| < finiteWidthBound m hm) :
    standardBand m hm κ (endpointClock e) (y : ℝ) =
      movedBowl m hm τ (endpointClock e) y :=
  (standardBand_end m hm κ e y hy).trans (movedBowl_end m hm τ e y).symm

theorem graphZero_end_eq_movedZeroBowl (κ τ : ℝ) (e : Fin 2) :
    graphZero m hm κ (endpointClock e) = movedZeroBowl m hm τ (endpointClock e) := by
  rw [← standardBand_zero]
  exact standardBand_end_eq_movedBowl m hm κ τ e (zeroPhysicalWidth m hm)
    (by change |(0 : ℝ)| < finiteWidthBound m hm
        simpa only [abs_zero] using (finiteWidthBound_pos m hm))

/-- At height one the zero graph is the actual original physical-zero
band after its actual supported inverse, at the same source clock. -/
theorem graphZero_one_eq_inverseBand_zero (t : unitInterval) :
    graphZero m hm 1 t = inverseElevenBandCurve m hm t 0 := by
  have h := translatedPhaseBand_rawPhase_eq_inverseElevenBandCurve m hm t 0
  rw [translatedPhaseBand_zero] at h
  exact h

theorem graphZero_one_eq_inverse_actualBand (t : unitInterval) :
    graphZero m hm 1 t = positivePortInverse m hm
      (1, (elevenBandStrip m hm (t, zeroPhysicalWidth m hm) : R3)) :=
  (graphZero_one_eq_inverseBand_zero m hm t).trans
    (inverseElevenBandCurve_eq_actual m hm t (zeroPhysicalWidth m hm))

theorem movedBowl_zero (t : unitInterval) (y : PhysicalWidth m hm) :
    movedBowl m hm 0 t y = bowlConnector m hm ((t : ℝ), (y : ℝ)) := by
  have h := positivePort_inverse_left m hm 0 (bowlConnector m hm ((t : ℝ), (y : ℝ)))
  simpa only [movedBowl, positivePort_zero] using h

/-- Translation cancels, so the verified actual transverse calculation
separates every positive finite-width band from the complete zero graph. -/
theorem standardBand_ne_graphZero (κ : ℝ) (t v : unitInterval)
    (y : PhysicalWidth m hm) (hy : 0 < (y : ℝ)) :
    standardBand m hm κ t (y : ℝ) ≠ graphZero m hm κ v := by
  intro he
  apply StandardPhaseCarrierPieces.standardBand_ne_graphRibbon_zero m hm κ t v y hy
  change bandTranslation m + StandardPhaseCarrierPieces.standardBand m hm κ t (y : ℝ) =
      bandTranslation m + ReferenceGraphRibbon.graphRibbon m hm κ ((v : ℝ), 0) at he
  exact add_left_cancel he

/-- All first Bowl points have positive y, while the whole second graph has y=0. -/
theorem movedBowl_ne_graphZero (τ κ : ℝ) (t v : unitInterval)
    (y : PhysicalWidth m hm) (hy : 0 < (y : ℝ)) :
    movedBowl m hm τ t y ≠ graphZero m hm κ v := by
  intro he
  have h := congrFun he 1
  rw [movedBowl_coordinate_one, graphZero_coordinate_one] at h
  exact hy.ne' h

/-- The literal constant-y coordinates separate the two original Bowl
returns at every real common port time. -/
theorem movedBowl_ne_movedZeroBowl (τ : ℝ) (t v : unitInterval)
    (y : PhysicalWidth m hm) (hy : 0 < (y : ℝ)) :
    movedBowl m hm τ t y ≠ movedZeroBowl m hm τ v := by
  intro he
  have h := congrFun he 1
  rw [movedBowl_coordinate_one, movedZeroBowl_coordinate_one] at h
  exact hy.ne' h

private theorem comparison_collar_mem_finite (t : unitInterval)
    (ht : (t : ℝ) ≤ comparisonCollar m hm ∨ 1 - comparisonCollar m hm ≤ (t : ℝ)) :
    t ∈ finitePhaseCollar m hm := by
  rcases ht with ht | ht
  · exact Or.inl (ht.trans (comparisonCollar_le_finite m hm))
  · right
    linarith [comparisonCollar_le_finite m hm]

/-- The actual standard phase equals one on the same fixed comparison collars. -/
theorem standardBand_collar_coordinate_one (κ : ℝ) (t : unitInterval) (y : ℝ)
    (ht : (t : ℝ) ≤ comparisonCollar m hm ∨ 1 - comparisonCollar m hm ≤ (t : ℝ)) :
    standardBand m hm κ t y 1 = phaseAmplitude m hm t y := by
  have hphase := finitePhaseCollar_subset_phaseCollar m hm
    (comparison_collar_mem_finite m hm t ht)
  rw [standardBand_coordinate_one, collaredStandardLoop_fixed m hm t hphase]
  simp

/-- In the fixed endpoint collars, height one is literally the original
finite-width band after the actual port inverse. -/
theorem standardBand_collar_one_eq_inverse_actualBand (t : unitInterval)
    (y : PhysicalWidth m hm) (hy : |(y : ℝ)| < finiteWidthBound m hm)
    (ht : (t : ℝ) ≤ comparisonCollar m hm ∨ 1 - comparisonCollar m hm ≤ (t : ℝ)) :
    standardBand m hm 1 t (y : ℝ) = positivePortInverse m hm
      (1, (elevenBandStrip m hm (t, y) : R3)) := by
  have hfinite := comparison_collar_mem_finite m hm t ht
  have hphase := finitePhaseCollar_subset_phaseCollar m hm hfinite
  rw [standardBand_eq_translatedPhaseBand, collaredStandardLoop_fixed m hm t hphase,
    ← actual_finite_rawPhase_collar m hm t (y : ℝ) hfinite hy,
    translatedPhaseBand_rawPhase_eq_inverseElevenBandCurve,
    inverseElevenBandCurve_eq_actual]

variable (η : ℝ) (hη : 0 < η)

/-- On the true endpoint collars, positive physical width gives positive
actual y and therefore excludes the whole zero-width Bowl return. -/
theorem standardBand_collar_ne_movedZeroBowl (κ τ : ℝ) (t v : unitInterval)
    (ht : (t : ℝ) ≤ comparisonCollar m hm ∨ 1 - comparisonCollar m hm ≤ (t : ℝ)) :
    standardBand m hm κ t (comparisonWidth m hm η hη : ℝ) ≠ movedZeroBowl m hm τ v := by
  intro he
  have h := congrFun he 1
  rw [standardBand_collar_coordinate_one m hm κ t _ ht,
    movedZeroBowl_coordinate_one] at h
  exact (phaseAmplitude_pos m hm t (comparisonWidth m hm η hη)
    (comparisonWidth_pos m hm η hη)).ne' h

/-- The same internally chosen original width works for every first band
point and every second Bowl point during the whole [0,1] graph/port motion. -/
theorem standardBand_ne_movedZeroBowl (κ τ : unitInterval) (t v : unitInterval) :
    standardBand m hm (κ : ℝ) t (comparisonWidth m hm η hη : ℝ) ≠
      movedZeroBowl m hm (τ : ℝ) v := by
  by_cases ht : (t : ℝ) ≤ comparisonCollar m hm ∨ 1 - comparisonCollar m hm ≤ (t : ℝ)
  · exact standardBand_collar_ne_movedZeroBowl m hm η hη κ τ t v ht
  · have hta : comparisonCollar m hm ≤ (t : ℝ) :=
      le_of_lt (lt_of_not_ge (fun h => ht (Or.inl h)))
    have htb : (t : ℝ) ≤ 1 - comparisonCollar m hm :=
      le_of_lt (lt_of_not_ge (fun h => ht (Or.inr h)))
    intro he
    apply comparisonWidth_avoids_inverseBowl m hm η hη κ τ (collaredStandardLoop m hm t) t hta htb
    refine ⟨bowlConnector m hm ((v : ℝ), 0),
      bowlConnector_mem m hm v 0 v.property (by simpa using (collarHalfWidth_pos m hm).le), ?_⟩
    exact he.symm

end KnotHolonomy.ProofExecution20261018.Task0302.ElevenPhaseCarrierPieces
