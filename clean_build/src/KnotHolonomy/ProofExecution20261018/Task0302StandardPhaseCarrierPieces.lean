import KnotHolonomy.ProofExecution20261018.Task0302ActualPhaseOneRibbon
import KnotHolonomy.ProofExecution20261018.Task0302PhaseBandSeparation
import KnotHolonomy.ProofExecution20261018.Task0302PhaseComparisonData

/-!
# Actual standard-phase pieces during graph-height and port contraction

The first band has the original finite physical width and clock, with the
verified collared standard phase.  Its return is the same actual Bowl strip
under the actual supported inverse.  The second circle is the original
zero reference circle under the verified whole graph-carrier deformation.

All reference-piece separation is obtained from the actual carrier injection
and the literal original width-separated reference circles.  A common actual
cap and compact middle width are consumed below, without a noncollision input.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.StandardPhaseCarrierPieces

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass IntegralTorusGaussCycle
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine
open SmoothTwistBox
open DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertPositivePortMotion DoubleTwistSeifertBandLocalGeometry
open ActualFoldStraightening ActualBandParallelStrip ActualParallelLoops
open ActualBandTransverseFrame ActualPhaseOneRibbon
open BowlSlitBinding ReferenceCarrierDeformation ReferenceGraphRibbon
open ReferenceGraphCarrierDeformation ReferenceParallelLoops
open UniformPhaseBowlAvoidance PhaseBandSeparation
open TransverseGraphSeparation ActualPhaseWinding PhaseComparisonData
open CollaredPhaseHomotopy FiniteWidthPhaseHomotopy

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)

/-- The actual finite-width band with the already constructed standard phase. -/
def standardBand (κ : ℝ) (t : unitInterval) (y : ℝ) : R3 :=
  phaseBand m hm κ (collaredStandardLoop m hm t) t y

theorem standardBand_joint_continuous :
    Continuous (fun q : ℝ × unitInterval × ℝ => standardBand m hm q.1 q.2.1 q.2.2) := by
  have hz : Continuous (fun q : ℝ × unitInterval × ℝ => collaredStandardLoop m hm q.2.1) :=
    (collaredStandardLoop m hm).continuous.comp (continuous_fst.comp continuous_snd)
  have hq : Continuous (fun q : ℝ × unitInterval × ℝ =>
      (q.1, collaredStandardLoop m hm q.2.1, q.2.1, q.2.2)) :=
    continuous_fst.prodMk (hz.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd)))
  exact Continuous.comp
    (g := fun q : ℝ × Circle × unitInterval × ℝ =>
      phaseBand m hm q.1 q.2.1 q.2.2.1 q.2.2.2)
    (f := fun q : ℝ × unitInterval × ℝ =>
      (q.1, collaredStandardLoop m hm q.2.1, q.2.1, q.2.2))
    (phaseBand_joint_continuous m hm) hq

/-- The original actual Bowl strip moved by the actual supported inverse. -/
def movedBowl (τ : ℝ) (t : unitInterval) (y : PhysicalWidth m hm) : R3 :=
  positivePortInverse m hm (τ, (actualBowlStrip m hm (t, y) : R3))

theorem movedBowl_joint_continuous :
    Continuous (fun q : ℝ × unitInterval × PhysicalWidth m hm =>
      movedBowl m hm q.1 q.2.1 q.2.2) := by
  have hb : Continuous (fun q : ℝ × unitInterval × PhysicalWidth m hm =>
      (actualBowlStrip m hm (q.2.1, q.2.2) : R3)) :=
    continuous_subtype_val.comp ((actualBowlStrip m hm).continuous.comp continuous_snd)
  exact (positivePortInverse_joint_smooth m hm).continuous.comp (continuous_fst.prodMk hb)

/-- A literal original reference circle under the actual whole carrier map. -/
def movedReferenceCircle (τ κ : ℝ) (y : PhysicalWidth m hm) : C(LoopCircle, R3) where
  toFun s := graphCarrierMove m hm τ κ (referenceCircle m hm y s : R3)
  continuous_toFun := by
    have hc : Continuous (fun p : ReferenceCarrier m hm => graphCarrierMove m hm τ κ (p : R3)) :=
      (graphCarrierMove_joint_continuous m hm).comp
        ((continuous_const : Continuous (fun _ : ReferenceCarrier m hm => (τ, κ))).prodMk continuous_id)
    exact hc.comp (referenceCircle m hm y).continuous

theorem movedReferenceCircle_joint_continuous (y : PhysicalWidth m hm) :
    Continuous (fun q : (ℝ × ℝ) × LoopCircle =>
      movedReferenceCircle m hm q.1.1 q.1.2 y q.2) :=
  (graphCarrierMove_joint_continuous m hm).comp
    (continuous_fst.prodMk ((referenceCircle m hm y).continuous.comp continuous_snd))

/-- The second closed curve, including its complete original Bowl return. -/
def movedZeroCircle (τ κ : ℝ) : C(LoopCircle, R3) :=
  movedReferenceCircle m hm τ κ (zeroPhysicalWidth m hm)

theorem movedZeroCircle_joint_continuous :
    Continuous (fun q : (ℝ × ℝ) × LoopCircle => movedZeroCircle m hm q.1.1 q.1.2 q.2) :=
  movedReferenceCircle_joint_continuous m hm (zeroPhysicalWidth m hm)

theorem movedZeroCircle_one_one (s : LoopCircle) :
    movedZeroCircle m hm 1 1 s =
      positivePortInverse m hm (1, (actualZeroCircle m hm s : R3)) :=
  referenceEmbedding_refZeroCircle m hm s

theorem movedZeroCircle_zero_zero (s : LoopCircle) :
    movedZeroCircle m hm 0 0 s = (refZeroCircle m hm s : R3) :=
  graphCarrierMove_zero_zero m hm (refZeroCircle m hm s)

theorem graphCarrierMove_referenceSlit (τ κ : ℝ) (t : unitInterval)
    (y : PhysicalWidth m hm) :
    graphCarrierMove m hm τ κ (referenceSlitStrip m hm (t, y) : R3) =
      graphRibbon m hm κ ((t : ℝ), (y : ℝ)) := by
  change graphCarrierMove m hm τ κ (originalZeroSlitStrip m hm ((t : ℝ), (y : ℝ))) = _
  rw [graphCarrierMove_on_slit m hm τ κ _
    ⟨((t : ℝ), (y : ℝ)), ⟨t.property, abs_le.mpr y.property⟩, rfl⟩,
    ambientGraph_slit]

theorem movedBowl_eq_graphCarrierMove (τ κ : ℝ) (t : unitInterval)
    (y : PhysicalWidth m hm) :
    movedBowl m hm τ t y = graphCarrierMove m hm τ κ (referenceBowlStrip m hm (t, y) : R3) :=
  (graphCarrierMove_on_bowl m hm τ κ _ (referenceBowlStrip_mem_bowl m hm t y)).symm

theorem referenceCircle_band_or_bowl (y : PhysicalWidth m hm) (s : LoopCircle) :
    (∃ t : unitInterval, referenceCircle m hm y s = referenceSlitStrip m hm (t, y)) ∨
      ∃ t : unitInterval, referenceCircle m hm y s = referenceBowlStrip m hm (t, y) := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  change (∃ t : unitInterval, closedLoopMap (referenceClosedLoop m hm y)
      ((u : ℝ) : LoopCircle) = referenceSlitStrip m hm (t, y)) ∨
    ∃ t : unitInterval, closedLoopMap (referenceClosedLoop m hm y)
      ((u : ℝ) : LoopCircle) = referenceBowlStrip m hm (t, y)
  rw [closedLoopMap_apply]
  have hmem : referenceClosedLoop m hm y u ∈ range (referenceClosedLoop m hm y) := ⟨u, rfl⟩
  rw [referenceClosedLoop_range] at hmem
  rcases hmem with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact Or.inl ⟨t, ht.symm⟩
  · exact Or.inr ⟨t, ht.symm⟩

/-- The whole moved zero circle has exactly its two literal moved pieces. -/
theorem movedZeroCircle_band_or_bowl (τ κ : ℝ) (s : LoopCircle) :
    (∃ t : unitInterval, movedZeroCircle m hm τ κ s = graphRibbon m hm κ ((t : ℝ), 0)) ∨
      ∃ t : unitInterval, movedZeroCircle m hm τ κ s =
        movedBowl m hm τ t (zeroPhysicalWidth m hm) := by
  rcases referenceCircle_band_or_bowl m hm (zeroPhysicalWidth m hm) s with ⟨t, ht⟩ | ⟨t, ht⟩
  · left
    refine ⟨t, ?_⟩
    change graphCarrierMove m hm τ κ (referenceCircle m hm (zeroPhysicalWidth m hm) s : R3) = _
    rw [ht, graphCarrierMove_referenceSlit]
    rfl
  · right
    refine ⟨t, ?_⟩
    change graphCarrierMove m hm τ κ (referenceCircle m hm (zeroPhysicalWidth m hm) s : R3) = _
    rw [ht, ← movedBowl_eq_graphCarrierMove]

private theorem reference_range_mem_circle (y : PhysicalWidth m hm)
    (p : ReferenceCarrier m hm) (hp : p ∈ range (referenceClosedLoop m hm y)) :
    ∃ s : LoopCircle, referenceCircle m hm y s = p := by
  obtain ⟨t, ht⟩ := hp
  refine ⟨((t : ℝ) : LoopCircle), ?_⟩
  change closedLoopMap (referenceClosedLoop m hm y) ((t : ℝ) : LoopCircle) = p
  rw [closedLoopMap_apply]
  exact ht

private theorem reference_range_ne_zero (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (p : ReferenceCarrier m hm)
    (hp : p ∈ range (referenceClosedLoop m hm y)) (s : LoopCircle) :
    p ≠ refZeroCircle m hm s := by
  intro he
  obtain ⟨u, hu⟩ := reference_range_mem_circle m hm y p hp
  exact hy (referenceCircle_parameter_eq_of_eq m hm u s y (zeroPhysicalWidth m hm) (hu.trans he))

/-- Bowl-first points avoid the entire moved zero circle by the original
whole-carrier injection, uniformly in port time and nonnegative height. -/
theorem movedBowl_ne_movedZeroCircle (τ κ : ℝ) (hκ : 0 ≤ κ)
    (y : PhysicalWidth m hm) (hy : y ≠ zeroPhysicalWidth m hm)
    (t : unitInterval) (s : LoopCircle) :
    movedBowl m hm τ t y ≠ movedZeroCircle m hm τ κ s := by
  rw [movedBowl_eq_graphCarrierMove m hm τ κ t y]
  intro he
  have hp : referenceBowlStrip m hm (t, y) = refZeroCircle m hm s :=
    Subtype.ext (graphCarrierMove_injOn m hm τ κ hκ
      (referenceBowlStrip m hm (t, y)).property (refZeroCircle m hm s).property he)
  apply reference_range_ne_zero m hm y hy _ ?_ s hp
  rw [referenceClosedLoop_range]
  exact Or.inr ⟨t, rfl⟩

/-- Any positive-width graph-ribbon point avoids the whole moved zero circle.
This is the actual carrier map on the original slit source, not a new chart. -/
theorem graphRibbon_ne_movedZeroCircle (τ κ : ℝ) (hκ : 0 ≤ κ)
    (y : PhysicalWidth m hm) (hy : y ≠ zeroPhysicalWidth m hm)
    (t : unitInterval) (s : LoopCircle) :
    graphRibbon m hm κ ((t : ℝ), (y : ℝ)) ≠ movedZeroCircle m hm τ κ s := by
  rw [← graphCarrierMove_referenceSlit m hm τ κ t y]
  intro he
  have hp : referenceSlitStrip m hm (t, y) = refZeroCircle m hm s :=
    Subtype.ext (graphCarrierMove_injOn m hm τ κ hκ
      (referenceSlitStrip m hm (t, y)).property (refZeroCircle m hm s).property he)
  apply reference_range_ne_zero m hm y hy _ ?_ s hp
  rw [referenceClosedLoop_range]
  exact Or.inl ⟨t, rfl⟩

theorem phaseBand_one_eq_heightPoint (κ : ℝ) (t : unitInterval) (y : ℝ)
    (hc : splitThreshold m hm < Real.cos
      (fullPhase m (expandedClock m hm t y))) :
    phaseBand m hm κ 1 t y = heightPoint m hm κ t y := by
  have hz := rawPhase_eq_one_of_threshold_lt m hm (expandedClock m hm t y) hc
  have hn := norm_mul_rawPhase_re m hm (expandedClock m hm t y)
  rw [hz] at hn
  have hnorm : ‖rawCoefficients m hm (expandedClock m hm t y)‖ =
      Real.cos (fullPhase m (expandedClock m hm t y)) := by
    change ‖rawCoefficients m hm (expandedClock m hm t y)‖ * 1 = _ at hn
    simpa only [mul_one] using hn
  have hA : phaseAmplitude m hm t y = ribbonAmplitude m hm t y := by
    unfold phaseAmplitude ribbonAmplitude
    rw [hnorm]
  ext i
  fin_cases i <;> simp [phaseBand, heightPoint, hA]
  rfl

theorem movedBowl_end (τ : ℝ) (e : Fin 2) (y : PhysicalWidth m hm) :
    movedBowl m hm τ (endpointClock e) y =
      originalZeroSlitStrip m hm ((endpointClock e : ℝ), (y : ℝ)) := by
  rw [movedBowl_eq_graphCarrierMove m hm τ 0]
  fin_cases e
  · change graphCarrierMove m hm τ 0 (referenceBowlStrip m hm (0, y) : R3) = _
    rw [(referenceBowlStrip_first_last m hm y).1, graphCarrierMove_referenceSlit, graphRibbon_zero]
    rfl
  · change graphCarrierMove m hm τ 0 (referenceBowlStrip m hm (1, y) : R3) = _
    rw [(referenceBowlStrip_first_last m hm y).2, graphCarrierMove_referenceSlit, graphRibbon_zero]
    rfl

/-- The actual standard-phase endpoints match the SAME original port axes
at every real graph height; the original cap width and phase bound suffice. -/
theorem standardBand_end (κ : ℝ) (e : Fin 2) (y : PhysicalWidth m hm)
    (hy : |(y : ℝ)| < finiteWidthBound m hm) :
    standardBand m hm κ (endpointClock e) (y : ℝ) =
      originalZeroSlitStrip m hm ((endpointClock e : ℝ), (y : ℝ)) := by
  have hz : collaredStandardLoop m hm (endpointClock e) = 1 := by
    fin_cases e
    · exact (collaredStandardLoop m hm).source
    · exact (collaredStandardLoop m hm).target
  have ht : endpointClock e ∈ finitePhaseCollar m hm := by
    fin_cases e
    · exact Or.inl (finiteCollarWidth_pos m hm).le
    · right
      change 1 - finiteCollarWidth m hm ≤ 1
      linarith [finiteCollarWidth_pos m hm]
  have hc := actual_finite_collar_margin m hm (endpointClock e) (y : ℝ) ht hy
  have hyA : |ribbonAmplitude m hm (endpointClock e) (y : ℝ)| ≤ collarHalfWidth m hm := by
    rw [ribbonAmplitude_end m hm e (y : ℝ) (abs_le.mpr y.property)]
    exact abs_le.mpr y.property
  rw [standardBand, hz, phaseBand_one_eq_heightPoint m hm κ _ _ hc,
    heightPoint_eq_graphRibbon m hm κ _ _ hyA,
    ribbonParameter_end m hm e (y : ℝ) (abs_le.mpr y.property),
    ribbonAmplitude_end m hm e (y : ℝ) (abs_le.mpr y.property)]
  apply graphRibbon_edge_fixed m hm κ _ _ _ (abs_le.mpr y.property)
  fin_cases e
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem standardBand_end_eq_movedBowl (κ τ : ℝ) (e : Fin 2) (y : PhysicalWidth m hm)
    (hy : |(y : ℝ)| < finiteWidthBound m hm) :
    standardBand m hm κ (endpointClock e) (y : ℝ) = movedBowl m hm τ (endpointClock e) y :=
  (standardBand_end m hm κ e y hy).trans (movedBowl_end m hm τ e y).symm

private theorem graphRibbon_zero_eq_graphCore (κ : ℝ) (t : unitInterval) :
    graphRibbon m hm κ ((t : ℝ), 0) = graphCore m hm κ (trimmedClock m hm t) := by
  rw [← phaseBand_zero m hm κ (1 : Circle) t]
  ext i
  fin_cases i <;> simp [phaseBand, graphCore, phaseAmplitude_zero, expandedClock_zero]

/-- Every unit phase at a positive actual physical width avoids the whole
zero graph ribbon, at every real graph height. -/
theorem standardBand_ne_graphRibbon_zero (κ : ℝ) (t v : unitInterval)
    (y : PhysicalWidth m hm) (hy : 0 < (y : ℝ)) :
    standardBand m hm κ t (y : ℝ) ≠ graphRibbon m hm κ ((v : ℝ), 0) := by
  rw [graphRibbon_zero_eq_graphCore]
  exact phaseBand_ne_graphCore m hm κ (collaredStandardLoop m hm t) t y hy _

variable (η : ℝ) (hη : 0 < η)
local notation "w" => chosenWidth m hm η hη

/-- The SAME internally selected cap data used in every subsequent stage. -/
theorem standardBand_collar_eq_graphRibbon (κ : ℝ) (t : unitInterval)
    (ht : (t : ℝ) ≤ commonCollar m hm ∨ 1 - commonCollar m hm ≤ (t : ℝ)) :
    standardBand m hm κ t (w : ℝ) =
      graphRibbon m hm κ (ribbonParameter m hm t (w : ℝ), ribbonAmplitude m hm t (w : ℝ)) := by
  obtain ⟨hcos, _, _, _, _, _, _, hheight, _⟩ := chosenWidth_cap m hm η hη t ht
  have hphase : t ∈ phaseCollar m hm := by
    have hle := (commonCollar_lt_finite m hm).trans (finiteCollarWidth_lt_phase m hm)
    rcases ht with ht | ht
    · exact Or.inl (ht.trans_lt hle)
    · right
      linarith
  rw [standardBand, collaredStandardLoop_fixed m hm t hphase,
    phaseBand_one_eq_heightPoint m hm κ t (w : ℝ) hcos]
  exact hheight κ

/-- Cap points are actual positive-width slit-source points under the same
whole carrier map, so they avoid the entire second circle. -/
theorem standardBand_collar_ne_movedZeroCircle (τ κ : ℝ) (hκ : 0 ≤ κ)
    (t : unitInterval) (s : LoopCircle)
    (ht : (t : ℝ) ≤ commonCollar m hm ∨ 1 - commonCollar m hm ≤ (t : ℝ)) :
    standardBand m hm κ t (w : ℝ) ≠ movedZeroCircle m hm τ κ s := by
  obtain ⟨_, _, hApos, hAlt, hs, _, _, _, _⟩ := chosenWidth_cap m hm η hη t ht
  let A : PhysicalWidth m hm := ⟨ribbonAmplitude m hm t (w : ℝ), by
    exact ⟨by linarith [collarHalfWidth_pos m hm], hAlt.le⟩⟩
  let u : unitInterval := ⟨ribbonParameter m hm t (w : ℝ), hs⟩
  have hAne : A ≠ zeroPhysicalWidth m hm := by
    intro he
    have hz : ribbonAmplitude m hm t (w : ℝ) = 0 := congrArg Subtype.val he
    linarith
  rw [standardBand_collar_eq_graphRibbon m hm η hη κ t ht]
  exact graphRibbon_ne_movedZeroCircle m hm τ κ hκ A hAne u s

/-- The complete standard band avoids the entire moved second curve.
The actual common choice supplies every middle and cap premise internally. -/
theorem standardBand_ne_movedZeroCircle (κ τ : unitInterval) (t : unitInterval) (s : LoopCircle) :
    standardBand m hm (κ : ℝ) t (w : ℝ) ≠ movedZeroCircle m hm (τ : ℝ) (κ : ℝ) s := by
  by_cases ht : (t : ℝ) ≤ commonCollar m hm ∨ 1 - commonCollar m hm ≤ (t : ℝ)
  · exact standardBand_collar_ne_movedZeroCircle m hm η hη τ κ κ.property.1 t s ht
  · have hta : commonCollar m hm ≤ (t : ℝ) :=
      le_of_lt (lt_of_not_ge (fun h => ht (Or.inl h)))
    have htb : (t : ℝ) ≤ 1 - commonCollar m hm :=
      le_of_lt (lt_of_not_ge (fun h => ht (Or.inr h)))
    rcases movedZeroCircle_band_or_bowl m hm (τ : ℝ) (κ : ℝ) s with ⟨v, hv⟩ | ⟨v, hv⟩
    · rw [hv]
      exact standardBand_ne_graphRibbon_zero m hm κ t v w (chosenWidth_pos m hm η hη)
    · rw [hv]
      intro he
      apply chosenWidth_avoids_inverseBowl m hm η hη κ τ (collaredStandardLoop m hm t) t hta htb
      exact ⟨(actualBowlStrip m hm (v, zeroPhysicalWidth m hm) : R3),
        actualBowlStrip_mem_bowl m hm v (zeroPhysicalWidth m hm), he.symm⟩

/-- The selected Bowl first piece uses the same original positive width. -/
theorem chosen_movedBowl_ne_movedZeroCircle (τ κ : ℝ) (hκ : 0 ≤ κ)
    (t : unitInterval) (s : LoopCircle) :
    movedBowl m hm τ t w ≠ movedZeroCircle m hm τ κ s :=
  movedBowl_ne_movedZeroCircle m hm τ κ hκ w (chosenWidth_ne_zero m hm η hη) t s

end KnotHolonomy.ProofExecution20261018.Task0302.StandardPhaseCarrierPieces
