import KnotHolonomy.ProofExecution20261018.Task0302StandardPhaseCarrierPieces
import KnotHolonomy.ProofExecution20261018.Task0302PhaseComparisonData

/-!
# Actual standard-phase pieces while the whole Bowl is flattened

The first standard-phase band stays fixed at graph height zero. The same
original Bowl return and the entire original reference zero circle move by
the literal vertical scaling, including scale zero. The original reference
carrier injection handles its whole pieces and genuine phase-one caps;
the proved actual planar projection gap handles the compact middle.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.VerticalPhaseCarrierPieces

open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap IntegralSingularLoopClass
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine
open DoubleTwistSeifertNegativeBowl
open BowlSlitBinding ActualFoldStraightening ActualBandParallelStrip ActualBandTransverseFrame
open ReferenceCarrierDeformation ReferenceGraphRibbon ReferenceParallelLoops
open BowlVerticalFlattening PhaseProjectionBowlAvoidance
open StandardPhaseCarrierPieces PhaseComparisonData

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)

/-- The entire actual reference curve under the original vertical scaling. -/
def scaledReferenceCircle (ρ : ℝ) (y : PhysicalWidth m hm) : C(LoopCircle, R3) where
  toFun s := verticalScale ρ (referenceCircle m hm y s : R3)
  continuous_toFun := Continuous.comp
    (g := fun q : ℝ × ReferenceCarrier m hm => verticalScale q.1 (q.2 : R3))
    (f := fun s : LoopCircle => (ρ, referenceCircle m hm y s))
    (verticalScale_referenceCarrier_joint_continuous m hm)
    (continuous_const.prodMk (referenceCircle m hm y).continuous)

theorem scaledReferenceCircle_joint_continuous (y : PhysicalWidth m hm) :
    Continuous (fun q : ℝ × LoopCircle => scaledReferenceCircle m hm q.1 y q.2) :=
  Continuous.comp
    (g := fun q : ℝ × ReferenceCarrier m hm => verticalScale q.1 (q.2 : R3))
    (f := fun q : ℝ × LoopCircle => (q.1, referenceCircle m hm y q.2))
    (verticalScale_referenceCarrier_joint_continuous m hm)
    (continuous_fst.prodMk ((referenceCircle m hm y).continuous.comp continuous_snd))

def scaledZeroCircle (ρ : ℝ) : C(LoopCircle, R3) :=
  scaledReferenceCircle m hm ρ (zeroPhysicalWidth m hm)

theorem scaledZeroCircle_joint_continuous :
    Continuous (fun q : ℝ × LoopCircle => scaledZeroCircle m hm q.1 q.2) :=
  scaledReferenceCircle_joint_continuous m hm (zeroPhysicalWidth m hm)

theorem scaledZeroCircle_one (s : LoopCircle) :
    scaledZeroCircle m hm 1 s = (refZeroCircle m hm s : R3) :=
  verticalScale_one _

theorem scaledZeroCircle_zero_height (s : LoopCircle) :
    scaledZeroCircle m hm 0 s 2 = 0 :=
  verticalScale_zero_referenceCarrier_height m hm (refZeroCircle m hm s)

/-- Exactly the original five-cell Bowl connector, at the same physical width. -/
def scaledBowl (ρ : ℝ) (t : unitInterval) (y : PhysicalWidth m hm) : R3 :=
  verticalScale ρ (referenceBowlStrip m hm (t, y) : R3)

theorem scaledBowl_joint_continuous :
    Continuous (fun q : ℝ × unitInterval × PhysicalWidth m hm =>
      scaledBowl m hm q.1 q.2.1 q.2.2) :=
  Continuous.comp
    (g := fun q : ℝ × ReferenceCarrier m hm => verticalScale q.1 (q.2 : R3))
    (f := fun q : ℝ × unitInterval × PhysicalWidth m hm =>
      (q.1, referenceBowlStrip m hm q.2))
    (verticalScale_referenceCarrier_joint_continuous m hm)
    (continuous_fst.prodMk ((referenceBowlStrip m hm).continuous.comp continuous_snd))

theorem scaledBowl_one (t : unitInterval) (y : PhysicalWidth m hm) :
    scaledBowl m hm 1 t y = (referenceBowlStrip m hm (t, y) : R3) :=
  verticalScale_one _

theorem scaledBowl_zero_height (t : unitInterval) (y : PhysicalWidth m hm) :
    scaledBowl m hm 0 t y 2 = 0 := by
  simp [scaledBowl, verticalScale]

theorem scaledBowl_end (ρ : ℝ) (e : Fin 2) (y : PhysicalWidth m hm) :
    scaledBowl m hm ρ (endpointClock e) y =
      originalZeroSlitStrip m hm ((endpointClock e : ℝ), (y : ℝ)) := by
  unfold scaledBowl
  fin_cases e
  · change verticalScale ρ (referenceBowlStrip m hm (0, y) : R3) =
      originalZeroSlitStrip m hm (0, (y : ℝ))
    rw [(referenceBowlStrip_first_last m hm y).1]
    exact verticalScale_originalZeroSlitStrip m hm ρ 0 (y : ℝ)
      ((abs_le.mpr y.property).trans (collarHalfWidth_le_slit m hm))
  · change verticalScale ρ (referenceBowlStrip m hm (1, y) : R3) =
      originalZeroSlitStrip m hm (1, (y : ℝ))
    rw [(referenceBowlStrip_first_last m hm y).2]
    exact verticalScale_originalZeroSlitStrip m hm ρ 1 (y : ℝ)
      ((abs_le.mpr y.property).trans (collarHalfWidth_le_slit m hm))

private theorem reference_range_ne_zero (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (p : ReferenceCarrier m hm)
    (hp : p ∈ range (referenceClosedLoop m hm y)) (s : LoopCircle) :
    p ≠ refZeroCircle m hm s := by
  obtain ⟨t, ht⟩ := hp
  have ht' : referenceCircle m hm y ((t : ℝ) : LoopCircle) = p := by
    change closedLoopMap (referenceClosedLoop m hm y) ((t : ℝ) : LoopCircle) = p
    rw [closedLoopMap_apply]
    exact ht
  intro he
  exact hy (referenceCircle_parameter_eq_of_eq m hm ((t : ℝ) : LoopCircle) s
    y (zeroPhysicalWidth m hm) (ht'.trans he))

/-- The whole reference carrier remains injective even at vertical scale zero. -/
theorem scaledReferencePoint_ne_zeroCircle (ρ : ℝ) (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (p : ReferenceCarrier m hm)
    (hp : p ∈ range (referenceClosedLoop m hm y)) (s : LoopCircle) :
    verticalScale ρ (p : R3) ≠ scaledZeroCircle m hm ρ s := by
  intro he
  apply reference_range_ne_zero m hm y hy p hp s
  exact Subtype.ext (verticalScale_injOn_referenceCarrier m hm ρ
    p.property (refZeroCircle m hm s).property he)

theorem scaledBowl_ne_scaledZeroCircle (ρ : ℝ) (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (t : unitInterval) (s : LoopCircle) :
    scaledBowl m hm ρ t y ≠ scaledZeroCircle m hm ρ s := by
  apply scaledReferencePoint_ne_zeroCircle m hm ρ y hy (referenceBowlStrip m hm (t, y))
  rw [referenceClosedLoop_range]
  exact Or.inr ⟨t, rfl⟩

theorem slit_ne_scaledZeroCircle (ρ : ℝ) (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (t : unitInterval) (s : LoopCircle) :
    originalZeroSlitStrip m hm ((t : ℝ), (y : ℝ)) ≠ scaledZeroCircle m hm ρ s := by
  rw [← verticalScale_originalZeroSlitStrip m hm ρ (t : ℝ) (y : ℝ)
    ((abs_le.mpr y.property).trans (collarHalfWidth_le_slit m hm))]
  apply scaledReferencePoint_ne_zeroCircle m hm ρ y hy (referenceSlitStrip m hm (t, y))
  rw [referenceClosedLoop_range]
  exact Or.inl ⟨t, rfl⟩

/-- Whole-circle exhaustion is retained through the literal scaling. -/
theorem scaledZeroCircle_band_or_bowl (ρ : ℝ) (s : LoopCircle) :
    (∃ t : unitInterval, scaledZeroCircle m hm ρ s =
      originalZeroSlitStrip m hm ((t : ℝ), 0)) ∨
    ∃ t : unitInterval, scaledZeroCircle m hm ρ s =
      scaledBowl m hm ρ t (zeroPhysicalWidth m hm) := by
  rcases referenceCircle_band_or_bowl m hm (zeroPhysicalWidth m hm) s with ⟨t, ht⟩ | ⟨t, ht⟩
  · left
    refine ⟨t, ?_⟩
    change verticalScale ρ (referenceCircle m hm (zeroPhysicalWidth m hm) s : R3) = _
    rw [ht]
    exact verticalScale_originalZeroSlitStrip m hm ρ (t : ℝ) 0
      (by simpa using (slitHalfWidth_pos m hm).le)
  · right
    refine ⟨t, ?_⟩
    change verticalScale ρ (referenceCircle m hm (zeroPhysicalWidth m hm) s : R3) = _
    rw [ht]
    rfl

variable (η : ℝ) (hη : 0 < η)

/-- The same internally selected physical-width standard band avoids the
entire actual scaled zero curve, including scale zero. -/
theorem standardBand_ne_scaledZeroCircle (ρ : ℝ) (t : unitInterval) (s : LoopCircle) :
    standardBand m hm 0 t (chosenWidth m hm η hη : ℝ) ≠ scaledZeroCircle m hm ρ s := by
  by_cases ht : (t : ℝ) ≤ commonCollar m hm ∨ 1 - commonCollar m hm ≤ (t : ℝ)
  · obtain ⟨_, _, hA0, hA1, hs, _, _, _, _⟩ := chosenWidth_cap m hm η hη t ht
    rw [standardBand_collar_eq_graphRibbon m hm η hη 0 t ht, graphRibbon_zero]
    let y : PhysicalWidth m hm := ⟨ActualPhaseOneRibbon.ribbonAmplitude m hm t
      (chosenWidth m hm η hη : ℝ), ⟨by linarith [collarHalfWidth_pos m hm], hA1.le⟩⟩
    have hy : y ≠ zeroPhysicalWidth m hm := by
      intro he
      have he' := congrArg (fun w : PhysicalWidth m hm => (w : ℝ)) he
      exact hA0.ne' he'
    exact slit_ne_scaledZeroCircle m hm ρ y hy
      ⟨ActualPhaseOneRibbon.ribbonParameter m hm t (chosenWidth m hm η hη : ℝ), hs⟩ s
  · have hta : commonCollar m hm ≤ (t : ℝ) :=
      le_of_lt (lt_of_not_ge (fun h => ht (Or.inl h)))
    have htb : (t : ℝ) ≤ 1 - commonCollar m hm :=
      le_of_lt (lt_of_not_ge (fun h => ht (Or.inr h)))
    rcases scaledZeroCircle_band_or_bowl m hm ρ s with ⟨v, hv⟩ | ⟨v, hv⟩
    · rw [hv]
      simpa only [graphRibbon_zero] using standardBand_ne_graphRibbon_zero m hm
        0 t v (chosenWidth m hm η hη) (chosenWidth_pos m hm η hη)
    · intro he
      apply chosenWidth_avoids_verticalBowl m hm η hη 0 ρ
        (CollaredPhaseHomotopy.collaredStandardLoop m hm t) t hta htb
      refine ⟨(referenceBowlStrip m hm (v, zeroPhysicalWidth m hm) : R3),
        referenceBowlStrip_mem_bowl m hm v (zeroPhysicalWidth m hm), ?_⟩
      exact (he.trans hv).symm

end KnotHolonomy.ProofExecution20261018.Task0302.VerticalPhaseCarrierPieces
