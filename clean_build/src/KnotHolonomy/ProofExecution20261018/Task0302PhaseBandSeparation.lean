import KnotHolonomy.ProofExecution20261018.Task0302UniformPhaseBowlAvoidance
import KnotHolonomy.ProofExecution20261018.Task0302TransverseGraphSeparation

/-!
# Actual phase-band core separation and the literal closed-curve pieces

The real phase amplitude is strictly positive at positive actual physical
width. Hence every unit phase avoids the entire original graph core.
The closed-curve piece decomposition and the actual band/Bowl separation
below refer to the literal period-one circle maps and the original common
port inverse. No desired whole phase homotopy or Gauss degree is an input.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.PhaseBandSeparation

open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass TargetLinkingGaussMap IntegralTorusGaussCycle
open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertPositivePortMotion
open ActualBandParallelStrip ActualParallelLoops ActualBandTransverseFrame
open UniformPhaseBowlAvoidance TransverseGraphSeparation

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)

theorem phaseAmplitude_pos (t : unitInterval) (y : PhysicalWidth m hm)
    (hy : 0 < (y : ℝ)) : 0 < phaseAmplitude m hm t (y : ℝ) :=
  mul_pos (expandedWidth_pos m hm t y hy)
    (norm_pos_iff.mpr (rawCoefficients_ne_zero m hm _))

theorem phaseBand_eq_graphTransversePoint (κ : ℝ) (z : Circle) (t : unitInterval) (y : ℝ) :
    phaseBand m hm κ z t y = graphTransversePoint m hm κ
      (expandedClock m hm t y) (phaseAmplitude m hm t y) z := rfl

theorem phaseBand_ne_graphCore (κ : ℝ) (z : Circle) (t : unitInterval)
    (y : PhysicalWidth m hm) (hy : 0 < (y : ℝ)) (s : ℝ) :
    phaseBand m hm κ z t (y : ℝ) ≠ graphCore m hm κ s :=
  graphTransversePoint_ne_graphCore m hm κ _ _ (phaseAmplitude_pos m hm t y hy).ne' z s

theorem graphCore_one_eq_inverseBand_zero (t : unitInterval) :
    graphCore m hm 1 (ActualPhaseWinding.trimmedClock m hm t) =
      inverseBandCurve m hm t 0 := by
  rw [inverseBandCurve_formula, expandedWidth_zero, expandedClock_zero]
  ext i
  fin_cases i <;> simp [graphCore, SeifertPositiveSurfaceSpine.zeroWidth]

theorem phaseBand_ne_inverseBand_zero (z : Circle) (t s : unitInterval)
    (y : PhysicalWidth m hm) (hy : 0 < (y : ℝ)) :
    phaseBand m hm 1 z t (y : ℝ) ≠ inverseBandCurve m hm s 0 := by
  rw [← graphCore_one_eq_inverseBand_zero]
  exact phaseBand_ne_graphCore m hm 1 z t y hy _

/-- Every literal closed circle point lies on one of its two actual pieces. -/
theorem actualCircle_band_or_bowl (y : PhysicalWidth m hm) (s : LoopCircle) :
    (∃ t : unitInterval, actualCircle m hm y s = actualBandStrip m hm (t, y)) ∨
      ∃ t : unitInterval, actualCircle m hm y s = actualBowlStrip m hm (t, y) := by
  obtain ⟨u, rfl⟩ := unitInterval_coe_surjective s
  change (∃ t : unitInterval, closedLoopMap (actualClosedLoop m hm y)
      ((u : ℝ) : LoopCircle) = actualBandStrip m hm (t, y)) ∨
    ∃ t : unitInterval, closedLoopMap (actualClosedLoop m hm y)
      ((u : ℝ) : LoopCircle) = actualBowlStrip m hm (t, y)
  rw [closedLoopMap_apply]
  have hmem : actualClosedLoop m hm y u ∈ range (actualClosedLoop m hm y) := ⟨u, rfl⟩
  rw [actualClosedLoop_range] at hmem
  rcases hmem with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact Or.inl ⟨t, ht.symm⟩
  · exact Or.inr ⟨t, ht.symm⟩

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

theorem actualBandStrip_ne_zeroCircle (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (t : unitInterval) (s : LoopCircle) :
    actualBandStrip m hm (t, y) ≠ actualZeroCircle m hm s := by
  apply actualClosedRange_ne_zeroCircle m hm y hy
  rw [actualClosedLoop_range]
  exact Or.inl ⟨t, rfl⟩

theorem actualBowlStrip_ne_zeroCircle (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (t : unitInterval) (s : LoopCircle) :
    actualBowlStrip m hm (t, y) ≠ actualZeroCircle m hm s := by
  apply actualClosedRange_ne_zeroCircle m hm y hy
  rw [actualClosedLoop_range]
  exact Or.inr ⟨t, rfl⟩

theorem inverseBandCurve_ne_inverseZeroCircle (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (t : unitInterval) (s : LoopCircle) :
    inverseBandCurve m hm t (y : ℝ) ≠
      positivePortInverse m hm (1, (actualZeroCircle m hm s : R3)) := by
  rw [inverseBandCurve_eq_actual]
  intro he
  have h := congrArg (fun p : R3 => positivePortMap m hm (1, p)) he
  simp only [positivePort_inverse_right] at h
  exact actualBandStrip_ne_zeroCircle m hm y hy t s (Subtype.ext h)

theorem inverseBowlStrip_ne_inverseZeroCircle (y : PhysicalWidth m hm)
    (hy : y ≠ zeroPhysicalWidth m hm) (t : unitInterval) (s : LoopCircle) :
    positivePortInverse m hm (1, (actualBowlStrip m hm (t, y) : R3)) ≠
      positivePortInverse m hm (1, (actualZeroCircle m hm s : R3)) := by
  intro he
  have h := congrArg (fun p : R3 => positivePortMap m hm (1, p)) he
  simp only [positivePort_inverse_right] at h
  exact actualBowlStrip_ne_zeroCircle m hm y hy t s (Subtype.ext h)

end KnotHolonomy.ProofExecution20261018.Task0302.PhaseBandSeparation
