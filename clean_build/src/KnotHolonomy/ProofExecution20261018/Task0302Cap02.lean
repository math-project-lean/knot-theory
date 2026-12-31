import KnotHolonomy.ProofExecution20261018.Task0302OldPerturbation

/-! Regional avoidance for the two actual full closed cap0/cap2 carriers,
with the original unit normal and raw first displacement at time -epsilon.
The actual first-boundary coverage and original Gauss integers are separate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.Cap02
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertGlobalPortSources
open DoubleTwistSeifertNegativeBowl DoubleTwistCrossingIndex
open CapShearRemoval BoundaryGauss BowlConnector StemRemoval
variable (m : ℕ) (hm : 0 < m)

private theorem cap_carrier_y_upper (a : Fin 4) (ha : a = 0 ∨ a = 2)
    (y : ℝ) (hy : y ∈ Icc (-3 * endRadius m hm a / 2) (3 * endRadius m hm a / 2)) :
    (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y)) :
      DoubleTwistSeifertPositiveBandSurface.Space) 1 ≤ -253 / 128 := by
  have hbox : endBox m hm a = 1 := by
    rw [endBox_eq_vector]
    rcases ha with rfl | rfl <;> norm_num
  have hY : portY m hm a = -2 := by
    change physicalTranslation m (endBox m hm a) 1 = -2
    rw [hbox]
    norm_num [physicalTranslation]
  have hinterval : y ∈ portInterval m hm a := by
    change -(3 * endRadius m hm a / 2) ≤ y ∧ y ≤ 3 * endRadius m hm a / 2
    constructor <;> linarith [hy.1, hy.2]
  have hpoint : (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y)) :
      DoubleTwistSeifertPositiveBandSurface.Space) = portGraph m hm a y := by
    change (bowlBoundaryCircle m hm (portSource m hm a y) :
      DoubleTwistSeifertNegativeBowl.Space) = portGraph m hm a y
    rw [bowlBoundaryCircle_ambient]
    simpa only [DoubleTwistSeifertGlobalBridgeCut.spatialCurve] using
      portSource_closed_eq m hm a y hinterval
  rw [hpoint]
  change portY m hm a + y ≤ -253 / 128
  rw [hY]
  linarith [hy.2, endRadius_upper m hm a]

private theorem normal_y_lower (w : PositiveCarrier m hm) :
    -1 ≤ positiveUnitNormal m hm w 1 := by
  have hu : (positiveUnitNormal m hm w 0)^2 + (positiveUnitNormal m hm w 1)^2 +
      (positiveUnitNormal m hm w 2)^2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_succ, pow_two, add_assoc] using
      positiveUnitNormal_dotProduct_unit m hm w
  nlinarith [sq_nonneg (positiveUnitNormal m hm w 0),
    sq_nonneg (positiveUnitNormal m hm w 2), sq_nonneg (positiveUnitNormal m hm w 1 + 1)]

/-- The actual full closed caps0/2 stay strictly below the y-zero removed core0
under every original raw displacement -epsilon with 0 < epsilon < 1. -/
theorem cap_zero_two_region_avoid (a : Fin 4) (ha : a = 0 ∨ a = 2)
    (y : ℝ) (hy : y ∈ Icc (-3 * endRadius m hm a / 2) (3 * endRadius m hm a / 2))
    (ε : ℝ) (hε : ε ∈ Ioo 0 1) (t : unitInterval) :
    let D := r3ToE3 (capShearRemoval m hm 1
        (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space)) -
      r3ToE3 (rawNormalOffset m hm (-ε)
        (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y))))
    D ≠ 0 ∧ ‖D‖⁻¹ • D ≠ r3ToE3 ![0, 0, 1] := by
  let w := bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y))
  let N := positiveUnitNormal m hm w
  let F := capShearRemoval m hm 1
    (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space)
  let D := r3ToE3 F - r3ToE3 (rawNormalOffset m hm (-ε) w)
  change D ≠ 0 ∧ ‖D‖⁻¹ • D ≠ r3ToE3 ![0, 0, 1]
  have hw : (w : DoubleTwistSeifertPositiveBandSurface.Space) 1 ≤ -253 / 128 :=
    cap_carrier_y_upper m hm a ha y hy
  have hN : -1 ≤ N 1 := normal_y_lower m hm w
  have hmul : 0 ≤ ε * (N 1 + 1) := mul_nonneg hε.1.le (by linarith)
  have hraw : rawNormalOffset m hm (-ε) w 1 < 0 := by
    change (w : DoubleTwistSeifertPositiveBandSurface.Space) 1 + (-ε) * N 1 < 0
    nlinarith [hw, hε.2, hmul]
  have hFy : F 1 = 0 := (ShearRemovedCore.shearRemoved_physicalCore0_halfplane m hm t).2.1
  have hDy : 0 < D 1 := by
    change 0 < F 1 - rawNormalOffset m hm (-ε) w 1
    rw [hFy]
    linarith
  have hne : D ≠ 0 := by
    intro hz
    have hz1 : D 1 = 0 := by rw [hz]; rfl
    linarith
  refine ⟨hne, ?_⟩
  intro he
  have hs : ‖D‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hne)
  have h1 : ‖D‖⁻¹ * D 1 = 0 := by
    have hh := congrArg (fun v : TargetLinkingGaussMap.E3 => v 1) he
    simpa using hh
  have hz1 : D 1 = 0 := (mul_eq_zero.mp h1).resolve_left hs
  linarith

/-- Consume the regional cap0/cap2 identity in the actual final CS Gauss map,
with the original Fin.rev circle clocks and literal open-core clock 4t-2. -/
theorem exists_cap_zero_two_actualGauss_avoid :
    ∃ δ : ℝ, ∃ hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm),
      ∃ hδle : δ ≤ 1, ∀ ε (hε : ε ∈ Ioo 0 δ) (s t : unitInterval)
        (a : Fin 4) (ha : a = 0 ∨ a = 2) (y : ℝ)
        (hy : y ∈ Icc (-3 * endRadius m hm a / 2) (3 * endRadius m hm a / 2)),
        boundaryCoreLoop m hm (Fin.rev (0 : Fin 2)) s =
          bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y)) →
        (t : ℝ) ∈ Ioo (1 / 2) (3 / 4) →
        (capShearGaussMap m hm ε ⟨hε.1, lt_trans hε.2 hδ.2⟩
          (le_trans hε.2.le hδle) 1 (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) :
          TargetLinkingGaussMap.E3) ≠ r3ToE3 ![0, 0, 1] := by
  obtain ⟨hδ, hδle⟩ := PortCoordinate.smallGaussSize_admissible_and_le_one m hm
  refine ⟨PortCoordinate.smallGaussSize m hm, hδ, hδle, ?_⟩
  intro ε hε s t a ha y hy hs ht
  have hε1 : ε ∈ Ioo 0 1 := ⟨hε.1, lt_of_lt_of_le hε.2 hδle⟩
  let u : unitInterval := ⟨4 * (t : ℝ) - 2, by constructor <;> linarith [ht.1, ht.2]⟩
  have hd : capShearDifference m hm ε
      (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))) =
      r3ToE3 (capShearRemoval m hm 1
        (physicalCorePath m hm 0 u : DoubleTwistSeifertPositiveBandSurface.Space)) -
      r3ToE3 (rawNormalOffset m hm (-ε)
        (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y)))) := by
    change r3ToE3 (capShearRemoval m hm 1
      (closedLoopMap (boundaryCoreLoop m hm 0) ((t : ℝ) : LoopCircle) :
        DoubleTwistSeifertPositiveBandSurface.Space)) -
      r3ToE3 (rawNormalOffset m hm (-ε)
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) ((s : ℝ) : LoopCircle))) = _
    rw [closedLoopMap_apply, closedLoopMap_apply, boundaryCoreLoop_coreClock m hm 0 t ht, hs]
  change ‖capShearDifference m hm ε
      (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)))‖⁻¹ •
    capShearDifference m hm ε (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))) ≠ _
  rw [hd]
  exact (cap_zero_two_region_avoid m hm a ha y hy ε hε1 u).2

#check cap_zero_two_region_avoid
#check exists_cap_zero_two_actualGauss_avoid
#print axioms cap_zero_two_region_avoid
#print axioms exists_cap_zero_two_actualGauss_avoid
#print cap_zero_two_region_avoid
#print exists_cap_zero_two_actualGauss_avoid
end KnotHolonomy.ProofExecution20261018.Task0302.Cap02
